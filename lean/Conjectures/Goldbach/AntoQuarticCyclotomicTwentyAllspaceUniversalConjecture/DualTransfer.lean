import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualWedge
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Selberg

/-!
Transfer of dual wedge estimates from a smoothed lattice sample to a box.
The axis shifts use the grid of @zhengjieji's Seven (commit 108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold Seven NumberField
open scoped Classical BigOperators Topology

namespace Twenty
noncomputable section
open WedgeGrid

def trimmedCell (h d : ℕ) (b : ConeIndex) : Finset O :=
  (Fintype.piFinset fun i : Idx K => Ico (b i * h + d) (b i * h + h - d)).image
    (RingOfIntegers.basis K).equivFun.symm

lemma trimmedCell_mem {h d : ℕ} {b : ConeIndex} {x : O} :
    x ∈ trimmedCell h d b ↔ ∀ i, b i*h + d ≤ coord x i ∧ coord x i < b i*h+h-d := by
  rw [trimmedCell,mem_image]
  simp only [LinearEquiv.symm_apply_eq,exists_eq_right,Fintype.mem_piFinset,mem_Ico]
  rfl

lemma trimmedCell_card (h d : ℕ) (b : ConeIndex) :
    (trimmedCell h d b).card = (h - 2*d)^8 := by
  rw [trimmedCell,card_image_of_injective _ (LinearEquiv.injective _), Fintype.card_piFinset]
  have hc : Fintype.card (Idx K) = 8 := (deg_eq K).trans cone_degree
  have he (i : Idx K) : b i*h + h - d - (b i*h + d) = (h:ℤ) - 2*d := by omega
  simp [Int.card_Ico,he,hc]
  omega

lemma trimmedCell_sub {h d : ℕ} {b : ConeIndex} :
    trimmedCell h d b ⊆ slideCell h d b := by
  intro x hx
  exact slideCell_mem.mpr fun i => by have := trimmedCell_mem.mp hx i; omega

lemma trimmedCell_add {h d : ℕ} {b : ConeIndex} {x v : O}
    (hx : x ∈ trimmedCell h d b) (hv : ht v ≤ d) : x + v ∈ coneCell h b := by
  rw [coneCell_mem]
  intro i
  have h₁ := trimmedCell_mem.mp hx i
  have h₂ : |coord v i| ≤ (d : ℤ) := by
    exact_mod_cast (ht_le_iff (by positivity)).mp hv i
  rw [coord_add]
  rw [abs_le] at h₂
  omega

def boundarySize (h d : ℕ) : ℝ := ((h+2*d:ℕ):ℝ)^8 - ((h-2*d:ℕ):ℝ)^8

lemma boundarySize_nonneg (h d : ℕ) : 0 ≤ boundarySize h d :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)

namespace ConeSelection

variable {m T h n d l r k N : ℕ} {z : O} {ε δ c C θ κ : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def dualLift (n : ℕ) (f : O → ℝ) :=
  liftWeights (gridMap n) (q.cell.filter (· ∈ q.lattice)) f

def trimmedCenters (d n : ℕ) : Finset (Γ n) :=
  ((trimmedCell h d q.n).filter (· ∈ q.lattice)).image (gridMap n)

lemma trimmedCenters_sub (n d : ℕ) : q.trimmedCenters d n ⊆ q.selCenters d n :=
  image_mono _ (filter_subset_filter _ trimmedCell_sub)

lemma boundary_card (n d : ℕ) :
    ((q.selCenters d n \ q.trimmedCenters d n).card:ℝ) ≤ boundarySize h d := by
  let A := slideCell h d q.n
  let B := trimmedCell h d q.n
  have hl : q.selCenters d n \ q.trimmedCenters d n ⊆ (A \ B).image (gridMap n) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hl⟩ := mem_filter.mp ht
    refine mem_image.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun h' => hy ?_⟩,rfl⟩
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨h',hl⟩,rfl⟩
  have hle : (q.selCenters d n \ q.trimmedCenters d n).card ≤ (A \ B).card :=
    (card_le_card hl).trans card_image_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr hle).trans_eq ?_
  have hsub : B ⊆ A := trimmedCell_sub
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),
    slideCell_card,trimmedCell_card,Nat.cast_pow,Nat.cast_pow]
  rfl

theorem dualLift_val (hn : h + 2*d < n) (f : O → ℝ) {x : O}
    (hx : x ∈ q.cell) (hl : x ∈ q.lattice) : q.dualLift n f (gridMap n x) = f x := by
  have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
    apply (slideCell_inj q.n hn).mono
    intro t ht
    exact slideCell_mem.mpr fun i => by have := coneCell_mem.mp ht i; omega
  unfold dualLift liftWeights
  rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨hx,hl⟩)]
  · simp
  intro t ht hne
  exact ite_eq_right fun he => hne (hi (mem_filter.mp ht).1 hx he)

theorem dualLift_abs (hn : h + 2*d < n) (f : O → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x ∈ q.cell, x ∈ q.lattice → |f x| ≤ A) (x : Γ n) :
    |q.dualLift n f x| ≤ A := by
  by_cases hx : q.dualLift n f x = 0
  · rwa [hx,abs_zero]
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  change (if gridMap n t = x then f t else 0) ≠ 0 at he
  obtain ⟨ht,hl⟩ := mem_filter.mp ht
  split at he
  · rename_i heq
    rw [← heq,q.dualLift_val hn f ht hl]
    exact hf t ht hl
  contradiction

theorem dualLift_outside (f : O → ℝ) (x : Γ n) (hx : x ∉ q.selCenters d n)
    {v : O} (hv : ht v ≤ d) (hv' : v ∈ q.lattice) :
    q.dualLift n f (x + gridMap n v) = 0 := by
  unfold dualLift liftWeights
  refine sum_eq_zero fun y hy => ?_
  split
  · rename_i hxy
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    have h₁ := q.lattice.sub_mem hl hv'
    have hh : y ∈ slideCell h 0 q.n := by simpa [slideCell_mem,coneCell_mem,cell] using hy
    have hh' : y-v ∈ slideCell h d q.n := by simpa using slideCell_sub hh hv
    exfalso
    refine hx (mem_image.mpr ⟨y-v,mem_filter.mpr ⟨hh',h₁⟩,?_⟩)
    rw [map_sub,hxy,add_sub_cancel_right]
  · rfl

variable [NeZero k] {γ C₀ a A B e : ℝ} (G : WedgeGrid m k N γ C₀) (g : ℤ × ℤ)

def dualSample (f : O → ℝ) (u : O × CubeDraw l r) (v : G.V) : ℝ :=
  f (selPoint u + z * (unitScale m g : O) * (v:O))

theorem dualTransfer_inner (hn : h + 2*d < n) (hd : 0 < d) (hl : 0 < l)
    (ha : 0 ≤ a) (f : O → ℝ)
    (hv : ∀ v : G.V, ht (z*(unitScale m g:O)*(v:O)) ≤ d)
    (hB : 0 ≤ B) (he : 0 ≤ e)
    (hc : ∀ v w, (∑ u ∈ q.selSamples d l r, q.selPay d u *
      (dualSample (z:=z) G g f u v * dualSample (z:=z) G g f u w)) ≤
        (if v = w then B else 0) + e) :
    G.dualEnergy (q.trimmedCenters d n) (fun _ => 1)
      (fun x v => q.dualLift n f (x + G.axis (gridMap n) z g v)) a ≤
      q.selPrice d l r * ((G.V.card:ℝ) * ((G.V.card:ℝ)^(-a) * (B + G.V.card * e))) := by
  let F := fun x v => q.dualLift n f (x + G.axis (gridMap n) z g v)
  let X := dualSample (l:=l) (r:=r) (z:=z) G g f
  let Q := fun y : G.V → ℝ => ∑ p, (∑ v, G.E a v p * y v)^2
  have hQ (y) : 0 ≤ Q y := sum_nonneg fun _ _ => sq_nonneg _
  let F' := fun x => if x ∈ q.trimmedCenters d n then F x else 0
  let X' := fun u => if selPoint u ∈ trimmedCell h d q.n then X u else 0
  have h₁ (u) (_ : u ∈ q.selSamples d l r) (hu : selPoint u ∈ slideCell h d q.n)
      (hu' : selPoint u ∈ q.lattice) : F' (selCenter n u) = X' u := by
    by_cases hx : selPoint u ∈ trimmedCell h d q.n
    · have hx' : selCenter n u ∈ q.trimmedCenters d n :=
        mem_image.mpr ⟨selPoint u,mem_filter.mpr ⟨hx,hu'⟩,rfl⟩
      rw [show F' (selCenter n u) = F (selCenter n u) from ite_eq_left hx',
        show X' u = X u from ite_eq_left hx]
      funext v
      let w := z*(unitScale m g:O)*(v:O)
      have hw : selPoint u + w ∈ q.cell := trimmedCell_add hx (hv v)
      have hw' : selPoint u + w ∈ q.lattice :=
        q.lattice.add_mem hu' (G.lattice (splitTuple q.φ) z g v v.property)
      change q.dualLift n f (gridMap n (selPoint u) + gridMap n w) = f (selPoint u + w)
      rw [← map_add,q.dualLift_val hn f hw hw']
    have hx' : selCenter n u ∉ q.trimmedCenters d n := by
      intro hx'
      obtain ⟨t,ht,heq⟩ := mem_image.mp hx'
      have ht' := (mem_filter.mp ht).1
      rw [← slideCell_inj q.n hn (trimmedCell_sub ht') hu heq] at hx
      exact hx ht'
    exact (ite_eq_right hx').trans (ite_eq_right hx).symm
  have h₂ := q.sel_dom F' X' h₁ hn hl hd Q hQ
  have h₃ : (∑ x ∈ q.selCenters d n, Q (F' x)) =
      G.dualEnergy (q.trimmedCenters d n) (fun _ => 1) F a := by
    rw [← sum_subset (q.trimmedCenters_sub n d) (f:=fun x => Q (F' x)) (by
      intro x _ hx
      simp [F',hx,Q])]
    refine sum_congr rfl fun x hx => ?_
    simp only [F',ite_eq_left hx,one_mul,Q]
  rw [h₃] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (q.selPrice_pos hd).le)
  refine le_trans ?_ (G.dualEnergy_le (q.selSamples d l r) (q.selPay d) X ha hB he hc)
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (q.selPay_nonneg d u)
  change Q (X' u) ≤ Q (X u)
  unfold X'
  split
  · exact le_rfl
  · simpa [Q] using hQ (X u)

lemma dualTransfer_boundary (hn : h + 2*d < n)
    (ha : 0 ≤ a) (f : O → ℝ) (hA : 0 ≤ A)
    (hf : ∀ x ∈ q.cell, x ∈ q.lattice → |f x| ≤ A) :
    G.dualEnergy (q.selCenters d n \ q.trimmedCenters d n) (fun _ => 1)
      (fun x v => q.dualLift n f (x + G.axis (gridMap n) z g v)) a ≤
      (G.V.card:ℝ) * ((G.V.card:ℝ)^(-a) * (G.V.card * (boundarySize h d * A^2))) := by
  have hb := boundarySize_nonneg h d
  rw [← zero_add ((G.V.card:ℝ) * (boundarySize h d * A^2))]
  refine G.dualEnergy_le _ _ _ ha le_rfl (by positivity) ?_
  intro v w
  simp only [ite_self,zero_add,one_mul]
  refine (sum_le_card_nsmul _ _ (A^2) (fun x _ => ?_)).trans ?_
  · rw [sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (q.dualLift_abs hn f hA hf _) (q.dualLift_abs hn f hA hf _)
      (abs_nonneg _) hA
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (q.boundary_card _ _) (sq_nonneg _)

variable [Fintype (Γ n)]

theorem dualTransfer (hn : h + 2*d < n) (hd : 0 < d) (hl : 0 < l)
    (ha : 0 ≤ a) (f : O → ℝ) (hA : 0 ≤ A)
    (hf : ∀ x ∈ q.cell, x ∈ q.lattice → |f x| ≤ A)
    (hv : ∀ v : G.V, ht (z*(unitScale m g:O)*(v:O)) ≤ d)
    (hB : 0 ≤ B) (he : 0 ≤ e)
    (hc : ∀ v w, (∑ u ∈ q.selSamples d l r, q.selPay d u *
      (dualSample (z:=z) G g f u v * dualSample (z:=z) G g f u w)) ≤
        (if v = w then B else 0) + e) :
    G.axisEnergy (gridMap n) z g (q.dualLift n f) a ≤
      (G.V.card:ℝ) * ((G.V.card:ℝ)^(-a) *
        (q.selPrice d l r * (B + G.V.card * e) + G.V.card * (boundarySize h d * A^2))) := by
  have h₁ := q.dualTransfer_inner G g hn hd hl ha f hv hB he hc
  have h₂ := q.dualTransfer_boundary G g hn ha f hA hf
  let F := fun x v => q.dualLift n f (x + G.axis (gridMap n) z g v)
  have h₃ : G.axisEnergy (gridMap n) z g (q.dualLift n f) a =
      G.dualEnergy (q.selCenters d n \ q.trimmedCenters d n) (fun _ => 1) F a +
      G.dualEnergy (q.trimmedCenters d n) (fun _ => 1) F a := by
    unfold axisEnergy dualEnergy
    rw [sum_sdiff (q.trimmedCenters_sub n d)]
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have hz (v : G.V) : F x v = 0 := q.dualLift_outside f x hx (hv v)
      (G.lattice (splitTuple q.φ) z g v v.property)
    simp [hz]
  rw [h₃]
  refine (add_le_add h₂ h₁).trans_eq ?_
  ring

/-- The smoothed sampling radius and the depth of the cube convolution are
independent of the displacement bound. In particular one may take the
sample width larger than the side of the original grid. -/
theorem dual_projected {W : WedgeGrid m k N (θ/40) C₀} [NeZero N]
    (hw : DualReady W T κ) (hn : h + 2*d < n) (hd : 0 < d) (hl : 0 < l)
    (f : O → ℝ) (hA : 0 ≤ A)
    (hf : ∀ x ∈ q.cell, x ∈ q.lattice → |f x| ≤ A)
    (hv : ∀ g ∈ unitSquare m T, ∀ v : W.V, ht (z*(unitScale m g:O)*(v:O)) ≤ d)
    (hB : 0 ≤ B) (he : 0 ≤ e)
    (hc : ∀ g ∈ unitSquare m T, ∀ v w, (∑ u ∈ q.selSamples d l r, q.selPay d u *
      (dualSample (z:=z) W g f u v * dualSample (z:=z) W g f u w)) ≤
        (if v = w then B else 0) + e) :
    (𝔼 ξ, globalProjection (gridMap n) z m T (q.dualLift n f) θ ξ) ≤
      (4/θ) * ((T:ℝ)^(-(κ*θ/2)) * (q.selPrice d l r * (B + (T:ℝ)^(4*κ) * e) +
        (T:ℝ)^(4*κ) * (boundarySize h d * A^2))) := by
  have hb := boundarySize_nonneg h d
  have hp := q.selPrice_pos (l:=l) (r:=r) hd
  apply hw.projected (gridMap n) z (q.dualLift n f) (by positivity)
  intro g hg
  have hθ := hw.cutoff
  refine (q.dualTransfer W g hn hd hl (by linarith) f hA hf (hv g hg) hB he (hc g hg)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hw.upper he)) hp.le)
    (mul_le_mul_of_nonneg_right hw.upper (by positivity))

end ConeSelection

open Real

lemma boundarySize_le (h d : ℕ) :
    boundarySize h d ≤ 32 * (d:ℝ) * ((h+2*d:ℕ):ℝ)^7 := by
  let x : ℝ := (h+2*d:ℕ)
  let y : ℝ := (h-2*d:ℕ)
  have h₁ : 0 ≤ y := by unfold y; positivity
  have h₂ : y ≤ x := Nat.cast_le.mpr (by omega)
  have h₃ : x-y ≤ 4*d := by
    rw [sub_le_iff_le_add]
    unfold x y
    exact_mod_cast (show h+2*d ≤ 4*d+(h-2*d) by omega)
  change x^8-y^8 ≤ 32*(d:ℝ)*x^7
  rw [← geom_sum₂_mul]
  have hsum : (∑ i ∈ range 8, x^i*y^(8-1-i)) ≤ 8*x^7 := by
    refine (sum_le_card_nsmul _ _ (x^7) ?_).trans_eq ?_
    · intro i hi
      have hi' := mem_range.mp hi
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ _)
        (pow_nonneg (h₁.trans h₂) i)).trans_eq ?_
      rw [← pow_add,show i+(8-1-i)=7 by omega]
    rw [nsmul_eq_mul,card_range]
    norm_num
  have h₄ := h₁.trans h₂
  exact (mul_le_mul hsum h₃ (sub_nonneg.mpr h₂) (by positivity)).trans_eq (by ring)

theorem boundary_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, boundarySize (gridSide δ (scaleT t)) (Twenty.WedgeGrid.inner t) ≤
      (scaleT t:ℝ)^(7.5:ℝ) := by
  filter_upwards [scaleT_log,scaleT_atTop.eventually (gridSide_bounds hδ),
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.1))).eventually (eventually_ge_atTop (32*(δ*8+2)^7))]
    with t ht hh hc
  have hp : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr ht.1
  have hi : (Twenty.WedgeGrid.inner t:ℝ) ≤ exp (0.01*t^100) := Nat.floor_le (exp_pos _).le
  have hi' : (Twenty.WedgeGrid.inner t:ℝ) ≤ (scaleT t:ℝ) :=
    hi.trans ((le_log_iff_exp_le hp).mp (by linarith only [ht.2.1,show 0 ≤ t^100 by positivity]))
  have hb : ((gridSide δ (scaleT t)+2*Twenty.WedgeGrid.inner t:ℕ):ℝ) ≤ (δ*8+2)*(scaleT t:ℝ) := by
    push_cast
    linarith only [hh.2.2,hi']
  refine (boundarySize_le _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hi
    (by norm_num : (0:ℝ) ≤ 32)) (pow_le_pow_left₀ (by positivity) hb 7)
      (by positivity) (by positivity)).trans ?_)
  rw [mul_pow,show 32 * exp (0.01*t^100) * ((δ*8+2)^7 * (scaleT t:ℝ)^7) =
    (32*(δ*8+2)^7) * exp (0.01*t^100) * (scaleT t:ℝ)^7 by ring]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (exp_pos _).le) (by positivity)).trans ?_
  change exp (0.1*t^100) * exp (0.01*t^100) * (scaleT t:ℝ)^7 ≤ _
  rw [← exp_add,← rpow_natCast (scaleT t:ℝ) 7,rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add,exp_le_exp]
  push_cast
  linarith only [ht.2.1,show 0 ≤ t^100 by positivity]

namespace WedgeGrid

theorem dual_axis_small (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ {m k N θ C κ} [_i : NeZero k] {W : WedgeGrid m k N (θ/40) C},
      DualReady W (scaleT t) κ → κ ≤ 1/4000 →
      ∀ g ∈ unitSquare m (scaleT t), ∀ v : W.V,
        ht (z * (unitScale m g:O) * (v:O)) ≤ inner t := by
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.001)
  filter_upwards [scaleT_log,
    (tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop (geoConst K * ‖emb z‖)),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (1000:ℝ))]
    with t hT hz ht' m k N θ C κ inst G hw hκ g hg v
  have hk : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  let R := exp (0.001*t^100)
  have hR : 0 < R := exp_pos _
  have h₀ : WedgeSupport m k N (θ/40) 0 :=
    ⟨fun _ => 0,fun i => G.h i 0,fun _ => Or.inl rfl,fun i => G.height i 0,by simp⟩
  have hv : WedgeDifference m k N (θ/40) (v:O) :=
    ⟨v,0,G.support _ v.property,h₀,(sub_zero _).symm⟩
  have h₁ : ‖emb (v:O)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun σ => ?_
    refine ((G.radius _ hv).1 σ).le.trans ?_
    have hp : (scaleT t:ℝ)^(4*κ) ≤ R := by
      unfold R
      rw [rpow_def_of_pos (Nat.cast_pos.mpr hT.1),exp_le_exp]
      linarith only [hT.2.2,mul_le_mul_of_nonneg_right hκ (log_natCast_nonneg (scaleT t))]
    refine le_trans ?_ (hw.upper.trans hp)
    rw [G.rows,Nat.cast_pow,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk
    push_cast
    linarith [mul_le_mul_of_nonneg_right hw.cutoff_le (Nat.cast_nonneg (α := ℝ) N)]
  have h₂ : ‖emb (unitScale m g:O)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun σ =>
      (unitSquare₂_conjugates_small hw.frozen (unitSquare_sub _ _ hg) σ.embedding).trans ?_
    exact exp_le_exp.mpr (by linarith only [hT.2.2,ht'])
  have h₃ : geoConst K * ‖emb z‖ ≤ R := hz
  refine (ht_le_norm_emb _).trans ?_
  rw [emb_mul,emb_mul]
  refine (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h₁ (norm_nonneg _)
      (by positivity))) (geoConst_pos K).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h₃ h₂ (norm_nonneg _) hR.le) hR.le).trans ?_
  unfold R
  rw [← exp_add,← exp_add]
  exact ConeSelection.slide_floor (by linarith) (by linarith)

end WedgeGrid
end
end Twenty
