import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part030Selection
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part072Inequality

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.DirectSum
section

/-!
## Direct sums in a sharp token
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

def Apart (s : Finset Plane) (L : Layout Plane X) (x : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j k l, L.rel a k l → x i k ≠ 0 → x j l ≠ 0 → i = j

variable {x : I → X → K}

lemma Apart.sub (hx : Apart s LX x) (p : I → Prop) : Apart s LX (fun i : Subtype p => x i) :=
  fun a ha _ _ _ _ r h g => Subtype.ext (hx a ha _ _ _ _ r h g)

lemma Apart.word (hx : Apart s LX x) (n : ℕ) :
    Apart s (LX.pow n) (LocalPrice.word x) := by
  intro a ha f g k l r hk hl
  rw [LocalPrice.word,tpi_apply,Ne,Finset.prod_eq_zero_iff] at hk hl
  exact funext fun j => hx a ha _ _ _ _ (r j)
    (fun h => hk ⟨j,Finset.mem_univ _,h⟩) (fun h => hl ⟨j,Finset.mem_univ _,h⟩)

variable [Fintype I]

variable [Finite X] [Nonempty X]

lemma project (hs : s.Nonempty) (hx : Apart s LX x) (p : I → Prop) [DecidablePred p] :
    P.ρ LX (∑ i : Subtype p, x i) ≤ P.ρ LX (∑ i, x i) := by
  obtain ⟨a,ha⟩ := hs
  let m k := LX.coord a k
  let hit d := ∃ i k, x i k ≠ 0 ∧ p i ∧ m k = d
  let f (k : X) : K := if hit (m k) then 1 else 0
  have hf : LX.At a f := by
    intro k l e
    unfold f
    rw [show m k = m l from LX.at_coord a _ _ e]
  have b k : ‖σ (f k)‖ ≤ 1 := by unfold f; split <;> simp
  have er i k : f k * x i k = if p i then x i k else 0 := by
    by_cases z : x i k = 0
    · simp [z]
    have : hit (m k) ↔ p i := by
      refine ⟨?_, fun h => ⟨i,k,z,h,rfl⟩⟩
      rintro ⟨j,l,h,g,e⟩
      obtain rfl := hx a ha j i l k ((LX.coord_eq_iff ..).mp e) h z
      exact g
    unfold f
    by_cases h : p i <;> simp [this,h]
  have e : (fun k => f k * (∑ i, x i) k) = ∑ i : Subtype p, x i := by
    funext k
    simp only [Finset.sum_apply,Finset.mul_sum,er]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [← e]
  simpa using P.mask hf.pure zero_le_one b (∑ i, x i)

lemma equivalent_blocks [Nonempty I]
    (hs : s.Nonempty) (hx : Apart s LX x) (hL : LX.supp ⊆ s) (z : X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, x i j = z (e j)) :
    P.ρ LX (∑ i, x i) = P.ρ LX z * P.label s I := by
  choose e le he using h
  rw [label, ← P.mul]
  let J := {u : I × X // x u.1 u.2 ≠ 0}
  obtain ⟨a,ha⟩ := hs
  refine P.sparse (fun u : J => u.val.2) (fun u => (e u.val.1 u.val.2, fun _ => u.val.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,k⟩,hi⟩ ⟨⟨j,l⟩,hj⟩ b
    rw [Layout.rel_prod]
    change LX.rel b k l ↔ LX.rel b (e i k) (e j l) ∧ ∀ c : s, b = c → i = j
    by_cases hb : b ∈ s
    · constructor
      · intro r
        obtain rfl := hx b hb i j _ _ r hi hj
        exact ⟨le i b r, by simp⟩
      · rintro ⟨r,g⟩
        obtain rfl := g ⟨b,hb⟩ rfl
        exact ((le i).rel_iff (e i).injective ..).mp r
    · have g : ∀ k l, LX.rel b k l := LX.rel_of_notMem (fun h => hb (hL h))
      exact iff_of_true (g ..) ⟨g .., by rintro c rfl; exact (hb c.prop).elim⟩
  · rintro ⟨⟨i,k⟩,hi⟩
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simpa [shared] using he i k
    · intro j _ hj
      by_contra h
      exact hj (hx a ha _ _ _ _ (LX.refl a k) h hi)
    · simp
  · intro j hn
    rw [Finset.sum_apply] at hn
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨⟨⟨i,j⟩,hi⟩,rfl⟩
  · rintro ⟨j,f⟩ hn
    change z j * shared s I K f ≠ 0 at hn
    obtain ⟨hz,hf⟩ := mul_ne_zero_iff.mp hn
    have hc : ∀ b c, f b = f c := by_contra fun h => hf (ite_eq_right h)
    let i := f ⟨a,ha⟩
    obtain ⟨k,rfl⟩ := (e i).surjective j
    exact ⟨⟨⟨i,k⟩, show x i k ≠ 0 by rwa [he]⟩,Prod.ext rfl (funext fun _ => hc ..)⟩

/-- Direct sum rule on K -/
lemma direct (hv : v.Tight) (hr : P.TriangleBound) (hp : P.Sharp)
    (hs : s.Nonempty) (hx : Apart s LX x) (hL : LX.supp ⊆ s) :
    P.ρ LX (∑ i, x i) ^ (Tensor.Flat.width s + t/2)⁻¹ = ∑ i, P.ρ LX (x i) ^ (Tensor.Flat.width s + t/2)⁻¹ := by
  have key (n) (f : Fin n → I) :
      P.ρ (LX.pow n) (row x (wordType f)) = P.charge LX x (Tensor.Flat.width s + t/2) f := by
    let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
    rw [charge, ← P.label_eq hv hs hp]
    exact P.equivalent_blocks hs
      ((hx.word n).sub _) ((LX.supp_pow n).trans hL) _
      (fun g => word_equiv _ _ g.property.symm)
  have hw := PeriodRelations.TensorCost.width_nonneg s
  have hu := add_pos_of_nonneg_of_pos hw (half_pos P.tpos)
  have ht := add_pos_of_nonneg_of_pos hw P.tpos
  refine le_antisymm (P.high LX x hu ht (fun n => hr ht le_rfl ((LX.supp_pow n).trans hL))
    (fun n f => (key n f).le)) (P.low LX x hu fun n f => ?_)
  rw [← key, ← P.pow, show tpow (∑ i, x i) n = ∑ g, word x g by
    ext; simp [word,Fintype.prod_sum]]
  exact P.project hs (hx.word n) _

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ContinuousExtension
section

/-!
## Extending along the embedding by continuity
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma dense (σ : K →+* ℂ) (hI : Complex.I ∈ K) : DenseRange σ := by
  let i : K := ⟨_,hI⟩
  have hi : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  obtain ⟨u,hu⟩ : ∃ u, σ u = Complex.I := by
    have h : σ i ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [hi]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ⟨_,h⟩
    · exact ⟨-i,by rw [map_neg,h,neg_neg]⟩
  intro z
  rw [← Complex.re_add_im z]
  refine Rat.denseRange_cast.induction_on₂ ?_ ?_ z.re z.im
  · exact isClosed_closure.preimage (by fun_prop)
  · exact fun x y => subset_closure ⟨x + y*u,by simp [hu]⟩

private lemma extend_aux {A B : Type} [NormedAddCommGroup B] {e : A → B}
    (he : DenseRange e) {g : B → ℝ} (hg : Tendsto g (𝓝 0) (𝓝 0)) {f : A → ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ g (e x - e y)) :
    ∃ F : B → ℝ, Continuous F ∧ ∀ x, F (e x) = f x := by
  let := UniformSpace.comap e inferInstance
  have ie : IsUniformInducing e := ⟨rfl⟩
  have sub : Tendsto (fun x : A × A => e x.1 - e x.2) (uniformity A) (𝓝 0) := by
    have h := ie.uniformContinuous
    unfold UniformContinuous at h
    rw [uniformity_eq_comap_nhds_zero_swapped B, tendsto_comap_iff] at h
    exact h
  have uc : UniformContinuous f := by
    apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hf ..) (hg.comp sub)
  exact ⟨_, (uniformContinuous_uniformly_extend ie he uc).continuous,
    uniformly_extend_of_ind ie he uc⟩

variable {σ : K →+* ℂ}

lemma dense_vec (hd : DenseRange σ) (X : Type) :
    DenseRange (fun x : X → K => σ ∘ x) := DenseRange.piMap fun _ => hd

lemma LocalPrice.ext_On (P : LocalPrice v (some σ) t) (hd : DenseRange σ)
    (hr : P.TriangleBound) [Finite X] [Nonempty X] (L : Layout Plane X) :
    ∃ F : (X → ℂ) → ℝ, Continuous F ∧ ∀ x : X → K, F (σ ∘ x) = P.ρ L x := by
  let := Fintype.ofFinite X
  let s := L.finite_supp.toFinset
  have hs : L.supp ⊆ s := by simp [s]
  let C : ℝ := 2 ^ (v.overhead s * bits X)
  let u := Tensor.Flat.width s + t
  have hu : 0 < u := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg _) P.tpos
  let g (z : X → ℂ) := (C * eu z ^ t) ^ u⁻¹
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have z : g 0 = 0 := by
      simp [g,Real.zero_rpow P.tpos.ne',Real.zero_rpow (inv_pos.mpr hu).ne']
    rw [← z]
    have := P.tpos
    have h : Continuous g := by unfold g eu; fun_prop (disch := positivity)
    exact h.tendsto 0
  let f x := P.ρ L x ^ u⁻¹
  have sub (x y : X → K) : f x - f y ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    have h := hr hu le_rfl hs (x-y) y
    rw [sub_add_cancel] at h
    refine (sub_le_iff_le_add.mpr h).trans ?_
    unfold g
    rw [show (σ ∘ x) - (σ ∘ y) = σ ∘ (x-y) by ext; simp]
    refine Real.rpow_le_rpow (P.nn ..) ((P.upper ..).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (v.bound_any hs _)
      (Real.rpow_nonneg (eu_nonneg _) _)
  have bound (x y) : dist (f x) (f y) ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    rw [Real.dist_eq, abs_le']
    refine ⟨sub x y, ?_⟩
    unfold g
    rw [neg_sub, ← neg_sub (σ ∘ y), eu_neg]
    exact sub y x
  obtain ⟨F,hF,eF⟩ := extend_aux (dense_vec hd X) hg bound
  refine ⟨fun z => F z ^ u, hF.rpow_const (fun _ => .inr hu.le), fun x => ?_⟩
  simp only [eF]
  exact Real.rpow_inv_rpow (P.nn ..) hu.ne'

structure Lens (P : LocalPrice v (some σ) t) where
  dense : DenseRange σ
  reliable : P.TriangleBound
  view {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : (X → ℂ) → ℝ
  cont {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (view L)
  agree {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    view L (σ ∘ x) = P.ρ L x

lemma lens_exists (P : LocalPrice v (some σ) t) (hd : DenseRange σ)
    (hr : P.TriangleBound) : Nonempty (Lens P) := by
  choose f hc he using fun (X : Type) (_ : Finite X) (_ : Nonempty X) (L : Layout Plane X) =>
    P.ext_On hd hr L
  exact ⟨⟨hd,hr,@f,@hc,@he⟩⟩

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

section
variable [Finite X] [Nonempty X] (L : Layout Plane X)

lemma zero : F.view L 0 = 0 := by
  rw [show (0 : X → ℂ) = σ ∘ (0 : X → K) by ext; simp,F.agree,P.zero]

lemma nn (x) : 0 ≤ F.view L x := by
  refine (dense_vec F.dense X).induction_on x
    (isClosed_le continuous_const (F.cont L)) (fun y => ?_)
  simpa only [F.agree] using P.nn L y

lemma lower (x) (i : X) : ‖x i‖ ^ t ≤ F.view L x := by
  refine (dense_vec F.dense X).induction_on x
    (isClosed_le ((continuous_apply i).norm.rpow_const fun _ => .inr P.tpos.le) (F.cont L))
    (fun y => ?_)
  simpa only [F.agree,Function.comp_apply] using P.lower L y i

lemma pos {x} (hx : x ≠ 0) : 0 < F.view L x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le (F.lower L x i)

lemma smul (x) (a : ℂ) : F.view L (a • x) = ‖a‖ ^ t * F.view L x := by
  let h := (F.dense.prodMap (dense_vec F.dense X))
  suffices ∀ p : ℂ × (X → ℂ), F.view L (p.1 • p.2) = ‖p.1‖ ^ t * F.view L p.2 from this (a,x)
  intro p
  refine h.induction_on p (isClosed_eq
    ((F.cont L).comp (continuous_fst.smul continuous_snd))
    ((continuous_fst.norm.rpow_const (fun _ => .inr P.tpos.le)).mul
      ((F.cont L).comp continuous_snd))) ?_
  rintro ⟨b,y⟩
  change F.view L (σ b • (σ ∘ y)) = _
  simp only [Prod.map_fst,Prod.map_snd]
  rw [show σ b • (σ ∘ y) = σ ∘ (b • y) by ext; simp,F.agree,F.agree,P.smul]

end

lemma prod [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) (x) :
    F.view (Layout.pi L) (tpi x) = ∏ i, F.view (L i) (x i) := by
  refine (DenseRange.piMap fun i => dense_vec F.dense (A i)).induction_on x
    (isClosed_eq ((F.cont _).comp ?_)
      (continuous_finsetProd _ fun i _ => (F.cont _).comp (continuous_apply i))) ?_
  · unfold tpi
    fun_prop
  · intro y
    change F.view _ (tpi fun i => σ ∘ y i) = ∏ i, F.view _ (σ ∘ y i)
    rw [show tpi (fun i => σ ∘ y i) = σ ∘ tpi y by ext; simp]
    simp only [F.agree,P.prod]

lemma pow [Finite X] [Nonempty X] (L : Layout Plane X) (x) (n : ℕ) :
    F.view (L.pow n) (tpow x n) = F.view L x ^ n := by
  rw [F.prod]; simp

end Lens

lemma quote_points (hd : DenseRange σ) :
    ∃ d : ℕ → ℂ → K, (∀ n, d n 0 = 0) ∧ ∀ z, Tendsto (fun n => σ (d n z)) atTop (𝓝 z) := by
  choose x hx h using fun z => mem_closure_iff_seq_limit.mp (hd z)
  choose g hg using hx
  refine ⟨fun n z => if z = 0 then 0 else g z n, by simp, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simpa [hz,hg] using h z

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

variable [Finite X] [Nonempty X] [Fintype I]

lemma sum_transfer (x : I → X → ℂ) (hu : 0 < u)
    (R : ℝ → ℝ → Prop)
    (hc : IsClosed {p : ℝ × ℝ | R p.1 p.2})
    (h : ∀ y : I → X → K, (∀ i j, x i j = 0 → y i j = 0) →
      R (P.ρ LX (∑ i, y i) ^ u⁻¹) (∑ i, P.ρ LX (y i) ^ u⁻¹)) :
    R (F.view LX (∑ i, x i) ^ u⁻¹) (∑ i, F.view LX (x i) ^ u⁻¹) := by
  obtain ⟨d,z,hd⟩ := quote_points F.dense
  let y n i j := d n (x i j)
  have yt i : Tendsto (fun n => σ ∘ y n i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mpr fun _ => hd _
  have con := (F.cont LX).rpow_const (fun _ => Or.inr (inv_pos.mpr hu).le)
  have left := (con.tendsto _).comp (tendsto_finsetSum Finset.univ fun i _ => yt i)
  have right := tendsto_finsetSum Finset.univ fun i _ => (con.tendsto _).comp (yt i)
  refine hc.mem_of_tendsto (left.prodMk_nhds right) (Eventually.of_forall fun n => ?_)
  dsimp only [Set.mem_ofPred,Function.comp_apply]
  rw [show ∑ i, σ ∘ y n i = σ ∘ ∑ i, y n i by ext; simp]
  simp only [F.agree]
  exact h _ (by intro i j e; simp [y,e,z])

lemma sum (hL : LX.supp ⊆ s) (x : I → X → ℂ) :
    F.view LX (∑ i, x i) ^ (Tensor.Flat.width s + t)⁻¹ ≤ ∑ i, F.view LX (x i) ^ (Tensor.Flat.width s + t)⁻¹ := by
  have hu := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) P.tpos
  exact F.sum_transfer x hu (· ≤ ·) (isClosed_le continuous_fst continuous_snd)
    fun y _ => LocalPrice.Plus.sum hu (F.reliable hu le_rfl hL) y

lemma direct (hv : v.Tight) (hp : P.Sharp)
    {x : I → X → ℂ} (hx : Profile.Block s LX x) (hs : s.Nonempty) (hL : LX.supp ⊆ s) :
    F.view LX (∑ i, x i) ^ (Tensor.Flat.width s + t/2)⁻¹ = ∑ i, F.view LX (x i) ^ (Tensor.Flat.width s + t/2)⁻¹ := by
  have hu := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) (half_pos P.tpos)
  exact F.sum_transfer x hu Eq (isClosed_eq continuous_fst continuous_snd)
    fun _ hy => P.direct hv F.reliable hp hs (fun a ha _ _ _ _ r h g =>
      hx a ha _ _ _ _ r (fun e => h (hy _ _ e)) (fun e => g (hy _ _ e))) hL

end Lens
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Kernel
section

/-!
## Preserving matrix budgets through completion
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ}

private lemma pure_approx (hd : DenseRange σ) {x} (hx : LX.Pure x) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧ ∀ n, LX.Pure (y n) := by
  obtain ⟨d,_,h⟩ := quote_points hd
  obtain ⟨r,a,f,hf,e⟩ := hx
  refine ⟨fun n i => d n a * ∏ j ∈ r, d n (f j i), tendsto_pi_nhds.mpr fun i => ?_,
    fun n => ⟨r,d n a,(fun j i => d n (f j i)),
      (fun j k l h => congrArg _ (hf j k l h)), fun _ => rfl⟩⟩
  simp only [Function.comp_apply,map_mul,map_prod]
  rw [e]
  exact (h _).mul (tendsto_finsetProd _ fun _ _ => h _)

private lemma wire_map (W : Wires Plane) (σ : K →+* ℂ) :
    σ ∘ W.tensor K = W.tensor ℂ := by
  ext
  simp [Wires.tensor,wire,apply_ite σ]

section

variable [Finite X] [Nonempty X]

private lemma supply_approx (hv : v.Good) (hd : DenseRange σ)
    {x a} (h : Supply LX x a) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧
      ∀ n, cold v LX (y n) ≤ 2 ^ a := by
  obtain ⟨W,hw,hr⟩ := h
  let := Fintype.ofFinite W.Index
  obtain ⟨g,hg,e⟩ := (Layout.res_iff ..).mp hr
  obtain ⟨b,hb,p⟩ := pure_approx hd hg
  refine ⟨fun n j => ∑ i, W.tensor K i * b n (i,j), tendsto_pi_nhds.mpr fun j => ?_,
    fun n => ?_⟩
  · simp only [Function.comp_apply,map_sum,map_mul]
    rw [e,←wire_map W σ]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hb _)
  · refine (cold_mono v ((Layout.res_iff W.layout LX (W.tensor K) _).mpr ⟨_,p n,fun _ => rfl⟩)).trans ?_
    rw [cold,wire_map]
    exact hv.supply (W.supply.mono hw)

private lemma short_approx (hv : v.Good) (hd : DenseRange σ)
    (hL : LX.supp ⊆ s) {x a d} (h : ShortSupply LX x a d) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧
      ∀ n, cold v LX (y n) ≤ 2 ^ (a + v.overhead s * d) := by
  obtain ⟨J,_,g,hc,hg,rfl⟩ := h
  choose b hb p using fun j => supply_approx hv hd (hg j)
  refine ⟨fun n => ∑ j, b j n, ?_, fun n => ?_⟩
  · have e n : σ ∘ ∑ j, b j n = ∑ j, σ ∘ b j n := by ext; simp
    simp only [e]
    exact tendsto_finsetSum _ fun j _ => hb j
  · rcases isEmpty_or_nonempty J with he | hn
    · simp only [Fintype.sum_empty, cold_zero]; positivity
    rw [cold, show K.subtype ∘ ∑ j, b j n = ∑ j, K.subtype ∘ b j n by ext; simp]
    exact (v.bound_sum hL (fun j => p j n)).trans
      (TensorHeight.two_mono (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((bits_le_iff ..).mpr hc) (v.overhead_nn _))))

end

namespace Lens
variable {P : LocalPrice v (some σ) t} (F : Lens P)

open scoped Matrix.Norms.L2Operator

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma safe (L : Layout Plane X) (N : Layout Plane Y)
    {M : Matrix X Y K} {b} (h : Op (M.map σ) b) (y) :
    F.view L (M.map σ *ᵥ y) ≤ cold v (L.prod N) (vec M) * b ^ t * F.view N y := by
  refine (dense_vec F.dense _).induction_on y
    (isClosed_le ((F.cont L).comp (continuous_const.matrix_mulVec continuous_id))
      (continuous_const.mul (F.cont N))) ?_
  intro y
  rw [← toss,F.agree,F.agree]
  exact P.safe L N h y

private lemma short (hv : v.Good) (hL : (LX.prod LY).supp ⊆ s)
    {M : Matrix X Y ℂ} {a b d : ℝ}
    (h : ShortSupply (LX.prod LY) (vec M) a d) (hb : Op M b) (y) :
    F.view LX (M *ᵥ y) ≤
      2 ^ (a + v.overhead s * d) * b ^ t * F.view LY y := by
  obtain ⟨g,hg,p⟩ := short_approx hv F.dense hL h
  let A n : Matrix X Y K := Matrix.of fun i j => g n (i,j)
  have ha : Tendsto (fun n => (A n).map σ) atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hg (i,j)
  have bound : ‖M‖ ^ t ≤ b ^ t :=
    Real.rpow_le_rpow (norm_nonneg _) ((op_iff ..).mp hb) P.tpos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by positivity)) (F.nn ..))
  refine le_of_tendsto_of_tendsto'
    ((((F.cont LX).comp (continuous_id.matrix_mulVec
      (continuous_const (y := y)))).tendsto M).comp ha)
    ((tendsto_const_nhds.mul (ha.norm.rpow_const (Or.inr P.tpos.le))).mul tendsto_const_nhds)
    fun n => ?_
  exact (F.safe LX LY (M := A n) (.norm _) y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (p n) (by positivity)) (F.nn ..))

lemma kernel (hv : v.Good) {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hb : Op M b) (y) :
    F.view LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * F.view LY y := by
  let s := LX.finite_supp.toFinset ∪ LY.finite_supp.toFinset
  let d := v.overhead s
  have cs : Continuous (fun ε : ℝ => 2 ^ (a + ε + d * ε) * b ^ t * F.view LY y) := by
    fun_prop (disch := norm_num)
  rw [show a = a + 0 + d * 0 by ring]
  refine ge_of_tendsto (cs.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop 0).and (h ε he)).exists
  let N : Matrix (Fin n → X) (Fin n → Y) ℂ :=
    Matrix.of fun x z => ∏ i, M (x i) (z i)
  have act : N *ᵥ tpow y n = tpow (M *ᵥ y) n := by
    ext x
    simp [tpow,Matrix.mulVec,dotProduct,N,Fintype.prod_sum,Finset.prod_mul_distrib]
  have op : Op N (b ^ n) := by
    simpa [N] using Op.pi (fun _ : Fin n => hb)
  have sup : ((LX.pow n).prod (LY.pow n)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((LX.supp_pow n).trans (by intro i hi; simp [s,hi]))
      ((LY.supp_pow n).trans (by intro i hi; simp [s,hi])))
  have loc : ((LX.pow n).prod (LY.pow n)).Local ((LX.prod LY).pow n)
      (fun u i => (u.1 i,u.2 i)) :=
    fun _ _ _ r i => ⟨r.1 i,r.2 i⟩
  refine le_of_pow_le_pow_left₀ hn.ne' (by
    have := hb.1
    exact mul_nonneg (by positivity) (F.nn ..)) ?_
  rw [mul_pow,mul_pow, Profile.pow_rpow_comm hb.1, ← F.pow, ← F.pow, ← act,
    ← Real.rpow_mul_natCast (by positivity), add_mul, mul_assoc d]
  exact F.short (M := N) hv sup (g.pull loc) op _

end Lens

lemma materialize {P : LocalPrice v (some σ) t} (hp : P.Sharp) (hr : P.TriangleBound)
    (hv : v.Tight) (hI : Complex.I ∈ K) :
    ∃ Q : Thermal t, (∀ f : ℂ → ℂ, (∀ x : K, f x = σ x) → ProfileBound Q v f K) ∧
      ∀ {A : Type} [Finite A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        Q.log L (σ ∘ x) = P.log L x := by
  obtain ⟨F⟩ := lens_exists P (dense σ hI) hr
  let Q : Thermal t := {
    tpos := P.tpos
    ρ := F.view
    nonneg := F.nn
    pos := F.pos
    zero := F.zero
    smul := F.smul
    continuous := F.cont
    prod := F.prod
    kernel := F.kernel hv.good
    sum := fun _ => F.sum
    direct := F.direct hv hp
  }
  refine ⟨Q, fun f e => ⟨?_,?_⟩, fun L x => congrArg Real.log (F.agree L x)⟩
  · intro A _ _ L x hx
    let z (i) : K := ⟨_, hx i⟩
    rw [show f ∘ x = σ ∘ z from funext fun i => e (z i)]
    exact (F.agree L z).trans_le (P.upper L z)
  · intro A B _ _ _ _ L N M h
    let M' : Matrix A B K := Matrix.of fun i j => ⟨_,h i j⟩
    rw [show M.map f = M'.map σ from Matrix.ext fun i j => e (M' i j)]
    exact fun _ h y => F.safe L N h y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Gain
section

/-!
# Lower bounds on price gains from random matrix estimates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

variable [Fintype X] [Nonempty X]

def PriceGain (v : Profile) (t : ℝ) (L : Layout Plane X) (x : X → K) (gain : ℝ) : Prop :=
  ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (N : Layout Plane A) (y : A → K),
    NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t), P.log N y - frost v N y ≤
      P.log L x - gain * Real.log 2

lemma rate {A : Reso} {val r : ℝ} (hv : v.Tight) (h : A.Ready val r) :
    (2:ℝ)^val ≤ A.price v := by
  have hp : 0 < A.price v := by
    apply lt_of_le_of_ne (v.nonneg _ _)
    intro h0
    change 0 = A.price v at h0
    obtain ⟨B,q,hB,hg⟩ := h 1 zero_lt_one
    obtain ⟨n, hn, g⟩ := ((eventually_gt_atTop 0).and hg).exists
    have hh := g.price_le hv.good
    rw [Reso.price_pow, hB.2 v hv, Reso.price_pow, ← h0, zero_pow hn.ne', zero_mul] at hh
    exact not_lt_of_ge hh (by positivity)
  have e : (2:ℝ) ^ Real.logb 2 (A.price v) = A.price v :=
    Real.rpow_logb (by norm_num) (by norm_num) hp
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (h.lower hv e.symm)).trans e.le

lemma stamp [Fintype I] [Nonempty I] (hv : v.Tight)
    {x : X → K} (hx : NonzeroIntegral x) {A : Reso} {val gain r b : ℝ}
    (ready : A.Ready val r) (k : I → Matrix A.X X ℂ)
    (ki : ∀ i a j, k i a j ∈ Reso.ints)
    (send : ∀ i, k i *ᵥ (K.subtype ∘ x) = A.T)
    (paid : ∀ i, Cost v (A.L.prod LX) (vec (k i)) (val - gain))
    (rms : ∀ z, 𝔼 i, eu (k i *ᵥ z) ^ 2 ≤ ((2:ℝ)^b)^2 * eu z ^ 2) :
    PriceGain v t LX x (gain - b*t) := by
  change ∀ i a j, ∃ n : ℤ, Int.cast n = k i a j at ki
  choose m hm using ki
  let M i : Matrix A.X X K := Matrix.of fun a j => m i a j
  have lift (σ : K →+* ℂ) i : (M i).map σ = k i := by ext; simp [M,hm]
  have sent i : K.subtype ∘ (M i *ᵥ x) = A.T := by rw [toss, lift, send]
  let i₀ : I := Classical.arbitrary _
  let y := M i₀ *ᵥ x
  have out : (2:ℝ)^val ≤ cold v A.L y := by
    rw [cold,sent]
    exact rate hv ready
  have hy : y ≠ 0 := by
    intro e
    rw [e,cold_zero] at out
    exact not_lt_of_ge out (by positivity)
  refine ⟨_,inferInstance,inferInstance,A.L,y,⟨hy,fun a => ?_⟩, fun σ P => ?_⟩
  · exact IsIntegral.sum _ (fun j _ => (isIntegral_intCast _).mul (hx.int j))
  · have trade : Transform v (some σ) t LX x A.L y (2^(val-gain) * ((2:ℝ)^b)^t) := by
      refine .random M (fun i => ?_) ⟨by positivity, fun z => ?_⟩ (fun i => ?_)
      · have h := paid i; rw [← lift K.subtype] at h; exact h
      · simp_rw [lift]
        rw [mul_assoc, ← Fintype.card_mul_expect]
        exact mul_le_mul_of_nonneg_left (rms z) (by positivity)
      · exact funext fun j => K.subtype.injective
          (congrFun ((sent i).trans (sent i₀).symm) j)
    have p : P.log A.L y ≤
        Real.log 2 * (val - gain) + Real.log 2 * b * t + P.log LX x := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add,
        ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        mul_assoc _ b t, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2), P.exp_log _ hy, P.exp_log _ hx.ne]
      exact P.pay trade
    have d := Real.log_le_log (by positivity) out
    rw [Real.log_rpow (by norm_num)] at d
    unfold frost
    linarith only [d,p]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Averaging
section

/-!
## Price gains from averaging a separated kernel
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

open Robust Robust.Twirl

lemma expect_post {Y B : Type} [Fintype Y] [Fintype B] [Fintype I]
    (m : B × Y → ℂ) {r s : ℝ} (hm : ∑ y, ∑ b, ‖m (b,y)‖ ≤ r)
    (w : I → B → ℂ) (hs : 0 ≤ s) (h : ∀ b, 𝔼 i, ‖w i b‖^2 ≤ s) :
    𝔼 i, eu (fun y => ∑ b, m (b,y) * w i b)^2 ≤ r^2 * s := by
  have hr : 0 ≤ r := (by positivity : (0:ℝ) ≤ ∑ y, ∑ b, ‖m (b,y)‖).trans hm
  simp_rw [eu_sq]
  rw [Finset.expect_sum_comm, sq, mul_assoc]
  refine le_trans (b := ∑ y, r * ∑ b, ‖m (b,y)‖ * s) (Finset.sum_le_sum fun y _ => ?_) ?_
  · have hy : ∑ b, ‖m (b,y)‖ ≤ r := le_trans
      (Finset.single_le_sum (f := fun y => ∑ b, ‖m (b,y)‖) (by intros; positivity)
        (Finset.mem_univ y)) hm
    refine le_trans (b := 𝔼 i, r * ∑ b, ‖m (b,y)‖ * ‖w i b‖^2)
      (Finset.expect_le_expect fun i _ => ?_) ?_
    · refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _)
        (le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity)))
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (by intros; positivity) (by intros; positivity)
        (by intros; rw [norm_mul]; exact le_of_eq (by ring))
    · rw [← Finset.mul_expect, Finset.expect_sum_comm]
      gcongr with b
      rw [← Finset.mul_expect]
      gcongr
      exact h b
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    gcongr

variable [AddCommGroup X] [Fintype X]
variable {B : Type} [Fintype B] [Nonempty B] {LB : Layout Plane B}

lemma payout (hv : v.Tight)
    {x : X → K} (hx : NonzeroIntegral x)
    (H : AddSubgroup X) {n : ℝ} (hn : (Fintype.card H : ℝ) = 2^n)
    (bit : Binary LX) (indicate : K.subtype ∘ x = fun i => ind (i ∈ H))
    (j : X × B → ℂ)
    (free : (LX.prod LB).Pure j)
    (bin : ∀ p, j p = 0 ∨ j p = 1)
    (sep : ∀ i i' b, j (i,b) ≠ 0 → j (i',b) ≠ 0 → i - i' ∈ H → i = i')
    {P : B → ℂ} (send : ∀ b, ∑ i, (K.subtype ∘ x) i * j (i,b) = P b)
    {g r d : ℝ} (cash : Cash LB P g r d) :
    PriceGain v t LX x (g - (d - n/2)*t) := by
  obtain ⟨A,val,m,ready,mi,paid,deliver,mass⟩ := cash
  -- shifted query
  let js (s : Seed H) i b :=
    phase H s (i + -s.1.val) * j (i + -s.1.val,b)
  let k s : Matrix A.X X ℂ := Matrix.of fun a i => ∑ b, m (b,a) * js s i b
  have act s z : k s *ᵥ z =
      fun a => ∑ b, m (b,a) * (∑ i, run H s z i * j (i,b)) := by
    ext a
    simp only [Matrix.mulVec,dotProduct,k,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Eq.symm (Fintype.sum_equiv (Equiv.addRight s.1.val) _ _ fun i => ?_)
    simp [js,run]
    ring
  refine stamp hv hx ready k ?_ ?_ ?_ ?_
  · intro s a i
    refine Subring.sum_mem _ fun b _ => mul_mem (mi _) (mul_mem ?_ ?_)
    · rcases bit.sign (phase H s) (i + -s.1.val) with e|e <;> simp [e]
    · rcases bin (i + -s.1.val,b) with e|e <;> simp [e]
  · intro s
    rw [act,indicate,run_ind,← indicate]
    ext
    simp_rw [send,mul_comm _ (P _),deliver]
  · intro s
    let R := (A.L.prod LX).prod LB
    have m' : Cost v R (fun z => m (z.2,z.1.1)) (val-g) :=
      (flatTest_iff.mp paid v hv).pull (fun _ _ _ h => ⟨h.2,h.1.1⟩)
    have loc : R.Local LX (fun z => z.1.2 + -s.1.val) :=
      fun _ _ _ h => bit.translate _ _ h.1.2
    have j' : R.Pure (fun z => js s z.1.2 z.2) :=
      ((bit.pure (phase H s)).pull loc).mul
        (free.pull (fun _ _ _ h => ⟨loc _ h,h.2⟩))
    exact ((m'.mul (Cost.pure j')).contract).mono (add_zero _).le
  · intro z
    simp_rw [act]
    refine le_trans (expect_post m mass _ (s := energy z / Fintype.card H)
      (div_nonneg (energy_nonneg _) (by positivity)) (fun b => ?_)) ?_
    · let S := Finset.univ.filter (fun i => j (i,b) ≠ 0)
      have e s : ∑ i, run H s z i * j (i,b) = ∑ i ∈ S, run H s z i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases bin (i,b) with h|h <;> simp [h]
      simp_rw [e]
      exact expect_sq_sum_le H z S (fun i hi i' hi' =>
        sep i i' b (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2)
    · have q : ((2:ℝ)^(n/2))^2 = (2:ℝ)^n := by
        rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2), add_halves]
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), div_pow, q, hn,eu_sq,energy]
      exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Crossing
section

/-!
## Primitives for one bit crossing
A certain ±1/0 gadget and reverse direction in asymmetric
roles: cold upper both ways, cheap dyadic forward.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

namespace Crossing

abbrev Ends := Bool × Bool
abbrev Frame := Ends × Bool

def ends (p q : Plane) : Layout Plane Ends := Layout.wire p q Bool
abbrev center (p q : Plane) := Layout.atom (midpoint ℝ p q) Bool
abbrev stage (p q : Plane) := (ends p q).prod (center p q)

variable (K)

/-- Sign -/
def bell (u : Ends) : K := if u.1 && u.2 then -1 else 1

def strike (u : Frame) : K := bell K (u.1.1, u.2) * bell K (u.1.2, u.2)

def bend (u : Frame) : K :=
  if u.1.1 = u.1.2 then bell K (u.1.1, u.2) / 2 else 0

def hint (u : Ends) : Ends := (u.1 ^^ u.2, u.1 ^^ u.2)

lemma reverse (u e : Ends) :
    ∑ c, strike K (u,c) * bend K (e,c) = if e = hint u then 1 else 0 := by
  rcases u with ⟨_|_,_|_⟩ <;> rcases e with ⟨_|_,_|_⟩ <;>
    norm_num [strike,bend,bell,hint]

lemma strike_sign (u : Frame) : strike K u = 1 ∨ strike K u = -1 := by
  unfold strike bell; split_ifs <;> simp

variable (p q : Plane)

lemma ends_supp : (ends p q).supp ⊆ (↑({p,q} : Finset Plane) : Set Plane) := by
  push_cast
  exact (Layout.supp_prod ..).trans
    ((Set.union_subset_union (Layout.supp_atom p Bool) (Layout.supp_atom q Bool)).trans
      (by simp [Set.subset_def]))

lemma left : dist p (midpoint ℝ p q) = dist p q / 2 := by
  rw [dist_comm,dist_midpoint_left]
  norm_num
  ring

lemma right : dist q (midpoint ℝ p q) = dist p q / 2 := by
  rw [midpoint_comm,left,dist_comm]

lemma two (hv : v.Tight)
    (A B C : Bool → Bool → K) {x : Frame → K}
    (h : ∀ u, x u = ∑ i, A i u.1.1 * B i u.1.2 * C i u.2) :
    cold v (stage p q) x ≤ 2 ^ dist p q := by
  let s := ({p,q,midpoint ℝ p q} : Finset Plane)
  have ws : Tensor.Flat.width s = dist p q := by
    rw [Cap.width_triangle,perim3]
    rw [right,dist_comm _ p,left]
    ring
  have supp : (stage p q).supp ⊆ (s : Set Plane) := by
    refine (Layout.supp_prod ..).trans
      ((Set.union_subset_union (ends_supp p q) (Layout.supp_atom ..)).trans ?_)
    unfold s; push_cast; simp [Set.subset_def]
  let term i (u : Frame) := A i u.1.1 * B i u.1.2 * C i u.2
  have pur (i) : (stage p q).Pure (term i) :=
    (((show (stage p q).At p (fun u => A i u.1.1)
          from fun _ _ h => congrArg _ (h.1.1 rfl)).pure).mul
      ((show (stage p q).At q (fun u => B i u.1.2)
          from fun _ _ h => congrArg _ (h.1.2 rfl)).pure)).mul
      ((show (stage p q).At (midpoint ℝ p q) (fun u => C i u.2)
          from fun _ _ h => congrArg _ (h.2 rfl)).pure)
  have e : K.subtype ∘ x = ∑ i, K.subtype ∘ term i := by
    ext; simp [h,term]
  rw [cold, e]
  refine (v.bound_sum supp (p := 0) (fun i => ?_)).trans ?_
  · rw [Real.rpow_zero]
    exact cold_pure v (pur i)
  simp [hv.overhead,ws]

lemma cold_strike (hv : v.Tight) :
    cold v (stage p q) (strike K) ≤ 2 ^ dist p q := by
  refine two K p q hv (fun i a => bell K (a,i)) (fun i b => bell K (b,i))
    (fun i c => if i = c then 1 else 0) ?_
  intro u
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

lemma cold_bend (hv : v.Tight) :
    cold v (stage p q) (bend K) ≤ 2 ^ dist p q := by
  refine two K p q hv (fun i a => if i = a then 1 else 0)
    (fun i b => if i = b then 1 else 0) (fun i c => bell K (i,c)/2) ?_
  intro u
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

/-- Nat log dyadic charge for one strike of length g. -/
def zinc (t g : ℝ) := (g-t)*Real.log 2 + t^2*Real.log 2^2/(2*g)

variable {K}

/-- Soft sum of 0 and −t log 2 at temperature d. -/
lemma zinc_soft {d : ℝ} (hd : 0 < d) (t : ℝ) :
    1 + (((2:ℝ)⁻¹)^t)^d⁻¹ ≤ Real.exp (zinc t (2*d) / 2)^d⁻¹ := by
  let a := t * Real.log 2 / (2*d)
  have e : (2:ℝ)⁻¹ = Real.exp (-Real.log 2) := by rw [Real.exp_neg,Real.exp_log (by norm_num)]
  rw [e, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul,
    show -Real.log 2 * t * d⁻¹ = -a + -a by unfold a; ring,
    show zinc t (2*d) / 2 * d⁻¹ = Real.log 2 + (-a + a^2/2) by
      unfold zinc a; field_simp; ring]
  rw [Real.exp_add (Real.log 2),Real.exp_add (-a) (a^2/2),Real.exp_log (by norm_num)]
  calc
    _ = Real.exp (-a) * (Real.exp a + Real.exp (-a)) := by
      rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.exp_add]
    _ = 2 * (Real.exp (-a) * Real.cosh a) := by rw [Real.cosh_eq]; ring
    _ ≤ _ := by gcongr; exact Real.cosh_le_exp_half_sq _

lemma dy_pure [Fintype X] [Nonempty X] (P : LocalPrice v none t)
    {x : X → K} {a : ℝ} (h : LX.Pure x) (ha : ∀ i, dy (x i) ≤ a) :
    P.ρ LX x ≤ a ^ t := by
  refine (P.upper ..).trans ?_
  simpa only [one_mul,cost] using mul_le_mul (cold_pure v h) (Real.rpow_le_rpow
    (obs_nn ..) (obs_none_le.mpr ha) P.tpos.le)
    (Real.rpow_nonneg (obs_nn ..) _) zero_le_one

variable [NumberField K]

lemma dy_bell {d : ℝ} (hd : 0 < d) (e : dist p q = d)
    (P : LocalPrice v none t) (hr : P.TriangleBound) :
    P.ρ (ends p q) (bell K) ≤ Real.exp (zinc t (2*d) / 2) := by
  let L := ends p q
  let r (u : Ends) : K := (-2) * if u = (true,true) then 1 else 0
  have pure : L.Pure r := (L.pure_const (-2)).mul
    (Layout.pure_eq L.local_id (L.local_const L (true,true)))
  have small (u) : dy (r u) ≤ (2:ℝ)⁻¹ := by
    unfold r
    split
    · rw [mul_one, ← neg_one_mul (2:K)]
      exact (dy_mul ..).trans (by
        simpa only [one_mul] using mul_le_mul
          (dy_integral (x := (-1:K)) isIntegral_one.neg) (dy_cost (K := K)) (dy_nn _) zero_le_one)
    · simp
  have one : P.ρ L 1 ≤ 1 := by
    simpa using (dy_pure P (x := 1) (a := 1) (L.pure_const 1) (by simp))
  have eqn : bell K = 1 + r := by ext ⟨_|_,_|_⟩ <;> norm_num [bell,r]
  rw [eqn]
  apply (Real.rpow_le_rpow_iff (P.nn ..) (by positivity) (inv_pos.mpr hd)).mp
  refine (hr hd ?_ (ends_supp p q) 1 r).trans (le_trans ?_ (zinc_soft hd t))
  · simp [Cap.width_pair,e,heat]
  · exact add_le_add (Real.rpow_le_one (P.nn ..) one (by positivity))
      (Real.rpow_le_rpow (P.nn ..) (dy_pure P pure small) (by positivity))

lemma dy_strike (h : p ≠ q) (P : LocalPrice v none t) (hr : P.TriangleBound) :
    P.ρ (stage p q) (strike K) ≤ Real.exp (zinc t (dist p q)) := by
  let m := midpoint ℝ p q
  have loc : (stage p q).Local ((ends p m).prod (ends q m))
      (fun u => ((u.1.1,u.2), (u.1.2,u.2))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.1.2,e.2⟩⟩
  have hp := half_pos (dist_pos.mpr h)
  refine (P.pay (Transform.pull (y := tmul (bell K) (bell K)) loc ?_ (fun _ => rfl))).trans ?_
  · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
    simp +contextual
  · rw [one_mul,P.mul]
    refine (mul_le_mul (dy_bell p m hp (left ..) P hr) (dy_bell q m hp (right ..) P hr)
      (P.nn ..) (by positivity)).trans ?_
    rw [← Real.exp_add,add_halves,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Crossing
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Agreement
section

/-!
# Label approximation from the modular flow inequality
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

namespace Agreement
open Tile Robust

variable (K)

def ink (T : Tile) (x : T.X) : K := if T.word x then 1 else 0

lemma ink_sturdy (T : Tile) : NonzeroIntegral (ink K T) := by
  refine ⟨fun h => ?_,fun _ => ?_⟩
  · simpa [ink,T.word_iff] using congrFun h 0
  · unfold ink; split
    · exact isIntegral_one
    · exact isIntegral_zero

lemma offer (relay : MixedTate.Obstruction.Relay.Principle) (hv : v.Tight) (ht : 0 < t)
    (T : Tile) (bit : Binary T.layout) (one : Fintype.card T.Params = 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane),
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t),
        P.log L y - frost v L y ≤
        ∑ i, (P.log (T.layout.map (z i + ·)) (ink K T) - (T.w + t/2)*Real.log 2 + ε) := by
  let δ := ε / ((1+t) * Real.log 2)
  have hd : 0 < δ := by unfold δ; positivity
  have de : ε = δ * ((1+t) * Real.log 2) := (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨r,m,hr,hm,cash⟩ := T.cash relay hd
  rw [← T.size] at cash
  let : NeZero r := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  let I := T.Slots r m
  let z : I → Plane := fun i => loc T.site i.2
  let H := many T.encode.range I
  let N i := T.layout.map (z i + ·)
  let n : ℝ := Fintype.card I
  let x := tpi (fun _ : I => ink K T)
  have cx : K.subtype ∘ x = tpi (fun _ => T.Y) := by ext; simp [x,tpi,ink,Y,apply_ite]
  have receipt : PriceGain v t (Layout.pi N) x (n*(T.w-δ) - (δ*n - n/2)*t) := by
    refine payout hv (sturdy_prod (fun _ => ink_sturdy K T)) H ?_
      (Binary.array (fun _ => bit.map _)) ?_ (T.box r m) (T.free r m)
      ?_ ?_ ?_ cash
    · have h : Fintype.card T.encode.range = Fintype.card T.Params :=
        Fintype.card_congr (Equiv.ofInjective _ T.encode_inj).symm
      rw [many_card]
      convert! (congrArg (fun a : ℕ => ((a ^ Fintype.card I : ℕ) : ℝ)) (h.trans one)) using 1
      · congr!
      simp [n]
    · rw [cx]
      ext a
      simp [Y,tpi,word_iff,Finset.prod_boole,ind,H,many]
    · intro; unfold box gate; split <;> simp
    · intro a a' b ha ha' d
      exact T.test_sep r m ((T.box_nonzero r m (a,b)).mp ha)
        ((T.box_nonzero r m (a',b)).mp ha') (fun i => (T.word_iff _).mpr (d i))
    · rw [cx]
      exact T.box_send r m
  obtain ⟨A,fa,na,L,y,hy,h⟩ := receipt
  refine ⟨I,inferInstance,inferInstance,z,A,fa,na,L,y,hy,fun σ P =>
    (h σ P).trans (le_of_eq ?_)⟩
  rw [P.log_prod N (fun _ => (ink_sturdy K T).ne),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,N]
  rw [de]
  ring

open scoped RealInnerProductSpace
variable (hs : s.Nonempty)

abbrev enum (s : Finset Plane) := (Fintype.equivFin s).symm

def stripe (hs : s.Nonempty) : Block where
  k := 1
  m := Fintype.card s
  M := Matrix.of fun _ _ => 1
  rank := by
    obtain ⟨a,ha⟩ := hs
    exact linearIndependent_unique_iff.mpr (fun h => by
      simpa using congrFun h ((enum s).symm ⟨a,ha⟩))
  minors _ _ := Or.inl (by rw [Matrix.det_fin_one]; rfl)
  site i := enum s i
  tie := Equiv.refl _
  D := ZMod 2

def slip (hs : s.Nonempty) : Tile where
  n := 1
  block _ := stripe hs

lemma bit : Binary (slip hs).layout where
  translate := (slip hs).shift.translate
  double x := funext fun i =>
    (show ∀ a : ZMod 2, a+a = 0 by decide) (x i)

lemma one : Fintype.card (slip hs).Params = 2 := by
  unfold Params
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun]
  change ∏ _ : Fin 1, Fintype.card (ZMod 2) ^ Fintype.card (Fin 1) = 2
  simp [ZMod.card]

lemma wins {g : Plane} (i) (hi : (slip hs).pivot g i) :
    ⟪(slip hs).site i,g⟫ = Cap.support s g := by
  refine le_antisymm (Cap.le_support (enum s i.2).property _) ?_
  rw [Cap.support,dite_eq_left hs]
  refine Finset.sup'_le _ _ fun x hx => ?_
  obtain ⟨j,e⟩ := (enum s).surjective ⟨x,hx⟩
  rw [← show (enum s j).val = x from congrArg Subtype.val e]
  by_contra! lt
  exact hi (Submodule.subset_span ⟨j,Or.inl lt,rfl⟩)

lemma value : (slip hs).w = Tensor.Flat.width s := by
  have size : bits (slip hs).Params = 1 := by rw [bits, Nat.card_eq_fintype_card, one]; norm_num
  have calcW g : (slip hs).weight g = Cap.support s g := by
    rw [← one_mul (Cap.support s g), ← size, ← (slip hs).pivot_bits g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [wins hs i ‹_›]
    · simp
  simp_rw [Tile.w, calcW, width_integral]

def pack : (s → ZMod 2) ≃ (slip hs).X where
  toFun f i := f (enum s i.2)
  invFun g p := g ⟨(0:Fin 1), (enum s).symm p⟩
  left_inv f := by simp
  right_inv g := by
    funext ⟨b,i⟩
    have e : b = (0:Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    subst b
    exact congrArg (fun j => g ⟨(0:Fin 1),j⟩) ((enum s).symm_apply_apply i)

lemma valid (f : s → ZMod 2) :
    (slip hs).word (pack hs f) ↔ ∀ a b, f a = f b := by
  change (∀ _ : Fin 1, ∃ p : Fin 1 → ZMod 2, ∀ i,
    f (enum s i) = ∑ r, (1:ℤ) • p r) ↔ _
  simp only [one_smul,Fin.sum_univ_one]
  constructor
  · intro h a b
    obtain ⟨p,hp⟩ := h 0
    obtain ⟨i,rfl⟩ := (enum s).surjective a
    obtain ⟨j,rfl⟩ := (enum s).surjective b
    exact (hp i).trans (hp j).symm
  · intro h _
    obtain ⟨a,ha⟩ := hs
    exact ⟨fun _ => f ⟨a,ha⟩, fun _ => h _ _⟩

lemma planeTensor_agree :
    planeTensor (die s) (face K s) = planeTensor (slip hs).layout (ink K (slip hs)) := by
  refine planeTensor_equiv (pack hs) (fun _ _ _ h i => h (enum s i.2)) ?_
  intro f
  simp only [face,shared,ink,valid]
  split_ifs <;> rfl

lemma read_agree (P : LocalPrice v c t) z :
    P.log ((die s).map (z + ·)) (face K s) =
      P.log ((slip hs).layout.map (z + ·)) (ink K (slip hs)) := by
  rw [LocalPrice.log,LocalPrice.log,LocalPrice.ρ,LocalPrice.ρ,planeTensor_map,planeTensor_map,planeTensor_agree K hs]

theorem exists_labels (relay : MixedTate.Obstruction.Relay.Principle) (hv : v.Tight) (ht : 0 < t) :
    LabelApprox K v t := by
  intro s hs ε he
  obtain ⟨I,fi,ni,z,A,fa,na,L,y,hy,h⟩ :=
    offer K relay hv ht (slip hs) (bit hs) (one hs) he
  refine ⟨I,fi,ni,z,A,fa,na,L,y,hy,fun σ P => ?_⟩
  simp_rw [read_agree K hs P,par, ← value hs]
  exact h σ P

end Agreement
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Crossings
section

/-!
## A braid of paired readings; crossing tensor and its thermal quotes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

/-- Paired move: the two opposite transmissions have matching endpoints. -/
structure Braid (L L' : Layout Plane X) (I : Type) where
  p : I → Plane
  q : I → Plane
  read : I → X → Ends
  pos i : p i ≠ q i
  loc i : L.Local (ends (p i) (q i)) (read i)
  exit s x y : L.rel s x y →
    (∀ i, q i = s → (read i x).1 = (read i y).1) →
    (∀ i, p i = s → (read i x).2 = (read i y).2) → L'.rel s x y

namespace Braid
variable (b : Braid L L' I)

def gap (i) := dist (b.p i) (b.q i)
abbrev boards := Layout.pi fun i => stage (b.p i) (b.q i)
abbrev slots := Layout.pi fun i => ends (b.p i) (b.q i)
abbrev spine := Layout.pi fun i => center (b.p i) (b.q i)
abbrev deck := L.prod b.spine

def key (z : X × (I → Bool)) (i : I) : Frame := (b.read i z.1,z.2 i)

lemma here : b.deck.Local b.boards b.key :=
  fun _ _ _ e i => ⟨b.loc i _ e.1,e.2 i⟩

variable [Fintype I]

def turn (x : X → K) (z) := x z.1 * tpi (fun _ => strike K) (b.key z)

lemma sturdy {x : X → K} (hx : NonzeroIntegral x) : NonzeroIntegral (b.turn x) := by
  constructor
  · intro h
    refine hx.ne (funext fun j => ?_)
    simpa [turn,key,tpi,strike,bell] using congrFun h (j,fun _ => false)
  · intro z
    refine (hx.int _).mul (IsIntegral.prod _ fun i _ => ?_)
    change IsIntegral ℤ (strike K (b.key z i))
    rcases strike_sign K (b.key z i) with h|h
    · rw [h]; exact isIntegral_one
    · rw [h]; exact isIntegral_one.neg

lemma cold_boards (v : Profile) {f : Frame → K}
    (hf : ∀ i, cold v (stage (b.p i) (b.q i)) f ≤ 2^b.gap i) :
    cold v b.boards (tpi (fun _ => f)) ≤ 2^(∑ i, b.gap i) := by
  rw [cold_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact Finset.prod_le_prod₀ (fun _ _ => cold_nn ..) (fun _ _ => hf _)

variable [Fintype X] [Nonempty X]

lemma arch_deal (hv : v.Tight) (σ : K →+* ℂ) (x : X → K) :
    Transform v (some σ) t L x b.deck (b.turn x)
      (2^(∑ i, b.gap i) * ((2:ℝ)^((Fintype.card I:ℝ)/2))^t) := by
  let f := tpi (fun _ : I => strike K)
  let M := Matrix.of fun z j => f (b.key z) * if z.1 = j then 1 else 0
  refine .sure M ?_ ?_ ?_
  · refine (cold_mono v ?_).trans (b.cold_boards v (fun _ => cold_strike K _ _ hv))
    have here' := b.deck.local_fst L
    exact Layout.res_pull_mul f (b.here.comp here')
      (Layout.pure_eq ((L.local_fst b.spine).comp here') (b.deck.local_snd L))
  · refine Op.of_sq (by positivity) (fun u => ?_)
    have mag r : ‖σ (f r)‖ = 1 := by
      unfold f tpi
      rw [map_prod,norm_prod]
      exact Finset.prod_eq_one fun i _ => by
        rcases strike_sign K (r i) with h|h <;> simp [h]
    have out z : ‖((M.map σ) *ᵥ u) z‖ = ‖u z.1‖ := by
      simp [Matrix.mulVec,dotProduct,M,apply_ite σ,mag]
    simp_rw [eu_sq,out]
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_halves,Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · ext z; simp [Matrix.mulVec,dotProduct,M,turn,f,mul_comm]

variable [NumberField K]

lemma arch_turn (hv : v.Tight) (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x) :
    arch p b.deck (b.turn x) ≤ (∑ i, (b.gap i + t/2)) * Real.log 2 + arch p L x := by
  let n := ∑ i, (b.gap i + t/2)
  have linear (σ) :
      (priceAt p (some σ)).log b.deck (b.turn x) ≤
        n * Real.log 2 + (priceAt p (some σ)).log L x := by
    refine LocalPrice.log_charge (b.sturdy hx).ne hx.ne ?_
    have e : n = (∑ i, b.gap i) + (Fintype.card I : ℝ) / 2 * t := by
      simp [n,Finset.sum_add_distrib]; ring
    rw [e, Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact (priceAt p (some σ)).pay (b.arch_deal hv σ x)
  simpa [arch,n,Finset.expect_add_distrib] using Finset.expect_le_expect
    (fun σ (_ : σ ∈ Finset.univ) => linear σ)

lemma dy_turn (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x) :
    (priceAt p none).log b.deck (b.turn x) ≤
      ∑ i, zinc t (b.gap i) + frost v L x := by
  refine le_trans ?_ (add_le_add le_rfl (dy_sturdy (priceAt p none) L hx))
  let P := priceAt p none
  refine LocalPrice.log_add_le (b.sturdy hx).ne hx.ne ?_
  have loc : b.deck.Local (L.prod b.boards) (fun z => (z.1,b.key z)) :=
    (L.local_fst _).prod b.here
  have hin : Function.Injective (fun z => (z.1,b.key z)) := by
    intro u z h
    exact Prod.ext (Prod.mk.inj h).1
      (funext fun i => congrArg (fun p => (p.2 i).2) h)
  refine (P.pay (Transform.pull (y := tmul x (tpi (fun _ => strike K))) loc hin
    (fun _ => rfl))).trans ?_
  rw [one_mul,P.mul,P.prod,mul_comm,Real.exp_sum]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => P.nn ..) (fun i _ =>
      dy_strike _ _ (b.pos i) P (priceAt_triangle p none))) (P.nn ..)

end Braid
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Recovery
section

/-!
## Hint-assisted recovery from a crossing
Decoder via epsilon/glue as in PeriodRelations.ModularFlow (weighted/comparison
variants there).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

namespace Braid
variable (b : Braid L L' I)

lemma decoder [Nonempty X] (f : X → Y)
    (hf : ∀ s x x', LY.rel s (f x) (f x') → LX.rel s x x') :
    ∃ d, LY.Local LX d ∧ ∀ x, d (f x) = x := by
  let z y s := Classical.epsilon fun x => LY.rel s (f x) y
  choose d hd using fun y => LX.glue Classical.ofNonempty (z y)
  refine ⟨d, ?_, fun x => LX.separate (fun s =>
    LX.trans (hd _ _) (hf s _ _ (Classical.epsilon_spec
      (p := fun x' => LY.rel s (f x') (f x)) ⟨x,LY.refl ..⟩)))⟩
  intro s y y' e
  have ez : z y s = z y' s :=
    congrArg Classical.epsilon (funext fun x => propext
      ⟨fun h => LY.trans h e, fun h => LY.trans h (LY.symm e)⟩)
  refine LX.trans (hd y s) ?_
  rw [ez]
  exact LX.symm (hd y' s)

variable [Fintype X] [Nonempty X] [Fintype I]

lemma unturn (x : X → K) :
    (b.deck.prod b.boards).Res
      (tmul (b.turn x) (tpi (fun _ => bend K))) L' x := by
  let R := L.prod b.slots
  have loc : (R.prod b.spine).Local (b.deck.prod b.boards)
      (fun z => ((z.1.1,z.2), fun i => (z.1.2 i,z.2 i))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,fun i => ⟨e.1.2 i,e.2 i⟩⟩
  let f x i := hint (b.read i x)
  have learn s y z (e : R.rel s (y,f y) (z,f z)) : L'.rel s y z := by
    refine b.exit s y z e.1 ?_ ?_
    · intro i hi
      subst s
      have same := (b.loc i _ e.1).2 rfl
      simpa only [f,hint,same,Bool.xor_left_inj] using (e.2 i).2 rfl
    · intro i hi
      subst s
      have same := (b.loc i _ e.1).1 rfl
      simpa only [f,hint,same,Bool.xor_right_inj] using (e.2 i).1 rfl
  obtain ⟨d,hd,ok⟩ := decoder (fun y => (y,f y)) learn
  refine (Layout.res_pull_contract _ loc ((R.prod b.spine).pure_const (1:K))).trans
    (Push.res ⟨d,hd, fun g => ?_⟩)
  rw [Fintype.sum_prod_type]
  simp only [tmul_apply,mul_one,turn,tpi,key,mul_assoc (x _),
    ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  have rev y (e : I → Ends) :
      ∑ c : I → Bool, ∏ i, strike K (b.read i y,c i) * bend K (e i,c i) =
        if e = f y then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i c => strike K (b.read i y,c) * bend K (e i,c))]
    simp_rw [reverse]
    simp [Fintype.prod_ite_zero,f,funext_iff]
  simp [rev,ok]

lemma frost_turn (hv : v.Tight) {x : X → K} (hx : NonzeroIntegral x) :
    frost v L' x ≤ frost v b.deck (b.turn x) + (∑ i, b.gap i) * Real.log 2 := by
  rw [← Real.exp_le_exp,Real.exp_add,exp_frost v _ hx.ne,
    exp_frost v _ (b.sturdy hx).ne,two_exp]
  refine (cold_mono v (b.unturn x)).trans ?_
  rw [cold_tmul]
  exact mul_le_mul_of_nonneg_left (b.cold_boards v (fun _ => cold_bend _ _ _ hv)) (cold_nn ..)

lemma clear [NumberField K] (hv : v.Tight) (hs : SharpSelection K v t) {x : X → K}
    (hx : NonzeroIntegral x) :
    ∃ p : LocalFamily K v t,
      2 * frost v L' x - frost v L x + ∑ i, reward t (b.gap i) ≤ arch p L x ∧
      ∀ σ, (priceAt p (some σ)).Sharp := by
  obtain ⟨p,h,hp⟩ := hs b.deck (b.turn x) (b.sturdy hx)
  refine ⟨p,?_,hp⟩
  have eqn : 2*((∑ i, b.gap i)*Real.log 2) + (∑ i, (b.gap i + t/2))*Real.log 2 +
      ∑ i, zinc t (b.gap i) + ∑ i, reward t (b.gap i) = 0 := by
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    unfold zinc reward
    ring
  unfold surplus at h
  linarith only [eqn,h,b.frost_turn hv hx,b.arch_turn hv p hx,b.dy_turn p hx]

end Braid
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Grid
section

/-!
## Weaving moves on a cube
Grid trick as in PeriodRelations.ModularFlow Tile.step. A separate axis per reading,
two axes per pair; edges indexed by the enlarged cube. Dummy
partners at boundary.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

namespace GridMoves
variable {n : ℕ}

/-- Parallel array with translations. -/
abbrev spread (z : Y → Plane) (L : Layout Plane X) :=
  Layout.pi (fun y => L.map (z y + ·))

def step (i : I) (y : I → Fin n) (j : I) :=
  if j = i then (y j).succ else (y j).castSucc

lemma step_inj (i : I) : Function.Injective (step (n := n) i) := by
  intro x y e
  funext j
  have h := congrFun e j
  by_cases hj : j = i <;> simpa [step,hj] using h

def loc [Fintype I] (a : I → Plane) (y : I → Fin n) := ∑ i, (y i).val • a i

lemma slide [Fintype I] (a : I → Plane) (y : I → Fin n) (i) :
    loc a (step i y) = loc a y + a i := by
  unfold loc
  calc
    _ = ∑ j, ((y j).val • a j + if j = i then a i else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i <;> simp [step,h,add_smul]
    _ = _ := by simp [Finset.sum_add_distrib]

def post (i : I) (f : X → Bool) : (I → Fin (n+1)) → ((I → Fin n) → X) → Bool :=
  Function.extend (step i) (fun y x => f (x y)) (fun _ _ => false)

lemma post_step (i : I) (f : X → Bool) (y : I → Fin n) x :
    post i f (step i y) x = f (x y) := by
  rw [post,(step_inj i).extend_apply]

lemma posted [Fintype I] {f : X → Bool} {p}
    (h : L.At p f) {a : I → Plane} {i : I} {r : (I → Fin (n+1)) → Plane}
    (site : ∀ y, r (step i y) = loc a y + p) y :
    (spread (loc a) L).At (r y) (post i f y) := by
  by_cases hy : y ∈ Set.range (step i)
  · obtain ⟨z,rfl⟩ := hy
    intro x x' e
    rw [post_step,post_step]
    exact h _ _ (e z p (site z).symm)
  · rw [post,Function.extend_apply' _ _ y hy]
    exact fun _ _ _ => rfl

lemma size (I : Type) [Fintype I] {a b : ℝ} (h : a < b) :
    ∃ n : ℕ, 0 < n ∧ (Fintype.card (I → Fin n) : ℝ)*a ≤
      Fintype.card (I → Fin (n+1))*b := by
  have t := ((tendsto_natCast_div_add_atTop (1:ℝ)).pow (Fintype.card I)).mul_const a
  rw [one_pow,one_mul] at t
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds h))).exists
  simp only [div_pow,div_mul_eq_mul_div] at he
  exact ⟨n,hn,by simpa using ((div_lt_iff₀' (by positivity)).mp he).le⟩

lemma weave {r δ : ℝ} (h : Move t L L' r) (hd : δ < r) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (z : Y → Plane),
    ∃ (I : Type) (_ : Fintype I) (D : Braid (spread z L) (spread z L') I),
      Fintype.card Y * δ ≤ ∑ i, reward t (D.gap i) := by
  obtain ⟨J,fj,d,a,b,A,B,at_ab,exit_hr,rwrd⟩ := h
  let dir := Sum.elim a (fun j => b j - d j)
  obtain ⟨n,hn,weight⟩ := size (J ⊕ J) (hd.trans_le rwrd)
  let : NeZero n := ⟨hn.ne'⟩
  let Y := J ⊕ J → Fin n
  let z : Y → Plane := loc dir
  let W := J ⊕ J → Fin (n+1)
  let p : W → Plane := loc dir
  let q i w := p w + d i
  have ps i (y : Y) : p (step (.inl i) y) = z y + a i := slide dir y _
  have qs i (y : Y) : q i (step (.inr i) y) = z y + b i := by
    simp [q,p,z,dir,slide,add_assoc]
  let D : Braid (spread z L) (spread z L') (W × J) := {
    p := fun e => p e.1
    q := fun e => q e.2 e.1
    pos := fun e => by simpa [q] using (at_ab e.2).1
    read := fun e x => (post (Sum.inl e.2) (A e.2) e.1 x, post (Sum.inr e.2) (B e.2) e.1 x)
    loc := fun e =>
      (posted (at_ab e.2).2.1 (ps e.2) e.1).local_atom.prod
        (posted (at_ab e.2).2.2 (qs e.2) e.1).local_atom
    exit := by
      intro s x x' hr ha hb y s' es
      subst s
      refine exit_hr s' _ _ (hr y s' rfl) ?_ ?_
      · rintro i rfl
        have e : q i (step (.inl i) y) = _ :=
          (congrArg (· + d i) (ps i y)).trans (add_assoc _ _ _)
        simpa only [post_step] using ha (step (.inl i) y,i) e
      · rintro i rfl
        have e : p (step (.inr i) y) = z y + (b i - d i) := slide dir y _
        simpa only [post_step] using hb (step (.inr i) y,i) e }
  refine ⟨Y,inferInstance,inferInstance,z,W × J,inferInstance,D,?_⟩
  have gaps w i : D.gap (w,i) = ‖d i‖ := by simp [Braid.gap,D,q]
  rw [Fintype.sum_prod_type]
  simp_rw [gaps,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simpa only [← Nat.card_eq_fintype_card] using weight

end GridMoves
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bridge
section

/-!
# The archimedean bridge inequality
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

open GridMoves
variable [NumberField K] [Fintype X] [Nonempty X]

lemma boost (hv : v.Tight) (hk : Stable v) (hs : SharpSelection K v t)
    (hI : Complex.I ∈ K)
    {r : ℝ} (hm : Move t L L' r) {x : X → K} (hx : NonzeroIntegral x) :
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * frost v L' x - frost v L x + r ≤ 𝔼 σ, (P σ).log L (σ ∘ x) := by
  let S : Set ((K →+* ℂ) → Thermal t) :=
    {P | ∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K}
  let score (P : (K →+* ℂ) → Thermal t) := 𝔼 σ, (P σ).log L (σ ∘ x)
  have ev (σ) : Continuous (fun P : (K →+* ℂ) → Thermal t => P σ) := continuous_apply _
  have comp : IsCompact S := by
    apply IsClosed.isCompact
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter (fun σ => isClosed_iInter fun f => isClosed_iInter fun _ =>
      (isClosed_profileBound t v f K).preimage (ev σ))
  have cont : Continuous score := by
    simp only [score,Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun σ _ =>
      (Thermal.continuous_log ..).comp (ev σ)).div_const _
  have make (p : LocalFamily K v t) (h : ∀ σ, (priceAt p (some σ)).Sharp) (z : Plane) :
      ∃ P ∈ S, score P = arch p (L.map (z + ·)) x := by
    choose Q hQ agree using fun σ => materialize (h σ) (priceAt_triangle p _) hv hI
    refine ⟨fun σ => (Q σ).translate z, fun σ f h => (hQ σ f h).translate hk z, ?_⟩
    simp only [score,arch,Thermal.translate_log,agree]
  have ne : S.Nonempty := by
    obtain ⟨p,-,h⟩ := hs L x hx
    obtain ⟨P,hP,-⟩ := make p h 0
    exact ⟨P,hP⟩
  obtain ⟨P,hP,max⟩ := comp.exists_isMaxOn ne cont.continuousOn
  refine ⟨P,hP,?_⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  change _ ≤ score P + ε
  obtain ⟨Y,fy,ny,z,I,fi,b,B⟩ := weave hm (sub_lt_self r he)
  obtain ⟨p,clear,h⟩ := b.clear hv hs (sturdy_prod (fun _ : Y => hx))
  rw [frost_prod v _ (fun _ => hx.ne), frost_prod v _ (fun _ => hx.ne),
    arch_prod _ p (fun _ => hx.ne)] at clear
  have upper : ∑ y, arch p (L.map (z y + ·)) x ≤ ∑ _ : Y, score P := by
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨Q,hQ,e⟩ := make p h (z y)
    exact e ▸ max hQ
  simp only [frost_shift hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at clear upper
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Y)
  linarith only [clear,upper,B]

theorem BridgeBound.of_estimates (relay : MixedTate.Obstruction.Relay.Principle) : BridgeBound := by
  intro K _ hI v hv hk hb X _ _ L L' t r ht hm x hn hi
  let := Fintype.ofFinite X
  have hs : SharpSelection K v t := balance hb hv hk ht (Agreement.exists_labels K relay hv ht)
  obtain ⟨P,hP,h⟩ := boost hv hk hs hI hm ⟨hn,hi⟩
  rw [Fintype.expect_eq_sum_div_card] at h
  exact ⟨P,hP,h⟩

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end
