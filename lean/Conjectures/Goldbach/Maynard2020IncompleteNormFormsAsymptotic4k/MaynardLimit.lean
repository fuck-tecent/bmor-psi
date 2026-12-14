import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GridRelativeShell
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MeshSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GridGoal
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.InteriorBoxes
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.RelativeMeshContrast

namespace MaynardGridMoment

open Finset Filter NumberField CMGold MaynardClassOrbit MaynardBilinear MaynardMaximal
open MaynardArchGrid MaynardIntegralCoordinates MaynardMixedModes MaynardGridShell
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n θ H : ℕ} {w X A C D a V R L : ℝ}

def shellPower (n : ℕ) (V R : ℝ) : ℝ := 2*(R+2)+V*n

theorem shellPower_pos (n : ℕ) (hV : 0 < V) (hR : 0 < R) : 0 < shellPower n V R := by
  unfold shellPower
  positivity

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)

theorem relativeWeight_mesh_sum (hC : 1 ≤ C) (hA : 0 < A) (hw : 0 < w)
    {z : Fin n → ℤ} {f : Ideal (𝓞 K) → 𝓞 K} (hf : HasGenerators I f)
    {Bad : Finset ↥I.val} {F : ℤ → Arch K → ℂ}
    (hF : ShellApprox I (gridFiber hn E I H A C D z) w X F Bad)
    (d : Ideal (𝓞 K)) (r : ↥I.val) (T : Finset (Ideal (𝓞 K)))
    (g : Ideal (𝓞 K) → ℝ) (hT : ∀ Q ∈ T, Q ≠ 0) :
    (∑ Q ∈ T, g Q • relativeWeight I f d r (F (normCode w Q)) Q) =
      ∑ t ∈ T.image (normCode w) with meshLeft w t ≤ insideScale n θ I C*((H:ℝ)/A)^n,
        ∑ Q ∈ T with normCode w Q = t, g Q • relativeWeight I f d r (F t) Q := by
  let U := T.image (normCode w)
  let Z := U.filter fun t => meshLeft w t ≤ insideScale n θ I C*((H:ℝ)/A)^n
  rw [←sum_fiberwise_of_maps_to (g:=normCode w) (s:=T) (t:=U) (fun _ h => mem_image_of_mem _ h)]
  trans ∑ t ∈ Z, ∑ Q ∈ T with normCode w Q = t,
    g Q • relativeWeight I f d r (F (normCode w Q)) Q
  · symm
    apply sum_subset (filter_subset ..)
    intro t ht htz
    apply sum_eq_zero
    intro Q hQ
    obtain ⟨hQ,he⟩ := mem_filter.mp hQ
    rw [relativeWeight_eq hf hF d r Q (hT Q hQ)]
    apply smul_eq_zero_of_right
    apply sum_eq_zero
    intro y hy
    obtain ⟨hy,_,hyQ⟩ := mem_filter.mp hy
    have hy₀ := (quotient_ne I y).mp (hyQ ▸ hT Q hQ)
    exact (htz (mem_filter.mpr ⟨ht,by
      rw [←he,←hyQ]
      exact inside_mesh_le hn E I hC hA hw y (mem_filter.mp hy).1 hy₀⟩)).elim
  · apply sum_congr rfl
    intro t _
    exact sum_congr rfl fun Q hQ => by rw [(mem_filter.mp hQ).2]

private theorem absorb_shell {X : ℝ} (n : ℕ) (hL : 3 ≤ L) (hX : 0 ≤ X)
    (hR : 0 < R) (V : ℝ) :
    2*(X/L^(R+1)) + L^(V*n)*(X/L^(shellPower n V R)) ≤ X/L^R := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have he : L^(V*n+(R+1)) ≤ L^(shellPower n V R) :=
    Real.rpow_le_rpow_of_exponent_le hl (by unfold shellPower; linarith)
  calc
    _ ≤ 2*(X/L^(R+1)) + L^(V*n)*(X/L^(V*n+(R+1))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hX (by positivity) he) (by positivity))
    _ = 3*(X/L^(R+1)) := by rw [Real.rpow_add hp (V*n)]; field_simp; ring
    _ ≤ _ := by
      rw [Real.rpow_add_one hp.ne']
      field_simp
      rw [mul_comm X L]
      exact mul_le_mul_of_nonneg_right hL hX

theorem grid_weight_reduction (hC : 1 ≤ C) (ha : 0 < a) (hV : 0 < V) (hR : 0 < R)
    (hL : shellPower n V R ≤ L) :
    ∀ᶠ H : ℕ in atTop, ∀ A D : ℝ, 1 ≤ A → (H:ℝ)^a ≤ (H:ℝ)/A →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^V →
      ∀ (u : Label n q) (Y : ℕ) (g : Ideal (𝓞 K) → ℝ),
      (∀ y, |weight I (idealBall K Y) g y| ≤ 2) →
      (∀ f : Ideal (𝓞 K) → 𝓞 K, HasGenerators I f →
        ∀ d : Ideal (𝓞 K), d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^(shellPower n V R) →
        ∀ (r : ↥I.val) (F : ℤ → Arch K → ℂ),
        (∀ t, ShellWeight (F t) ((Real.log H)^(shellPower n V R))) →
        (∀ t x, ‖F t x‖ ≤ 1) →
        ∀ Z : Finset ℤ, (∀ t ∈ Z, meshLeft ((Real.log H)^(-L)) t ≤
          insideScale n θ I C*((H:ℝ)/A)^n) →
        ‖∑ t ∈ Z, ∑ Q ∈ idealBall K Y with normCode ((Real.log H)^(-L)) Q = t,
          g Q • relativeWeight I f d r (F t) Q‖ ≤ ((H:ℝ)/A)^n/(Real.log H)^(shellPower n V R)) →
      |gridWeight hn E I H A C (idealBall K Y) g D q u| ≤ ((H:ℝ)/A)^n/(Real.log H)^R := by
  have hC₀ := zero_lt_one.trans_le hC
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : 2*max 1 (R+1+1) ≤ shellPower n V R := by
    rw [max_eq_right (by linarith : 1 ≤ R+1+1),shellPower]
    linarith only [show 0 ≤ V*n by positivity]
  obtain ⟨f,hf⟩ := exists_generators I
  filter_upwards [inside_shell hn E I hC₀ ha (R+1),hl.eventually_ge_atTop 3] with H h hlog
  intro A D hA hsize q hq hq' u Y g hg hs
  let ℓ := Real.log H
  let B := shellPower n V R
  let d := spanI (q:𝓞 K)
  let Z := ((H:ℝ)/A)^n
  let w := ℓ^(-L)
  have hℓ : 1 ≤ ℓ := (by norm_num : (1:ℝ) ≤ 3).trans hlog
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hw : 0 < w := Real.rpow_pos_of_pos hℓ₀ _
  have hA₀ := zero_lt_one.trans_le hA
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hw' : w ≤ 1/ℓ^(2*max 1 (R+1+1)) := by
    rw [one_div,← Real.rpow_neg hℓ₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hℓ (neg_le_neg (he.trans hL))
  obtain ⟨F,Bad,hbad,hF⟩ := h A hA hsize D w hw hw' u.1
  have hT : ∀ Q ∈ idealBall K Y, Q ≠ 0 := fun _ hQ => (mem_idealBall.mp hQ).1
  have hqB : (q:ℝ)^n ≤ ℓ^(V*n) := by
    rw [Real.rpow_mul_natCast hℓ₀.le]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _
  have hd : (d.absNorm:ℝ) ≤ ℓ^B := by
    unfold d
    rw [gridModulus_norm hn E,Nat.cast_pow]
    exact hqB.trans (Real.rpow_le_rpow_of_exponent_le hℓ
      (le_add_of_nonneg_left (by positivity)))
  have hsum (r : ↥I.val) :
      ‖∑ Q ∈ idealBall K Y, g Q • relativeWeight I f d r (F (normCode w Q)) Q‖ ≤ Z/ℓ^B := by
    rw [relativeWeight_mesh_sum hn E I hC hA₀ hw hf hF]
    · exact hs f hf d (gridModulus_ne_zero hq) hd r F
        (fun t => (hF.weight t).mono (Real.rpow_le_rpow_of_exponent_le hℓ he))
        hF.bound _ (fun _ hmem => (mem_filter.mp hmem).2)
    · exact hT
  have harr := grid_shell_error hn E I H A C D q hq u (idealBall K Y) g hT hf hF
    (by norm_num : (0:ℝ) ≤ 2) (fun y _ => hg y)
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add (harr.trans (mul_le_mul_of_nonneg_left hbad (by norm_num))) _).trans
    (absorb_shell n hlog hZ hR V)
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun r _ => hsum r)).trans
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((residueReps hn E I q hq u.2).card:ℝ) ≤ ℓ^(V*n) :=
    (show ((residueReps hn E I q hq u.2).card:ℝ) ≤ (q:ℝ)^n by
      exact_mod_cast residueReps_card hn E I q hq u.2).trans hqB
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end
end MaynardGridMoment

namespace MaynardBilinear

open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardClassOrbit
open MaynardGridMoment MaynardOrderPartition MaynardTruncated MaynardQuantitativeBrun MaynardMixedModes
open scoped Classical nonZeroDivisors

noncomputable section

def meshEstimate (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ)
    (U : ℕ → Finset (Ideal (𝓞 K)))
    (T : ℕ → (Ideal (𝓞 K) → ℕ) → Finset (Ideal (𝓞 K)))
    (g : ℕ → Ideal (𝓞 K) → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ L : ℝ, max 1 B < L →
    ∃ κ₀ C₀ R : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ 0 < R ∧
      ∀ κ W : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ W →
      ∀ᶠ H : ℕ in atTop,
      let Y := ⌊c*(H:ℝ)^n⌋₊
      let z := cutoff κ W H
      let w := (Real.log H)^(-L)
      ∀ (S : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ), ranked (U H) r →
      ∀ i j : ℕ, ∀ X : ℝ, 0 ≤ X → 2*X ≤ (Y:ℝ) →
      ∀ Z : Finset ℤ, (∀ t ∈ Z, meshLeft w t ≤ X) →
      ∀ {d : Ideal (𝓞 K)}, d ≠ 0 → (d.absNorm:ℝ) ≤ (Real.log H)^B →
      ∀ {I : (Ideal (𝓞 K))⁰} {f : Ideal (𝓞 K) → 𝓞 K}, HasGenerators I f →
      ∀ (s : ↥I.val) (F : ℤ → Arch K → ℂ), (∀ t, ShellWeight (F t) ((Real.log H)^B)) →
      (∀ t x, ‖F t x‖ ≤ 1) →
        ‖∑ t ∈ Z, ∑ Q ∈ idealBall K Y with normCode w Q = t,
          centered S (T H r) (U H) (idealBall K Y) r (g H) (normCode w) z i j Q •
            relativeWeight I f d s (F t) Q‖ ≤ R*w*X

variable {K : Type} [Field K] [NumberField K] {n θ : ℕ} {c ε : ℝ}

private theorem mesh_scale (hn : 0 < n) (k : ℕ) (hc : 0 < c) (hε : 0 < ε) (S : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℝ, 1 ≤ B → B ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) →
      2 * (S*B^n) ≤ (⌊c*(H:ℝ)^n⌋₊:ℝ) := by
  let β := 2*(k:ℝ)+ε/2
  have hβ : 0 < β := by unfold β; positivity
  have ht := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop ((2*S+1)/c), eventually_gt_atTop (0:ℕ)] with H h hH
  intro B hB hu
  have hH₀ : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have he : (H:ℝ)^β * B^n ≤ (H:ℝ)^n := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hB) hu n)
      (Real.rpow_nonneg hH₀.le β)).trans_eq
    rw [←Real.rpow_mul_natCast hH₀.le,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      ←Real.rpow_add hH₀,show β+((n:ℝ)-2*k-ε/2) = (n:ℝ) by unfold β; ring,Real.rpow_natCast]
  have hbound : 2*(S*B^n)+1 ≤ c*(H:ℝ)^n := by
    calc
      _ ≤ (2*S+1)*B^n := by linarith only [one_le_pow₀ (n:=n) hB]
      _ ≤ ((H:ℝ)^β*c)*B^n :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h) (by positivity)
      _ ≤ _ := by rw [mul_comm _ c,mul_assoc]; exact mul_le_mul_of_nonneg_left he hc.le
  linarith only [hbound,Nat.lt_floor_add_one (c*(H:ℝ)^n)]

private theorem mesh_log_loss {R B S X t : ℝ} (hb : 1 ≤ t) (hr : R*S ≤ t) (hX : 0 ≤ X) :
    R * t^(-(max 1 B + 1)) * (S*X) ≤ X/t^B := by
  have ht := zero_lt_one.trans_le hb
  calc
    _ = R*S * (X/t^(max 1 B + 1)) := by rw [Real.rpow_neg ht.le]; ring
    _ ≤ t * (X/t^(max 1 B + 1)) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = X/t^(max 1 B) := by rw [Real.rpow_add_one ht.ne']; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hX (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hb (le_max_right ..))

theorem grid_of_mesh (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (hc : 0 < c) (hε : 0 < ε)
    (U : ℕ → Finset (Ideal (𝓞 K)))
    (T : ℕ → (Ideal (𝓞 K) → ℕ) → Finset (Ideal (𝓞 K)))
    (g : ℕ → Ideal (𝓞 K) → ℝ)
    (hg : ∀ H r, ranked (U H) r → ∀ Q ∈ T H r, |g H Q| ≤ 1)
    (hm : meshEstimate K n c U T g) :
    gridEstimate hn E k ε c U T g := by
  intro C D V R hC _ hV hR
  let P := shellPower n V R
  let L := max 1 P + 1
  let a := ((k:ℝ)+ε/2)/n
  have ha : 0 < a := by unfold a; positivity
  have hL : max 1 P < L := lt_add_one _
  have hPL := (le_max_right 1 P).trans hL.le
  obtain ⟨κ₀,C₀,M,hκ₀,hC₀,hM,h⟩ := hm P (shellPower_pos n hV hR) L hL
  refine ⟨L,κ₀,C₀,(le_max_left ..).trans_lt hL,hκ₀,hC₀,?_⟩
  intro κ W hκ hκ' hW
  let rep := MaynardClassOrbit.representative K
  have hgrid := fun χ => grid_weight_reduction hn E (rep χ) hC ha hV hR hPL
  have hsize := fun χ => mesh_scale hn k hc hε (insideScale n θ (rep χ) C)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := fun χ => hl.eventually_ge_atTop (M*insideScale n θ (rep χ) C)
  filter_upwards [h κ W hκ hκ' hW,eventually_all.mpr hgrid,eventually_all.mpr hsize,
     eventually_all.mpr hlog,hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with H hmesh hweight hcut hloss ht hH
  intro Y z w S r hr i _ χ t hlo hhi q hq hqV u _ j hj
  let A := (2:ℝ)^t
  let B := (H:ℝ)/A
  let I := rep χ
  let X := insideScale n θ I C * B^n
  have hB : 1 ≤ B := (Real.one_le_rpow (by exact_mod_cast hH : 1 ≤ (H:ℝ)) ha.le).trans hlo
  have hX : 0 ≤ X := mul_nonneg (zero_le_one.trans (insideScale_ge_one hn θ I hC)) (by positivity)
  have hXY : 2*X ≤ (Y:ℝ) := hcut χ B hB hhi
  apply hweight χ A D (one_le_pow₀ (by norm_num)) hlo q hq hqV u Y
  · intro y
    exact (single_le_sum (f:=fun j => |weight I (idealBall K Y)
      (centered S (T H r) (U H) (idealBall K Y) r (g H) (normCode w) z i j) y|)
      (fun _ _ => abs_nonneg _) hj).trans
        (centered_column_norm I S (T H r) (U H) (idealBall K Y) r i z (normCode w) (g H) (hg H r hr) y)
  · intro f hf d hd hNd s F hF hF' Z hZ
    exact (hmesh S r hr i j X hX hXY Z hZ hd hNd hf s F hF hF').trans
      (mesh_log_loss ht (hloss χ) (by positivity : 0 ≤ B^n))

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardClassOrbit
open MaynardGridMoment MaynardOrderPartition MaynardTruncated MaynardQuantitativeBrun
open MaynardCell MaynardLocalization MaynardFrozenSeries
open MaynardComparison (window)
open MaynardStatement (normalized)
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c ε : ℝ}

private theorem two_errors {X Y B η : ℝ} (hp : 0 < B) (hη : 0 < η)
    (h₁ : |X-Y| ≤ η/4*B) (h₂ : |Y| ≤ η/4*B) :
    dist (X/B) 0 < η := by
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  have ht : |X| ≤ |X-Y|+|Y| := by simpa using abs_sub_le X Y 0
  exact ht.trans_lt ((add_le_add h₁ h₂).trans_lt (by nlinarith))

theorem estimate_of_grid (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 4*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (hε : 0 < ε)
    (b : Fin (n-k) → Fin M) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hb : ∀ i, 1 ≤ (b i).val)
    (S U : ℕ → Finset (Ideal (𝓞 K))) (T : ℕ → (Ideal (𝓞 K) → ℕ) → Finset (Ideal (𝓞 K)))
    (g : ℕ → Ideal (𝓞 K) → ℝ) (f : ℕ → ℝ)
    (hgrid : gridEstimate hn E k ε c U T g)
    (hprofile : ∀ᶠ H : ℕ in atTop,
      S H ⊆ idealBall K ⌊c*(H:ℝ)^n⌋₊ ∧ ∃ r, ranked (U H) r ∧
      T H r ⊆ idealBall K (H^(2*n)) ∧ columnRange n k H ε (T H r) ∧
      (∀ F ∈ T H r, |g H F| ≤ 1) ∧ f H = orderedSum (window K n a c H) (S H)
        (T H r) (U H) r (g H) (discrepancy hn E b a c H))
    (hmodel : ∀ L : ℝ, 1 < L →
      ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ η : ℝ, 0 < η → ∀ᶠ H : ℕ in atTop, ∀ r, ranked (U H) r →
      let V := relevantRows (window K n a c H) (S H) (T H r) (U H) r
      |modelDifference hn E b H a c V (T H r) (U H) r (g H)
        (normCode ((Real.log H)^(-L))) (cutoff κ C H)| ≤ η * MaynardStatement.scale (n-k) H) :
    Tendsto (fun H => f H / MaynardStatement.scale (n-k) H) atTop (𝓝 0) := by
  obtain ⟨C,D,V,R,hC,hD,hV,hR,he⟩ := ordered_grid_bound hn E M k hk h4 hθ ha hac hε
  obtain ⟨L,κ₁,W₁,hL,hk₁,_,hg⟩ := hgrid C D V R hC hD hV hR
  obtain ⟨κ₂,W₂,hk₂,_,hm⟩ := hmodel L hL
  let κ := min κ₁ κ₂
  let W := max W₁ W₂
  have hκ := lt_min hk₁ hk₂
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hη' : 0 < η/4 := by positivity
  filter_upwards [he _ hη',hg κ W hκ (min_le_left ..) (le_max_left ..),
    hm κ W hκ (min_le_right ..) (le_max_right ..) _ hη',hprofile,
    eventually_gt_atTop (1:ℕ)] with H h₁ h₂ h₃ hs hH
  obtain ⟨hS,r,hr,hT,hf,hg',heq⟩ := hs
  let S' := relevantRows (window K n a c H) (S H) (T H r) (U H) r
  have hp : 0 < MaynardStatement.scale (n-k) H :=
    div_pos (by positivity) (Real.log_pos (by exact_mod_cast hH))
  rw [heq]
  exact two_errors hp hη (h₁ b hband hb _ _ _ r (g H) _ _ hS hT hf hg' (h₂ S' r hr)) (h₃ r hr)

theorem truncation_of_grid (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 4*k ≤ n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (b : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hb : ∀ i, 1 ≤ (b i).val)
    (hgrid : ∀ ε : ℝ, buffer n ε → ∀ τ : ℝ, 0 < τ → τ ≤ ε → crossingGrid hn E k ε c τ) :
    typeIITruncation K n k a c (discrepancy hn E b a c) := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds hε.1).filter_mono nhdsWithin_le_nhds]
    with τ hτ ht
  have hp : 0 < τ := hτ
  let z := fun H : ℕ => ⌊(H:ℝ)^τ⌋₊
  let U := fun H => pool K H (z H) (lowerCut n k ε)
  let S := fun H : ℕ => crossingBase K ⌊c*(H:ℝ)^n⌋₊ (z H)
  let T := fun H r => crossed (U H) r ((H:ℝ)^((k:ℝ)+2*ε))
  refine estimate_of_grid hn E hk h4 hθ ha hac hε.1 b hband hb S U T
    (fun H => parity (U H)) _ (hgrid ε hε τ hp ht) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
    have hx : 1 ≤ (H:ℝ) := by exact_mod_cast hH.le
    have hB : 1 ≤ (H:ℝ)^((k:ℝ)+2*ε) :=
      Real.one_le_rpow hx (by have := hε.1; positivity)
    obtain ⟨r,hi,ho,he⟩ := ordered_crossing (window K n a c H) ⌊c*(H:ℝ)^n⌋₊ sdiff_subset
      H (z H) (lowerCut n k ε) hB (discrepancy hn E b a c H)
    exact ⟨filter_subset ..,r,⟨hi,ho⟩,crossed_subset_power K hx hε k (z H) r,
      crossing_range_all hx hε.1 n k _ _,fun _ _ => by simp [parity],he⟩
  · intro L hL
    obtain ⟨κ₀,C₀,hk₀,hc₀,hh⟩ := crossing_model hn E hk h4 hθpos hθ ha hac hε hp ht hL
    refine ⟨κ₀,C₀,hk₀,hc₀,?_⟩
    intro κ C hκ hκ' hc η hη
    filter_upwards [hh κ C hκ hκ' hc η hη] with H h
    exact h M b hband

theorem band_of_grid (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 4*k ≤ n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (b : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hb : ∀ i, 1 ≤ (b i).val)
    (hgrid : ∀ ε : ℝ, buffer n ε → ∀ l u : ℝ, (k:ℝ)+ε ≤ l → l < u →
      u ≤ (n:ℝ)-2*k-ε → bandGrid hn E k ε c l u) :
    typeIIBandEstimate K n k a c (discrepancy hn E b a c) := by
  intro ε hε l u hl hlt hu _ hhigh
  let S := fun H : ℕ => idealBall K ⌊c*(H:ℝ)^n⌋₊
  let U := fun H => primePool K H u
  let T := fun H (_ : Ideal (𝓞 K) → ℕ) => bandColumns K H l u
  refine estimate_of_grid hn E hk h4 hθ ha hac hε.1 b hband hb S U T (fun _ _ => 1)
    _ (hgrid ε hε l u hl hlt hu) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
    have hx : 1 < (H:ℝ) := by exact_mod_cast hH
    obtain ⟨r,hi,ho,he⟩ := ordered_band (window K n a c H) ⌊c*(H:ℝ)^n⌋₊ sdiff_subset
      hx hlt (discrepancy hn E b a c H)
    exact ⟨Subset.refl _,r,⟨hi,ho⟩,(filter_subset ..).trans (primePool_subset_power K hx.le hε hhigh),
      band_range K hx.le hl hu,fun _ _ => by norm_num,he⟩
  · intro L hL
    obtain ⟨κ₀,C₀,hk₀,hc₀,hh⟩ := band_model hn E hk h4 hθpos hθ ha hac hε hl hu hL
    refine ⟨κ₀,C₀,hk₀,hc₀,?_⟩
    intro κ C hκ hκ' hc η hη
    filter_upwards [hh κ C hκ hκ' hc η hη] with H h
    exact h M b hband

end MaynardBilinear

namespace MaynardBilinear

open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardClassOrbit
open MaynardTruncated MaynardQuantitativeBrun MaynardMixedModes
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ H Y : ℕ}
  {c ε τ l u w X : ℝ}

private theorem mesh_limit (hw : 0 < w) (hw' : w ≤ 1) (hY : 2*X ≤ (Y:ℝ))
    {t : ℤ} (ht : meshLeft w t ≤ X) : meshLeft w t * (1+w) ≤ (Y:ℝ) := by
  rw [mul_comm]
  exact (mul_le_mul (by linarith : 1+w ≤ 2) ht (meshLeft_pos hw t).le (by norm_num)).trans hY

theorem band_mesh (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 4*k ≤ n) (hε : buffer n ε) (hl : (k:ℝ)+ε ≤ l)
    (c u : ℝ) :
    meshEstimate K n c (fun H => primePool K H u)
      (fun H _ => bandColumns K H l u) (fun _ _ => 1) := by
  intro B hB L hL
  have hL' := (le_max_left ..).trans_lt hL
  obtain ⟨κ₀,C₀,R,hk₀,hc₀,hR,h⟩ := relative_mesh_contrast K ε hε.1 L B hL' hB.le
  refine ⟨κ₀,C₀,R,hk₀,hc₀,hR,?_⟩
  intro κ W hκ hκ' hW
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h κ W hκ hκ' hW,cutoff_le_power hκ (hc₀.trans_le hW) hε.1,
    hlog.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with H he hz hh hH
  intro Y z w S r hr i j X hX hXY Z hZ d hd hNd I f hf s F hF hF'
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hw : 0 < w := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith)
  have hdeg : Module.finrank ℚ K = n :=
    E.toLinearEquiv.finrank_eq.symm.trans (MaynardPureNorm.radical_finrank hn θ)
  have ht : ε*n ≤ l := by linarith only [hl,(small_buffer hk h4 hε).2.1,hε.1]
  have hc (P) (hp : P ∈ bandColumns K H l u) : (primorial z).Coprime P.absNorm :=
    subprimorial hz (band_rough_both hdeg ht h₁ hr hp
      (primePool_prime P (mem_filter.mp hp).1).ne_zero le_rfl)
  obtain ⟨ha,hp⟩ := band_block_conditions h₁
    (show ε ≤ l by linarith [Nat.cast_nonneg (α:=ℝ) k]) hr S i j
  have hh' := he X hX Z hZ _ ha hp hd hNd (I:=I) (V:=1) isCoprime_one_left hf s F
    (fun t _ => hF t) (fun t _ => hF' t)
  rw [OneMemClass.coe_one,map_one,Nat.cast_one,div_one] at hh'
  apply (norm_sum_le ..).trans
  refine le_trans (le_of_eq ?_) hh'
  exact sum_congr rfl fun t ht' => congrArg norm
    (centered_band_sum hw (mesh_limit hw hw' hXY (hZ t ht')) S r i j hc
      (relativeWeight I f d s (F t)))

private theorem signed_double_sum {α β : Type*} (W : Finset α) (Z : Finset β)
    (f : α → β → ℂ) (σ d : α → ℝ) {R M : ℝ}
    (hR : 0 ≤ R) (hs : ∀ V ∈ W, |σ V| = 1)
    (hf : ∀ V ∈ W, ∑ t ∈ Z, ‖f V t‖ ≤ R/d V)
    (hm : ∑ V ∈ W, 1/d V ≤ M) :
    ‖∑ t ∈ Z, ∑ V ∈ W, σ V • f V t‖ ≤ M*R := by
  rw [sum_comm,mul_comm M]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hR)
  rw [mul_sum]
  apply sum_le_sum
  intro V hv
  rw [←Finset.smul_sum,norm_smul,Real.norm_eq_abs,hs V hv,one_mul,mul_one_div]
  exact (norm_sum_le ..).trans (hf V hv)

set_option maxHeartbeats 600000 in
theorem crossing_mesh (K : Type) [Field K] [NumberField K]
    (n k : ℕ) (c ε : ℝ) (hτ : 0 < τ) (ht : τ ≤ ε) :
    let U := fun H : ℕ => pool K H ⌊(H:ℝ)^τ⌋₊ (lowerCut n k ε)
    meshEstimate K n c U
      (fun H r => crossed (U H) r ((H:ℝ)^((k:ℝ)+2*ε))) (fun H => parity (U H)) := by
  intro U B hB L hL
  have hL' := (le_max_left ..).trans_lt hL
  obtain ⟨κ₀,C₀,R,hk₀,hc₀,hR,h⟩ := relative_mesh_contrast K τ hτ L B hL' hB.le
  obtain ⟨M,hM,hMass⟩ := extension_mass K hτ
    (show τ ≤ (k:ℝ)+2*ε by linarith [Nat.cast_nonneg (α:=ℝ) k])
  refine ⟨κ₀,C₀,M*R,hk₀,hc₀,by positivity,?_⟩
  intro κ W hκ hκ' hW
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h κ W hκ hκ' hW,cutoff_le_power hκ (hc₀.trans_le hW) hτ,
    hlog.eventually_ge_atTop 1,eventually_gt_atTop (1:ℕ),ht'.eventually_ge_atTop 2,
    pool_modulus_coprime K hτ B] with H he hz hh hH hlarge hcop
  intro Y z w S r hr i j X hX hXY Z hZ d hd hNd I f hf s F hF hF'
  have h₁ : 1 < (H:ℝ) := by exact_mod_cast hH
  have hw : 0 < w := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith)
  let b := (H:ℝ)^((k:ℝ)+2*ε)
  let A := smallSets K H ⌊(H:ℝ)^τ⌋₊ (lowerCut n k ε) b
  have hc (P) (hp : P ∈ crossed (U H) r b) : (primorial z).Coprime P.absNorm :=
    subprimorial hz (crossed_in_range hp).2.1
  let G := fun V t => primeContrast
    (blockPrimes (crossPrimeBlock S (U H) r b i j V) (modulus V) w t)
    (screenedWindow K z (meshLeft w t) w) (modulus V) (relativeWeight I f d s (F t))
  refine le_trans (le_of_eq (congrArg norm (sum_congr (s₁:=Z) rfl
    (fun t ht => centered_crossing_sum hw (mesh_limit hw hw' hXY (hZ t ht)) hr.1 S i j hc
      (relativeWeight I f d s (F t)))))) ?_
  rw [mul_assoc M R w,mul_assoc M]
  refine signed_double_sum A Z G (fun V => (-1:ℝ)^(V.card+1)) (fun V => ((modulus V).absNorm:ℝ))
    (by positivity) (fun _ _ => by simp) ?_ (hMass H h₁ hlarge _)
  intro V hv
  have hs := mem_powerset.mp (mem_filter.mp hv).1
  let P : (Ideal (𝓞 K))⁰ := ⟨modulus V,mem_nonZeroDivisors_of_ne_zero (modulus_ne_zero hs)⟩
  obtain ⟨ha,hp⟩ := cross_block_conditions hr S b i j V
  exact he X hX Z hZ _ ha hp hd hNd (I:=I) (V:=P) (hcop hd hNd hs) hf s F
    (fun t _ => hF t) (fun t _ => hF' t)

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField Filter MaynardMaximal MaynardHarman MaynardCell MaynardLocalization
open MaynardFrozenSeries MaynardStatement MaynardPureNorm MaynardTruncated
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c : ℝ}

theorem actual_typeII (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h4 : 4*k ≤ n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) (b : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hb : ∀ i, 1 ≤ (b i).val) :
    typeIITruncation K n k a c (discrepancy hn E b a c) ∧
      typeIIBandEstimate K n k a c (discrepancy hn E b a c) := by
  constructor
  · apply truncation_of_grid hn E hk h4 hθpos hθ ha hac b hband hb
    intro ε hε τ hτ ht
    exact grid_of_mesh hn E k (ha.trans hac) hε.1 _ _ _
      (fun _ _ _ _ _ => by simp [parity]) (crossing_mesh K n k c ε hτ ht)
  · apply band_of_grid hn E hk h4 hθpos hθ ha hac b hband hb
    intro ε hε l u hl _ _
    exact grid_of_mesh hn E k (ha.trans hac) hε.1 _ _ _
      (fun _ _ _ _ _ => by norm_num) (band_mesh hn E hk h4 hε hl c u)

theorem positive_limit (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  have hn0 : 0 < n := by omega
  have hθpos : 0 < θ := by omega
  have hc : 0 < singularRatio K n θ (n-k) / dedekindZeta_residue K / (n:ℝ) := by
    have hs := (singular_ratio_convergence K (by omega) (by omega) (Nat.sub_le n k)
      hθpos hθ E).2.2.1
    exact div_pos (div_pos hs (dedekindZeta_residue_pos K)) (Nat.cast_pos.mpr hn0)
  apply positive_limit_of_interior hk hn hθ2 hθ hc
  intro M hM b hb hint
  obtain ⟨a,c,ha,hac,hband⟩ := positive_norm_band hM hb
  have hcell : MaynardCell.inBand (n:=n) (k:=k) θ b a c := hband
  obtain ⟨htrunc,hest⟩ := actual_typeII hn0 E hk hn hθpos hθ ha hac b hcell hint
  have hlow := initial_sift_of_typeII hk hn E hθpos hθ ha hac hcell htrunc
  apply cell_limit_of_sieve hk hn E ha hac hcell
  rcases hn.eq_or_lt with he|he
  · subst n
    exact critical_comparison hk E hθpos hθ ha hac b hlow hest
  · exact strict_comparison hk he ha hac _ hlow hest

theorem normalized_limit (n k θ : ℕ) (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  have hn' : 0 < n := by omega
  let := radicalField hn' hθ
  let := radical_number_field hn' hθ
  let E : RationalOrder n θ ≃ₐ[ℚ] RadicalAlgebra n θ := AlgEquiv.refl
  exact positive_limit hk hn hθ2 hθ E

end MaynardBilinear
