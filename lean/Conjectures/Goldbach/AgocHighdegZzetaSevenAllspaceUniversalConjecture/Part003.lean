import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part002
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2

-- SmallMoment
section
open scoped BigOperators
namespace Seven
noncomputable section

set_option maxRecDepth 4096 in
/-- Numerical hypotheses on a scale t with log-volume t^100. -/
structure MomentScale (t C A : ℝ) : Prop where
  large : 32 ≤ t
  cover : 3 * C + 1 ≤ t
  width : 2 * t^20 * (t^100)^3 < Real.exp t
  ratios : 3 * unitStripC * (1 + 6*C) ≤ t
  layer : 144 * unitLayerC^2 * C * A^4 ≤ t^2

open Filter

private lemma exp_dominates (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, 2 * t^n < Real.exp t := by
  filter_upwards [(Real.isLittleO_pow_exp_atTop (n := n)).bound
    (by norm_num : (0 : ℝ) < 1/4), eventually_ge_atTop (0:ℝ)] with t h ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht n),
    abs_of_pos (Real.exp_pos _)] at h
  linarith [Real.exp_pos t]

set_option maxRecDepth 4096 in
theorem moment_scale_eventually (C A : ℝ) :
    ∀ᶠ t : ℝ in atTop, MomentScale t C A := by
  filter_upwards [eventually_ge_atTop (32:ℝ), eventually_ge_atTop (3*C+1),
    exp_dominates (20 + 100 * 3),
    eventually_ge_atTop (3 * unitStripC * (1+6*C)),
    eventually_ge_atTop (144 * unitLayerC^2 * C * A^4)] with t ht hC hE hR hA
  have ht1 : 1 ≤ t := by linarith
  refine ⟨ht,hC,?_,hR,hA.trans (by nlinarith)⟩
  rwa [pow_add, pow_mul, ← mul_assoc] at hE

namespace MomentScale
variable {t C A : ℝ} (h : MomentScale t C A) {k N : ℕ}
include h

lemma one : 1 ≤ t := by linarith [h.large]

set_option maxRecDepth 4096 in
lemma gap (hk : (k:ℝ) ≤ t^20) :
    2 * (k:ℝ) * Real.exp (-t) < 1 / (t^100)^3 := by
  have ht : 0 < t := zero_lt_one.trans_le h.one
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  calc
    _ ≤ 2 * t^20 * (t^100)^3 := by gcongr
    _ < _ := h.width

lemma small (hk : (k:ℝ) ≤ t^20) :
    4 * (k:ℝ) * (t^52 * Real.sqrt k) ≤ t^100 * Real.sqrt k := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ t * t^20 * t^52 := by gcongr; linarith [h.large]
    _ = t^73 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht (by decide)

lemma big (hk : (k:ℝ) ≤ t^20) (hn : (N:ℝ) ≤ t^101) :
    32 * (N:ℝ) * (k:ℝ)^2 * (t^52 * Real.sqrt k)^3 ≤
      (t^100 * Real.sqrt k)^3 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  rw [mul_pow, mul_pow (t^100), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ t * t^101 * (t^20)^2 * (t^52)^3 := by gcongr; exact h.large
    _ = t^298 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ ht (by decide)

lemma layer_bound (k : ℕ) :
    144 * k * unitLayerC^2 * t^2 * (C * t^100) * A^4 ≤
      (t^52 * Real.sqrt k)^2 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    _ = 144 * unitLayerC^2 * C * A^4 * (k * t^102) := by ring
    _ ≤ t^2 * (k * t^102) := mul_le_mul_of_nonneg_right h.layer (by positivity)
    _ = _ := by ring

lemma layers_bound (hC : 1 ≤ C) :
    (⌊3 * (C * t^100)⌋₊ : ℝ) + 1 ≤ t^101 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := zero_lt_one.trans_le hC
  calc
    _ ≤ 3 * (C * t^100) + t^100 := add_le_add (Nat.floor_le (by positivity)) (one_le_pow₀ ht)
    _ = (3 * C + 1) * t^100 := by ring
    _ ≤ t * t^100 := mul_le_mul_of_nonneg_right h.cover (by positivity)
    _ = _ := by ring

end MomentScale

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

set_option maxRecDepth 4096 in
lemma moment_ratio_bound {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength r.den = t^100)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) (hC : 1 ≤ C)
    (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100)) :
    ((unitNearDiffs m s (1 / (t^100)^3)).card : ℝ) ≤ t^3 := by
  classical
  have ht0 : 0 < t := zero_lt_one.trans_le h.one
  have hx' : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C * scaleLength r.den) := by
    rwa [ht]
  have hb := unitNearRatios_scale hr hm s hC hx'
  rw [unitNearRatios, Finset.card_image_of_injective _ (unitScale_injective hm), ht,
    ← Real.rpow_natCast_mul ht0.le, show ((100 : ℕ) : ℝ) * (1/50) = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hb
  apply hb.trans
  exact (mul_le_mul_of_nonneg_right h.ratios (sq_nonneg _)).trans (le_of_eq (by ring))

set_option maxRecDepth 4096 in
lemma MomentScale.error {t C A : ℝ} (h : MomentScale t C A)
    {k N : ℕ} (hk : (k:ℝ) ≤ t^20) (hn : (N:ℝ) ≤ t^101)
    {J : ℝ} (hj0 : 0 ≤ J) (hj : J ≤ t^3) :
    N * (J * (t^52 * Real.sqrt k)) ≤ (t^100)^2 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  have hk' : Real.sqrt k ≤ t^10 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact hk⟩)
  calc
    _ ≤ t^101 * (t^3 * (t^52 * t^10)) := by gcongr
    _ = t^166 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ ht (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem unit_small_moment (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength r.den = t^100)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A) :
    (𝔼 ξ, sparseRe s (unitQ q m z) a ξ ^ (2*k)) ≤
      (48 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2))^k := by
  let N := ⌊3 * (C*t^100)⌋₊ + 1
  have ht1 := h.one
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hGH : t ≤ 3 * (C * t^100) := by
    have hv : t ≤ t^100 := by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 100 by decide)
    have hm' := mul_le_mul_of_nonneg_right hC (pow_nonneg ht0.le 100)
    linarith
  have hN : (N:ℝ) ≤ t^101 := by simpa [N] using h.layers_bound hC
  have hnG : 3 * (C*t^100) < N * t := by
    have hb : 3 * (C*t^100) < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one (3 * (C*t^100))
    exact hb.trans_le (le_mul_of_one_le_right (by positivity) ht1)
  have hw : 1 / (t^100)^3 ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (one_le_pow₀ ht1))
  have he := unit_moment q hm hz s hq hk (show 0 < N from Nat.succ_pos _) hp ht1 hGH
    hnG hw (h.gap hkt) hx a hA ha (by positivity) (by positivity) (h.small hkt)
    (h.big hkt hN) (h.layer_bound k)
  have hvar : 0 ≤ ∑ u ∈ s, ‖a u‖^2 := by positivity
  have hj := moment_ratio_bound hr h ht hm s hC hx
  have herr := h.error hkt hN (Nat.cast_nonneg _) hj
  apply he.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_pow (t^100), Real.sq_sqrt (Nat.cast_nonneg k)]
  linarith only [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg k) hvar]

lemma complex_moment {Ω : Type*} [Fintype Ω] (f : Ω → ℂ)
    {k : ℕ} (hk : 0 < k) {U : ℝ} (hu : 0 ≤ U)
    (hr : (𝔼 w, (f w).re^(2*k)) ≤ U^k)
    (hi : (𝔼 w, (f w).im^(2*k)) ≤ U^k) :
    (𝔼 w, ‖f w‖^(2*k)) ≤ (8 * U)^k := by
  have he := add_two_moments hk hu (fun w => |(f w).re|) (fun w => |(f w).im|)
    (by simpa only [(even_two_mul k).pow_abs] using hr)
    (by simpa only [(even_two_mul k).pow_abs] using hi)
  exact le_trans (Finset.expect_le_expect fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_le_abs_re_add_abs_im _) _) he

set_option maxRecDepth 4096 in
theorem unit_complex_moment (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength r.den = t^100)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A) :
    (𝔼 ξ : AddChar Γ ℂ, ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖^(2*k)) ≤
      (8 * (48 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2)))^k := by
  apply complex_moment _ hk (by positivity)
  · simp only [Complex.re_sum]
    exact unit_small_moment q hr h ht hm hz s hC hx hq hk hkt hp a hA ha
  let a' (i : ℤ × ℤ) := -Complex.I * a i
  have hh (i) : ‖a' i‖ = ‖a i‖ := by simp [a']
  have hi := unit_small_moment q hr h ht hm hz s hC hx hq hk hkt hp a' hA
    (fun u hu => (hh u).trans_le (ha u hu))
  have he (i) (ξ : AddChar Γ ℂ) :
      (a' i * ξ (unitQ q m z i)).re = (a i * ξ (unitQ q m z i)).im := by
    unfold a'
    rw [mul_assoc]
    simp
  simp only [hh, sparseRe, he] at hi
  simpa only [Complex.im_sum] using hi

open scoped Classical

def chance {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  𝔼 x, if E x then (1 : ℝ) else 0

lemma moment_chance {Ω : Type*} [Fintype Ω] {f : Ω → ℂ} {k : ℕ} {U T : ℝ}
    (hm : (𝔼 w, ‖f w‖^(2*k)) ≤ U^k) (ht : 0 < T) (hu : 0 ≤ U)
    (hc : 4 * U ≤ T^2) : chance (fun w => T ≤ ‖f w‖) ≤ (1/4 : ℝ)^k := by
  apply le_of_mul_le_mul_right _ (pow_pos ht (2*k))
  unfold chance
  rw [Finset.expect_mul]
  calc
    _ ≤ 𝔼 w, ‖f w‖^(2*k) := by
      refine Finset.expect_le_expect fun w _ => ?_
      split
      · rw [one_mul]
        exact pow_le_pow_left₀ ht.le (by assumption) _
      rw [zero_mul]
      positivity
    _ ≤ U^k := hm
    _ ≤ _ := by
      rw [pow_mul T, ← mul_pow]
      exact pow_le_pow_left₀ hu (by linarith) k

theorem chance_cover {Ω ι : Type*} [Fintype Ω] (E : Ω → Prop)
    (s : Finset ι) (U : ι → Ω → Prop) (h : ∀ x, E x → ∃ i ∈ s, U i x)
    {V : ℝ} (hu : ∀ i ∈ s, chance (U i) ≤ V) :
    chance E ≤ s.card * V := by
  have he (x : Ω) : (if E x then (1:ℝ) else 0) ≤ ∑ i ∈ s, if U i x then (1:ℝ) else 0 := by
    split
    · rename_i hx
      obtain ⟨i,hi,hx'⟩ := h x hx
      have ht := Finset.single_le_sum (f := fun j => if U j x then (1:ℝ) else 0)
        (by intro j _; split <;> norm_num) hi
      rwa [ite_eq_left hx'] at ht
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  unfold chance at *
  apply le_trans (Finset.expect_le_expect fun x _ => he x)
  rw [Finset.expect_sum_comm]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hu

set_option maxRecDepth 4096 in
theorem unit_small_tail (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength r.den = t^100)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {T : ℝ} (hT : 0 < T)
    (hsize : 1536 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2) ≤ T^2) :
    chance (fun ξ : AddChar Γ ℂ => T ≤ ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖) ≤
      (1/4 : ℝ)^k :=
  moment_chance (unit_complex_moment q hr h ht hm hz s hC hx hq hk hkt hp a hA ha)
    hT (by positivity) (by linarith only [hsize])

end
end Seven
end

-- MaskMoment
section
open scoped BigOperators
namespace Seven
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ]

lemma mask_count_single {s T : Finset ι} (hs : s ⊆ T)
    (x : ι → Γ) (k : ℕ) (d : Γ) :
    maskCount s x k d ^ 2 ≤
      𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ T, χ (x i)‖ ^ (2*(2*k)) := by
  have hle : maskCount s x k d ≤ maskCount T x k d :=
    mask_count_move id Function.injective_id (fun _ hi => hs hi) (fun _ _ he => he)
  rw [← mask_count_squares]
  exact (pow_le_pow_left₀ (mask_count_nonneg _ _ _ _) hle _).trans
    (Finset.single_le_sum (f := fun y => maskCount T x k y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ d))

/-- Unnormalised coefficient bounds on the same enlarged box. -/
theorem mask_unit_coefficients (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength r.den = t^100)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : ((2*k:ℕ):ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow T (unitFrequency m z) (2*(2*k)+2)))
    (hA : 1 ≤ A) :
    let M := (8 * (48 * ((2*k:ℕ):ℝ) * ((t^100)^2 + T.card)))^k
    maskCount s (unitQ q m z) k 0 ≤ M ∧
    ∀ d ≠ 0, Real.sqrt U.card * maskCount s (unitQ q m z) k d ≤ M := by
  let M := (8 * (48 * ((2*k:ℕ):ℝ) * ((t^100)^2 + T.card)))^k
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbound : (𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ T, χ (unitQ q m z i)‖ ^ (2*(2*k))) ≤
      M ^ 2 := by
    have he := unit_complex_moment q hr h ht hm hz T hC hx hq (by omega) hkt hp
      (fun _ => 1) hA (fun _ _ => by simpa using hA)
    dsimp only [M]
    rw [← pow_mul, mul_comm k 2]
    simpa using he
  have hshort : Set.InjOn q (shortWindow T (unitFrequency m z) (2*k)) := by
    refine hp.mono ?_
    rintro y ⟨p, hi, hd, he⟩
    exact ⟨p, hi, by omega, he⟩
  refine ⟨(sq_le_sq₀ (mask_count_nonneg _ _ _ _) hM).mp
    ((mask_count_single hs _ k 0).trans hbound), ?_⟩
  intro d hd
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mask_count_nonneg _ _ _ _)) hM).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mask_unit_gain q hm z hs hU hshort hd).trans hbound

def maskOff (s : Finset ι) (x : ι → Γ) (k : ℕ) : Finset Γ :=
  ((maskWords s k).image (maskDiff x)).erase 0

omit [Fintype Γ] in
theorem mask_off_card (s : Finset ι) (x : ι → Γ) (k : ℕ) :
    (maskOff s x k).card ≤ s.card ^ (2*k) :=
  Finset.card_erase_le.trans (mask_count_support s x k)

omit [Fintype Γ] in
lemma mask_off_zero {s : Finset ι} {x : ι → Γ} {k : ℕ} {d : Γ}
    (hd : d ≠ 0) (hn : d ∉ maskOff s x k) : maskCount s x k d = 0 := by
  have hempty : ((maskWords s k).filter fun w => maskDiff x w = d) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hn (Finset.mem_erase.mpr ⟨hd, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mp hw⟩⟩)
  rw [maskCount, hempty, Finset.card_empty, Nat.cast_zero]

theorem mask_weight_expansion {α : Type*} [Fintype α]
    (s : Finset ι) (x : ι → Γ) (k : ℕ) (μ : α → ℝ) (ξ : α → AddChar Γ ℂ) :
    (∑ j, μ j * ‖∑ i ∈ s, ξ j (x i)‖ ^ (2*k)) =
      ∑ d, maskCount s x k d * ∑ j, μ j * (ξ j d).re := by
  have hre (j : α) := congrArg Complex.re (mask_count_fourier s x k (ξ j))
  simp only [fiberFourier, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  simp_rw [← hre, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _


/-- An averaged control of the nonzero matrix coefficients suffices. -/
theorem mask_weighted_moment {α : Type*} [Fintype α]
    {s : Finset ι} {x : ι → Γ} {k : ℕ} {M ρ E H : ℝ}
    (hρ : 0 < ρ) (hM : maskCount s x k 0 ≤ M)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x k d ≤ M)
    (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ξ : α → AddChar Γ ℂ)
    (P : Γ → ℝ) (hP : ∀ d ∈ maskOff s x k, 0 ≤ P d)
    (hsum : ∑ d ∈ maskOff s x k, P d ≤ H * ∑ j, μ j)
    (hE : 0 ≤ E)
    (hcoeff : ∀ d ∈ maskOff s x k,
      ∑ j, μ j * (ξ j d).re ≤ P d + E * ∑ j, μ j) :
    (∑ j, μ j * ‖∑ i ∈ s, ξ j (x i)‖ ^ (2*k)) ≤
      (M * (1 + H / ρ) + E * (s.card : ℝ) ^ (2*k)) * ∑ j, μ j := by
  let V := ∑ j, μ j
  have hV : 0 ≤ V := Finset.sum_nonneg fun j _ => hμ j
  have hM0 := (mask_count_nonneg _ _ _ _).trans hM
  let p := fun d => if d ∈ maskOff s x k then P d else 0
  have hp : ∑ d, p d ≤ H * V := by simpa [p, V, ← Finset.sum_filter] using hsum
  have hpt (d : Γ) :
      maskCount s x k d * (∑ j, μ j * (ξ j d).re) ≤
      (if d = 0 then M * V else 0) + M / ρ * p d + maskCount s x k d * (E * V) := by
    by_cases hd : d = 0
    · subst d
      have he : (∑ j, μ j * (ξ j 0).re) = V := by simp [V]
      rw [he, ite_eq_left rfl]
      have hz : p 0 = 0 := by simp [p, maskOff]
      rw [hz, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_right hM hV).trans
        (le_add_of_nonneg_right (mul_nonneg (mask_count_nonneg _ _ _ _) (mul_nonneg hE hV)))
    rw [ite_eq_right hd, zero_add]
    by_cases hm : d ∈ maskOff s x k
    · have hpd : p d = P d := ite_eq_left hm
      have hdiv : maskCount s x k d ≤ M / ρ := (le_div_iff₀ hρ).mpr
        ((mul_comm _ _).trans_le (hoff d hd))
      rw [hpd]
      refine (mul_le_mul_of_nonneg_left (hcoeff d hm) (mask_count_nonneg _ _ _ _)).trans ?_
      rw [mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hdiv (hP d hm)) _
    · rw [mask_off_zero hd hm, show p d = 0 from ite_eq_right hm]
      simp
  rw [mask_weight_expansion]
  refine (Finset.sum_le_sum fun d _ => hpt d).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    mask_count_mass]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (0 : Γ))]
  exact le_trans
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hp (div_nonneg hM0 hρ.le)) _) _)
    (by dsimp only [V]; exact le_of_eq (by ring))

end
end Seven
end

-- MaskPlane
section
open scoped InnerProductSpace
namespace Seven
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection using the real inner product. -/
structure MaskPlane (P : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ
  idem : ∀ x, P (P x) = P x

namespace MaskPlane

variable {P : E →ₗ[ℝ] E}

lemma energy (h : MaskPlane P) (x : E) : ⟪P x, x⟫_ℝ = ‖P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← h.symm, h.idem]

lemma energy' (h : MaskPlane P) (x : E) : ⟪x, P x⟫_ℝ = ‖P x‖^2 := by
  rw [← h.symm, h.energy]

lemma contract (h : MaskPlane P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have he := real_inner_le_norm (P x) x
  rw [h.energy, sq] at he
  by_cases hz : P x = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hz)

lemma compl (h : MaskPlane P) : MaskPlane (LinearMap.id - P) := by
  constructor
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right, h.symm]
  · intro x
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h.idem, sub_self, sub_zero]

lemma comp {Q : E →ₗ[ℝ] E} (h : MaskPlane P) (g : MaskPlane Q)
    (hc : ∀ x, P (Q x) = Q (P x)) : MaskPlane (P.comp Q) := by
  constructor
  · intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.symm, g.symm, hc y]
  · intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hc, g.idem, h.idem]

lemma join_energy (h : MaskPlane P) (x y : E) :
    ‖P x + (y - P y)‖ ^ 2 ≤ ‖P x‖ ^ 2 + ‖y‖ ^ 2 := by
  have horth : ⟪P x, y - P y⟫_ℝ = 0 := by rw [h.symm, map_sub, h.idem, sub_self, inner_zero_right]
  have hb : ‖y - P y‖ ≤ ‖y‖ := h.compl.contract y
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    horth, real_inner_comm (P x) (y - P y), horth, add_zero, zero_add,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hb _) _

end MaskPlane

/-- Bessel bound for projections with a uniform angle bound on distinct ranges. -/
theorem mask_plane_bessel {α : Type*} (D : Finset α) (P : α → E →ₗ[ℝ] E)
    (hp : ∀ d ∈ D, MaskPlane (P d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ∀ x : E, ‖P d (P e x)‖ ≤ δ * ‖x‖)
    (x : E) : (∑ d ∈ D, ‖P d x‖ ^ 2) ≤ (1 + D.card * δ) * ‖x‖ ^ 2 := by
  classical
  let S := ∑ d ∈ D, ‖P d x‖ ^ 2
  let F := ∑ d ∈ D, P d x
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ⟪F, x⟫_ℝ = S := by
    dsimp only [F]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun d hd => (hp d hd).energy x
  have hde (d) (hd : d ∈ D) (e) (he : e ∈ D) :
      ⟪P d x, P e x⟫_ℝ ≤
      (if e = d then ‖P d x‖ ^ 2 else 0) + δ * ‖P d x‖ * ‖P e x‖ := by
    by_cases h : e = d
    · subst e
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right h, zero_add]
    have hinner : ⟪P d x, P e x⟫_ℝ = ⟪P d x, P d (P e x)⟫_ℝ := by
      rw [← (hp d hd).symm, (hp d hd).idem]
    have hle := hpair d hd e he (Ne.symm h) (P e x)
    rw [(hp e he).idem] at hle
    rw [hinner, mul_assoc, mul_left_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  have hrow (d) (hd : d ∈ D) :
      ⟪P d x, F⟫_ℝ ≤ ‖P d x‖ ^ 2 + δ * ‖P d x‖ * ∑ e ∈ D, ‖P e x‖ := by
    dsimp only [F]
    rw [inner_sum]
    refine (Finset.sum_le_sum fun e he => hde d hd e he).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hd, ← Finset.mul_sum]
  have hcs : (∑ d ∈ D, ‖P d x‖) ^ 2 ≤ D.card * S := by
    simpa [S] using Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun d => ‖P d x‖)
  have hf : ‖F‖ ^ 2 ≤ (1 + D.card * δ) * S := by
    dsimp only [F]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine (Finset.sum_le_sum fun d hd => hrow d hd).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [S] at *
    linarith only [mul_le_mul_of_nonneg_left hcs hδ]
  by_cases hs0 : S = 0
  · change S ≤ _
    rw [hs0]
    positivity
  have hbound := pow_le_pow_left₀ hs (show S ≤ ‖F‖ * ‖x‖ from he ▸ real_inner_le_norm F x) 2
  rw [mul_pow] at hbound
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hs (Ne.symm hs0))
  rw [← sq, mul_right_comm]
  exact hbound.trans (mul_le_mul_of_nonneg_right hf (sq_nonneg _))

end
end Seven
end

-- MaskProduct
section
open scoped InnerProductSpace
namespace Seven
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Successively discarding the ranges of one-coordinate projections. -/
def maskNo (P : ι → E →ₗ[ℝ] E) : List ι → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | i :: l => (LinearMap.id - P i).comp (maskNo P l)

def maskAny (P : ι → E →ₗ[ℝ] E) (l : List ι) : E →ₗ[ℝ] E :=
  LinearMap.id - maskNo P l

lemma mask_no_intertwine {P Q : ι → E →ₗ[ℝ] E} (l : List ι) (M : E →ₗ[ℝ] E)
    (h : ∀ i ∈ l, ∀ x, P i (M x) = M (Q i x)) (x : E) :
    maskNo P l (M x) = M (maskNo Q l x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [maskNo, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem i hj)), h i (by simp), map_sub]

lemma mask_any_intertwine {P Q : ι → E →ₗ[ℝ] E} (l : List ι) (M : E →ₗ[ℝ] E)
    (h : ∀ i ∈ l, ∀ x, P i (M x) = M (Q i x)) (x : E) :
    maskAny P l (M x) = M (maskAny Q l x) := by
  simp only [maskAny, LinearMap.sub_apply, LinearMap.id_apply,
    mask_no_intertwine l M h, map_sub]

lemma mask_no_plane {P : ι → E →ₗ[ℝ] E} (l : List ι)
    (hp : ∀ i, MaskPlane (P i)) (h : ∀ i j, ∀ x, P i (P j x) = P j (P i x)) :
    MaskPlane (maskNo P l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons i l ih =>
    refine (hp i).compl.comp ih ?_
    intro x
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    rw [mask_no_intertwine (P := P) (Q := P) l (P i) (fun j _ => h j i)]

lemma mask_any_plane {P : ι → E →ₗ[ℝ] E} (l : List ι)
    (hp : ∀ i, MaskPlane (P i)) (h : ∀ i j, ∀ x, P i (P j x) = P j (P i x)) :
    MaskPlane (maskAny P l) := (mask_no_plane l hp h).compl

lemma mask_no_contract {P : ι → E →ₗ[ℝ] E} (l : List ι)
    (hp : ∀ i, MaskPlane (P i)) (x : E) : ‖maskNo P l x‖ ≤ ‖x‖ := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact ((hp i).compl.contract (maskNo P l x)).trans ih

lemma mask_any_cons {P : ι → E →ₗ[ℝ] E} (i : ι) (l : List ι)
    (hp : MaskPlane (P i)) (x : E) :
    ‖maskAny P (i :: l) x‖ ^ 2 ≤ ‖P i x‖ ^ 2 + ‖maskAny P l x‖ ^ 2 := by
  have he : maskAny P (i :: l) x = P i x + (maskAny P l x - P i (maskAny P l x)) := by
    simp only [maskAny, maskNo, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    abel
  rw [he]
  exact hp.join_energy _ _

theorem mask_any_bessel {α : Type*} (D : Finset α) (P : α → ι → E →ₗ[ℝ] E)
    (hp : ∀ d ∈ D, ∀ i, MaskPlane (P d i)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ∀ i x, ‖P d i (P e i x)‖ ≤ δ * ‖x‖)
    (l : List ι) (x : E) :
    (∑ d ∈ D, ‖maskAny (P d) l x‖ ^ 2) ≤
      l.length * (1 + D.card * δ) * ‖x‖ ^ 2 := by
  induction l with
  | nil => simp [maskAny, maskNo]
  | cons i l ih =>
    have h := mask_plane_bessel D (fun d => P d i) (fun d hd => hp d hd i) hδ
      (fun d hd e he hn => hpair d hd e he hn i) x
    refine (Finset.sum_le_sum fun d hd => mask_any_cons i l (hp d hd i) x).trans ?_
    rw [Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add h ih).trans_eq (by ring)

private lemma mask_comm_step {A B T : E →ₗ[ℝ] E} {a b : ℝ}
    (hA : MaskPlane A) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (ha : 0 ≤ a)
    (hab : ∀ x, ‖A (B x) - B (A x)‖ ≤ a * ‖x‖)
    (htb : ∀ x, ‖T (B x) - B (T x)‖ ≤ b * ‖x‖) (x : E) :
    ‖A (T (B x)) - B (A (T x))‖ ≤ (a + b) * ‖x‖ := by
  rw [← sub_add_sub_cancel (A (T (B x))) (A (B (T x))) (B (A (T x))),
    ← map_sub, add_comm a b, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hA.contract _).trans (htb x))
    ((hab (T x)).trans (mul_le_mul_of_nonneg_left (hT x) ha)))

private lemma mask_comm_compl (P Q : E →ₗ[ℝ] E) (x : E) :
    (LinearMap.id - P : E →ₗ[ℝ] E) ((LinearMap.id - Q : E →ₗ[ℝ] E) x) - (LinearMap.id - Q : E →ₗ[ℝ] E) ((LinearMap.id - P : E →ₗ[ℝ] E) x) =
      P (Q x) - Q (P x) := by
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  abel

private lemma mask_no_one {P : ι → E →ₗ[ℝ] E} {Q : E →ₗ[ℝ] E}
    (hp : ∀ i, MaskPlane (P i)) {i : ι} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, j ≠ i → ∀ x, P j (Q x) = Q (P j x))
    (hii : ∀ x, ‖P i (Q x) - Q (P i x)‖ ≤ a * ‖x‖)
    (l : List ι) (hn : l.Nodup) (x : E) :
    ‖maskNo P l ((LinearMap.id - Q : E →ₗ[ℝ] E) x) - (LinearMap.id - Q : E →ₗ[ℝ] E) (maskNo P l x)‖ ≤ a * ‖x‖ := by
  induction l generalizing x with
  | nil => simpa [maskNo] using mul_nonneg ha (norm_nonneg x)
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    by_cases he : j = i
    · subst j
      have h0 : ∀ y, ‖maskNo P l ((LinearMap.id - Q : E →ₗ[ℝ] E) y) -
          (LinearMap.id - Q : E →ₗ[ℝ] E) (maskNo P l y)‖ ≤ 0 * ‖y‖ := by
        intro y
        have hq := mask_no_intertwine (P := P) (Q := P) l Q
          (fun r hr => hc r (fun he => hj (he ▸ hr))) y
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hq, sub_self,
          norm_zero, zero_mul, le_refl]
      have hh := mask_comm_step (hp i).compl (mask_no_contract l hp) ha
        (fun y => by rw [mask_comm_compl]; exact hii y) h0 x
      rw [add_zero] at hh
      exact hh
    · have h0 : ∀ y, ‖(LinearMap.id - P j : E →ₗ[ℝ] E) ((LinearMap.id - Q : E →ₗ[ℝ] E) y) -
          (LinearMap.id - Q : E →ₗ[ℝ] E) ((LinearMap.id - P j : E →ₗ[ℝ] E) y)‖ ≤ 0 * ‖y‖ := by
        intro y
        rw [mask_comm_compl, hc j he, sub_self, norm_zero, zero_mul]
      have hh := mask_comm_step (hp j).compl (mask_no_contract l hp) (le_refl 0)
        h0 (fun y => ih hl y) x
      rw [zero_add] at hh
      exact hh


private lemma mask_no_commute {P Q : ι → E →ₗ[ℝ] E}
    (hp : ∀ i, MaskPlane (P i)) (hq : ∀ i, MaskPlane (Q i)) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ i j, i ≠ j → ∀ x, P i (Q j x) = Q j (P i x))
    (hii : ∀ i x, ‖P i (Q i x) - Q i (P i x)‖ ≤ a * ‖x‖)
    (l r : List ι) (hn : r.Nodup) (x : E) :
    ‖maskNo P l (maskNo Q r x) - maskNo Q r (maskNo P l x)‖ ≤ l.length * a * ‖x‖ := by
  induction l generalizing x with
  | nil => simp [maskNo]
  | cons i l ih =>
    have h1 (y : E) :
        ‖(LinearMap.id - P i : E →ₗ[ℝ] E) (maskNo Q r y) -
          maskNo Q r ((LinearMap.id - P i : E →ₗ[ℝ] E) y)‖ ≤ a * ‖y‖ := by
      rw [norm_sub_rev]
      exact mask_no_one hq (i := i) ha (fun j hj z => (hc i j hj.symm z).symm)
        (fun z => by rw [norm_sub_rev]; exact hii i z) r hn y
    have hh := mask_comm_step (hp i).compl (mask_no_contract l hp) ha h1 ih x
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ a]
    exact hh

/-- Only equal coordinates contribute to the commutator, so there is one
factor of the height. -/
theorem mask_any_commute {P Q : ι → E →ₗ[ℝ] E}
    (hp : ∀ i, MaskPlane (P i)) (hq : ∀ i, MaskPlane (Q i)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i j, i ≠ j → ∀ x, P i (Q j x) = Q j (P i x))
    (hpq : ∀ i x, ‖P i (Q i x)‖ ≤ δ * ‖x‖)
    (hqp : ∀ i x, ‖Q i (P i x)‖ ≤ δ * ‖x‖)
    (l : List ι) (hn : l.Nodup) (x : E) :
    ‖maskAny P l (maskAny Q l x) - maskAny Q l (maskAny P l x)‖ ≤
      2 * l.length * δ * ‖x‖ := by
  have hii (i) (y : E) : ‖P i (Q i y) - Q i (P i y)‖ ≤ 2 * δ * ‖y‖ := by
    rw [mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hpq i y) (hqp i y))
  rw [maskAny, maskAny, mask_comm_compl]
  exact (mask_no_commute hp hq (by positivity) hc hii l l hn x).trans_eq (by ring)

/-- For a vector in the unshifted range, a character shift is controlled by
the energies in both shifted ranges and a single commutator. -/
theorem mask_inner_shift {P Q R M : E →ₗ[ℝ] E}
    (hp : MaskPlane P) (hq : MaskPlane Q)
    (hM : ∀ y : E, ‖M y‖ = ‖y‖)
    (hplus : ∀ y, Q (M y) = M (P y)) (hminus : ∀ y, P (M y) = M (R y))
    {ε : ℝ} (hcomm : ∀ y, ‖P (Q y) - Q (P y)‖ ≤ ε * ‖y‖)
    {x : E} (hx : P x = x) :
    ⟪x, M x⟫_ℝ ≤ (‖Q x‖ ^ 2 + ‖R x‖ ^ 2) / 2 + ε * ‖x‖ ^ 2 := by
  have hfix : Q (M x) = M x := by rw [hplus, hx]
  have he : ⟪x, M x⟫_ℝ =
      ⟪Q x, P (M x)⟫_ℝ + ⟪x, P (Q (M x)) - Q (P (M x))⟫_ℝ := by
    rw [hq.symm, inner_sub_right, hfix, ← hp.symm, hx]
    ring
  rw [he]
  apply add_le_add
  · refine (real_inner_le_norm _ _).trans ?_
    rw [hminus, hM]
    nlinarith [sq_nonneg (‖Q x‖ - ‖R x‖)]
  · refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hcomm _) (norm_nonneg _)).trans_eq ?_
    rw [hM]
    ring

end
end Seven
end

-- MaskLow
section
open scoped InnerProductSpace
namespace Seven
noncomputable section

variable {ι Γ E α β : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype Γ] in
lemma mask_off_neg {s : Finset α} {x : α → Γ} {k : ℕ} {d : Γ} (h : d ∈ maskOff s x k) :
    -d ∈ maskOff s x k := by
  obtain ⟨hd, hw'⟩ := Finset.mem_erase.mp h
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
  refine Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hd, Finset.mem_image.mpr ⟨w.swap, ?_, ?_⟩⟩
  · obtain ⟨hp, hn⟩ := mem_maskWords.mp hw
    exact mem_maskWords.mpr ⟨hn, hp⟩
  · simp [maskDiff]

/-- Projection and modulation laws on the finite auxiliary space.
Angle bounds are required only on the indicated difference set. -/
structure MaskCoordinates (P : Γ → ι → E →ₗ[ℝ] E) (M : Γ → E →ₗ[ℝ] E)
    (D : Finset Γ) (δ : ℝ) : Prop where
  plane : ∀ d i, MaskPlane (P d i)
  commute : ∀ d e i j, i ≠ j → ∀ y, P d i (P e j y) = P e j (P d i y)
  pair : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ∀ i y, ‖P d i (P e i y)‖ ≤ δ * ‖y‖
  isometry : ∀ d y, ‖M d y‖ = ‖y‖
  shift : ∀ d e i y, P (d + e) i (M d y) = M d (P e i y)

variable {P : Γ → ι → E →ₗ[ℝ] E} {M : Γ → E →ₗ[ℝ] E} {D : Finset Γ} {δ : ℝ}

namespace MaskCoordinates

omit [DecidableEq Γ] [Fintype Γ] in
lemma plane_any (h : MaskCoordinates P M D δ) (l : List ι) (d : Γ) :
    MaskPlane (maskAny (P d) l) := by
  apply mask_any_plane l (h.plane d)
  intro i j y
  by_cases hi : i = j
  · rw [hi]
  exact h.commute d d i j hi y

omit [DecidableEq Γ] [Fintype Γ] in
lemma matrix_bound (h : MaskCoordinates P M D δ) (hδ : 0 ≤ δ)
    {d : Γ} (hd : d ∈ D) (hd' : d ≠ 0) (hz : 0 ∈ D)
    (l : List ι) (hl : l.Nodup) {f : E} (hf : maskAny (P 0) l f = f) :
    ⟪f, M d f⟫_ℝ ≤ (‖maskAny (P d) l f‖ ^ 2 + ‖maskAny (P (-d)) l f‖ ^ 2) / 2 +
      2 * l.length * δ * ‖f‖ ^ 2 := by
  apply mask_inner_shift (h.plane_any l 0) (h.plane_any l d) (h.isometry d) _ _ _ hf
  · exact mask_any_intertwine l (M d) (fun i _ y => by simpa using h.shift d 0 i y)
  · exact mask_any_intertwine l (M d) (fun i _ y => by simpa using h.shift d (-d) i y)
  · exact mask_any_commute (h.plane 0) (h.plane d) hδ (h.commute 0 d)
      (h.pair 0 hz d hd hd'.symm) (h.pair d hd 0 hz hd') l hl

omit [Fintype Γ] in
lemma energy_bound {s : Finset α} {x : α → Γ} {k : ℕ}
    (h : MaskCoordinates P M (insert 0 (maskOff s x k)) δ) (hδ : 0 ≤ δ)
    (l : List ι) (f : E) :
    (∑ d ∈ maskOff s x k,
      (‖maskAny (P d) l f‖ ^ 2 + ‖maskAny (P (-d)) l f‖ ^ 2) / 2) ≤
      l.length * (1 + (s.card : ℝ) ^ (2*k) * δ) * ‖f‖ ^ 2 := by
  let B := maskOff s x k
  have hmem {d} (hd : d ∈ B) : d ∈ insert 0 B := Finset.mem_insert_of_mem hd
  have hpos := mask_any_bessel B P (fun d _ => h.plane d) hδ
    (fun d hd e he => h.pair d (hmem hd) e (hmem he)) l f
  have hneg := mask_any_bessel B (fun d => P (-d)) (fun d _ => h.plane (-d)) hδ
    (fun d hd e he hn => h.pair (-d) (hmem (mask_off_neg hd)) (-e)
      (hmem (mask_off_neg he)) (fun hh => hn (neg_injective hh))) l f
  have hcard : (B.card : ℝ) ≤ (s.card : ℝ) ^ (2*k) := by exact_mod_cast mask_off_card s x k
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  refine ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_)
  rw [mul_two]
  exact (add_le_add hpos hneg).trans (by gcongr)

end MaskCoordinates

variable [Fintype β]

/-- Low multiplicities, in unnormalised Fourier coordinates.
The two representation bounds follow from mask_unit_coefficients. -/
theorem mask_low_tail {s : Finset α} {x : α → Γ} {k : ℕ}
    (h : MaskCoordinates P M (insert 0 (maskOff s x k)) δ) (hδ : 0 ≤ δ)
    (l : List ι) (hl : l.Nodup) {f : E} (hf : maskAny (P 0) l f = f)
    (μ : β → ℝ) (hμ : ∀ j, 0 ≤ μ j) (hn : ∑ j, μ j = ‖f‖ ^ 2)
    (ξ : β → AddChar Γ ℂ)
    (hc : ∀ d ∈ maskOff s x k, ∑ j, μ j * (ξ j d).re = ⟪f, M d f⟫_ℝ)
    {C ρ : ℝ} (hρ : 0 < ρ) (hC : maskCount s x k 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x k d ≤ C)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ (2*k) * (∑ j, if τ ≤ ‖∑ i ∈ s, ξ j (x i)‖ then μ j else 0) ≤
      (C * (1 + l.length * (1 + (s.card : ℝ) ^ (2*k) * δ) / ρ)
         + 2 * l.length * δ * (s.card : ℝ) ^ (2*k)) * ‖f‖ ^ 2 := by
  let R := fun d => (‖maskAny (P d) l f‖ ^ 2 + ‖maskAny (P (-d)) l f‖ ^ 2) / 2
  have hsum : (∑ d ∈ maskOff s x k, R d) ≤
      l.length * (1 + (s.card : ℝ) ^ (2*k) * δ) * ∑ j, μ j := by
    rw [hn]
    exact h.energy_bound hδ l f
  have hcoeff (d) (hd : d ∈ maskOff s x k) :
      ∑ j, μ j * (ξ j d).re ≤ R d + 2 * l.length * δ * ∑ j, μ j := by
    rw [hc d hd, hn]
    exact h.matrix_bound hδ (Finset.mem_insert_of_mem hd)
      (Finset.mem_erase.mp hd).1 (Finset.mem_insert_self _ _) l hl hf
  have hbound := mask_weighted_moment hρ hC hoff μ hμ ξ R
    (fun _ _ => by dsimp only [R]; positivity) hsum (by positivity) hcoeff
  rw [hn] at hbound
  refine le_trans ?_ hbound
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : τ ≤ ‖∑ i ∈ s, ξ j (x i)‖
  · rw [ite_eq_left hj, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hj _) (hμ j)
  · rw [ite_eq_right hj, mul_zero]
    exact mul_nonneg (hμ j) (by positivity)

end
end Seven
end

-- DisjointWalk
section
/- A disjoint choice argument for sums of projections. A single subset
approximates a fraction of the action on two prescribed vectors. -/
open scoped RealInnerProductSpace
open Finset

namespace Seven
noncomputable section
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma round_energy (x y : E) (p : ℝ) :
    p * ‖x + (1-p) • y‖^2 + (1-p) * ‖x - p • y‖^2 =
      ‖x‖^2 + p*(1-p)*‖y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private lemma round_choice (p U V W : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : p * U + (1-p)*V ≤ W) : U ≤ W ∨ V ≤ W := by
  by_cases hU : U ≤ W
  · exact Or.inl hU
  by_cases hV : V ≤ W
  · exact Or.inr hV
  have hmin : W < min U V := lt_min (lt_of_not_ge hU) (lt_of_not_ge hV)
  have h1 := mul_le_mul_of_nonneg_left (min_le_left U V) hp
  have h2 := mul_le_mul_of_nonneg_left (min_le_right U V) (sub_nonneg.mpr hp')
  linarith

def sampleError (x : ι → E) (s A : Finset ι) (p : ℝ) : E :=
  (∑ i ∈ A, x i) - p • (∑ i ∈ s, x i)

theorem sample_two (x y : ι → E) (s : Finset ι) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ A ⊆ s, ‖sampleError x s A p‖^2 + ‖sampleError y s A p‖^2 ≤
      p * ∑ i ∈ s, (‖x i‖^2 + ‖y i‖^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp [sampleError]⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,he⟩ := ih
    have hi' : i ∉ A := fun h => hi (hA h)
    have hu (f : ι → E) : sampleError f (insert i s) (insert i A) p =
        sampleError f s A p + (1-p) • f i := by
      simp only [sampleError, sum_insert hi, sum_insert hi', smul_add, sub_smul, one_smul]
      abel
    have hv (f : ι → E) : sampleError f (insert i s) A p =
        sampleError f s A p - p • f i := by
      simp only [sampleError, sum_insert hi, smul_add]
      abel
    rw [sum_insert hi]
    let U (A' : Finset ι) :=
      ‖sampleError x (insert i s) A' p‖^2 + ‖sampleError y (insert i s) A' p‖^2
    have hh : p * U (insert i A) + (1-p) * U A ≤
        p * ((‖x i‖^2 + ‖y i‖^2) + ∑ j ∈ s, (‖x j‖^2 + ‖y j‖^2)) := by
      unfold U
      rw [hu, hu, hv, hv]
      have hx := round_energy (sampleError x s A p) (x i) p
      have hy := round_energy (sampleError y s A p) (y i) p
      linarith only [hx, hy, he, sq_nonneg (p * ‖x i‖), sq_nonneg (p * ‖y i‖)]
    rcases round_choice _ _ _ _ hp hp' hh with hh|hh
    · exact ⟨insert i A, Finset.insert_subset_insert i hA, hh⟩
    · exact ⟨A,hA.trans (subset_insert _ _),hh⟩

open scoped Classical

/-- An upper bound for every ordered product using distinct labels. -/
def wordBound (P : ι → E →ₗ[ℝ] E) : ℕ → Finset ι → E → ℝ → Prop
  | 0, _, v, b => ‖v‖ ≤ b
  | n+1, s, v, b => ∀ i ∈ s, wordBound P n (s.erase i) (P i v) b

lemma wordBound_mono (P : ι → E →ₗ[ℝ] E) (n : ℕ)
    {s t : Finset ι} (h : t ⊆ s) {v : E} {b : ℝ} (hb : wordBound P n s v b) :
    wordBound P n t v b := by
  induction n generalizing s t v with
  | zero => exact hb
  | succ n ih =>
    rw [wordBound] at hb ⊢
    intro i hi
    exact ih (Finset.erase_subset_erase i h) (hb i (h hi))

lemma wordBound_combine (P : ι → E →ₗ[ℝ] E) (n : ℕ)
    (s A : Finset ι) (f : ι → E) {b c M : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : 0 ≤ b)
    (hm : (A.card : ℝ) ≤ M) (h : ∀ i ∈ A, wordBound P n s (f i) b) :
    wordBound P n s (c • ∑ i ∈ A, f i) (M*b) := by
  induction n generalizing f s with
  | zero =>
    simp only [wordBound] at h ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hc')
    apply le_trans (norm_sum_le _ _)
    apply le_trans (sum_le_sum h)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm hb
  | succ n ih =>
    simp only [wordBound] at h ⊢
    intro j hj
    rw [map_smul, map_sum]
    exact ih (s.erase j) (fun i => P j (f i)) (fun i hi => h i hi j hj)

lemma wordBound_move (P : ι → E →ₗ[ℝ] E) (n : ℕ)
    {s A : Finset ι} (hs : A ⊆ s) (v : E) {b c M : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : 0 ≤ b) (hm : (A.card : ℝ) ≤ M)
    (h : wordBound P (n+1) s v b) :
    wordBound P n (s \ A) (c • ∑ i ∈ A, P i v) (M*b) := by
  rw [wordBound] at h
  apply wordBound_combine P n (s \ A) A (fun i => P i v) hc hc' hb hm
  intro i hi
  apply wordBound_mono P n _ (h i (hs hi))
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
  exact mem_erase.mpr ⟨fun he => hj₂ (he.symm ▸ hi),hj₁⟩

open scoped InnerProductSpace

def frameMass (P : ι → E →ₗ[ℝ] E) (s : Finset ι) (v : E) : ℝ :=
  ∑ i ∈ s, ‖P i v‖^2

lemma frame_positive (P : ι → E →ₗ[ℝ] E) (s : Finset ι) (v : E) :
    0 ≤ frameMass P s v := sum_nonneg fun _ _ => sq_nonneg _

lemma frame_max [FiniteDimensional ℝ E] (P : ι → E →ₗ[ℝ] E)
    (s : Finset ι) (v : E) (hv : v ≠ 0) :
    ∃ g : E, ‖g‖ = 1 ∧ ∀ x, frameMass P s x ≤ frameMass P s g * ‖x‖^2 := by
  have he (x : E) (hh : x ≠ 0) :
      ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
  have hne : (Metric.sphere (0 : E) 1).Nonempty := ⟨_,he v hv⟩
  have hc : Continuous (frameMass P s) := by
    unfold frameMass
    exact continuous_finsetSum _ fun i _ => (P i).continuous_of_finiteDimensional.norm.pow 2
  obtain ⟨g,hg,h⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne hc.continuousOn
  refine ⟨g,by simpa [Metric.mem_sphere] using hg,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, frameMass]
  have hh : frameMass P s (‖x‖⁻¹ • x) ≤ frameMass P s g := h (he x hx)
  have eq : frameMass P s (‖x‖⁻¹ • x) = frameMass P s x / ‖x‖^2 := by
    simp only [frameMass, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, ← mul_sum, div_eq_inv_mul]
  rw [eq] at hh
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp hh

lemma frame_subsum {P : ι → E →ₗ[ℝ] E} {s T : Finset ι} {N : ℝ}
    (hp : ∀ i ∈ s, MaskPlane (P i)) (ht : T ⊆ s) (hn : 0 ≤ N)
    (h : ∀ x, frameMass P s x ≤ N * ‖x‖^2) (v : E) :
    ‖∑ i ∈ T, P i v‖ ≤ N * ‖v‖ := by
  let w := ∑ i ∈ T, P i v
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]
    positivity
  have hm (x : E) : (∑ i ∈ T, ‖P i x‖^2) ≤ N * ‖x‖^2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)) (h x)
  have he : ‖w‖^2 ≤ ∑ i ∈ T, ‖P i v‖ * ‖P i w‖ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(∑ i ∈ T, P i v), w⟫_ℝ ≤ _
    rw [sum_inner]
    refine sum_le_sum fun i hi => ?_
    have hpi := hp i (ht hi)
    have heq : ⟪P i v, w⟫_ℝ = ⟪P i v, P i w⟫_ℝ := by
      rw [← hpi.symm (P i v), hpi.idem]
    rw [heq]
    exact real_inner_le_norm _ _
  have h2 := (pow_le_pow_left₀ (sq_nonneg _) he 2).trans
    (sum_mul_sq_le_sq_mul_sq T (fun i => ‖P i v‖) (fun i => ‖P i w‖))
  have h3 := h2.trans (mul_le_mul (hm v) (hm w) (by positivity) (by positivity))
  have hw' := norm_pos_iff.mpr hw
  have h4 : ‖w‖^2 ≤ (N * ‖v‖)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hw' 2)
    linarith only [h3]
  exact le_of_sq_le_sq h4 (by positivity)

lemma frame_eigen {P : ι → E →ₗ[ℝ] E} {s : Finset ι} {g : E}
    (hp : ∀ i ∈ s, MaskPlane (P i)) (hg : ‖g‖ = 1)
    (h : ∀ x, frameMass P s x ≤ frameMass P s g * ‖x‖^2) :
    (∑ i ∈ s, P i g) = frameMass P s g • g := by
  have hn := frame_positive P s g
  have he : ⟪∑ i ∈ s, P i g, g⟫_ℝ = frameMass P s g := by
    rw [sum_inner]
    exact sum_congr rfl fun i hi => (hp i hi).energy _
  have hs := frame_subsum hp (Subset.rfl) hn h g
  rw [hg, mul_one] at hs
  rw [← sub_eq_zero, ← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_sq_le_sq _ le_rfl
  rw [norm_sub_sq_real, real_inner_smul_right, he, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hn, hg]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2]

def walkSum (P : ι → E →ₗ[ℝ] E) (s : Finset ι) (x : E) : E :=
  ∑ i ∈ s, P i x

lemma frame_sample {P : ι → E →ₗ[ℝ] E} {s T : Finset ι} {v g : E} {p N : ℝ}
    (ht : T ⊆ s) (hn : 0 < N) (hp : 0 < p) (hp' : p ≤ 1)
    (hN : 5 ≤ p^3 * N) (h : ∀ x, frameMass P s x ≤ N * ‖x‖^2)
    (hg : ‖g‖ = 1) (hv : ‖v‖ ≤ 2) :
    ∃ A ⊆ T, ‖walkSum P A v - p • walkSum P T v‖ ≤ p^2 * N ∧
      ‖walkSum P A g - p • walkSum P T g‖ ≤ p^2 * N := by
  obtain ⟨A,ha,he⟩ := sample_two (fun i => P i v) (fun i => P i g) T hp.le hp'
  have hm (x : E) : (∑ i ∈ T, ‖P i x‖^2) ≤ N * ‖x‖^2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)) (h x)
  rw [sum_add_distrib] at he
  have h1 := he.trans (mul_le_mul_of_nonneg_left (add_le_add (hm v) (hm g)) hp.le)
  rw [hg] at h1
  have hc : p * (N * ‖v‖^2 + N * 1^2) ≤ (p^2 * N)^2 := by
    have h2 := mul_le_mul_of_nonneg_left hN (mul_pos hp hn).le
    have h3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (mul_pos hp hn).le
    linarith only [h2,h3]
  have he' := h1.trans hc
  refine ⟨A,ha,le_of_sq_le_sq ?_ (by positivity), le_of_sq_le_sq ?_ (by positivity)⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans he'
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he'

private lemma real_scale_norm {p : ℝ} (hp : 0 ≤ p) (x : E) :
    ‖p • x‖ = p * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]

omit [InnerProductSpace ℝ E] in
private lemma norm_sub_le_tri (x y z : E) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma frame_walk_step {P : ι → E →ₗ[ℝ] E} {s T : Finset ι} {v g : E} {p N : ℝ}
    (hP : ∀ i ∈ s, MaskPlane (P i)) (ht : T ⊆ s)
    (hn : 0 < N) (hp : 0 < p) (hp' : p ≤ 1) (hN : 5 ≤ p^3 * N)
    (h : ∀ x, frameMass P s x ≤ N * ‖x‖^2)
    (hg : ‖g‖ = 1) {j : ℕ} (hj : (j : ℝ)^2 * p ≤ 1)
    (hv : ‖v - g‖ ≤ (j : ℝ)^2 * p)
    (htg : ‖walkSum P T g - N • g‖ ≤ 2 * j * p * N) :
    ∃ A ⊆ T, ‖(p*N)⁻¹ • walkSum P A v - g‖ ≤ ((j:ℝ)+1)^2 * p ∧
      ‖walkSum P (T \ A) g - N • g‖ ≤ 2 * ((j:ℝ)+1) * p * N := by
  have hv' : ‖v‖ ≤ 2 := by
    have hvv := norm_add_le (v-g) g
    rw [sub_add_cancel, hg] at hvv
    linarith
  obtain ⟨A,ha,he,he'⟩ := frame_sample ht hn hp hp' hN h hg hv'
  have ht' (x : E) : ‖walkSum P T x‖ ≤ N * ‖x‖ := frame_subsum hP ht hn.le h x
  have hpn := mul_pos hp hn
  refine ⟨A,ha,?_,?_⟩
  · have hy : ‖walkSum P T v - walkSum P T g‖ ≤ N * ((j:ℝ)^2 * p) := by
      have hy := (ht' (v-g)).trans (mul_le_mul_of_nonneg_left hv hn.le)
      simpa only [walkSum, map_sub, sum_sub_distrib] using hy
    have hde : ‖walkSum P T v - N • g‖ ≤ N * ((j:ℝ)^2 * p) + 2 * j * p * N :=
      (norm_sub_le_tri _ (walkSum P T g) _).trans (add_le_add hy htg)
    have hmul : ‖p • walkSum P T v - (p*N) • g‖ ≤
        p * (N * ((j:ℝ)^2 * p) + 2 * j * p * N) := by
      rw [mul_smul, ← smul_sub, real_scale_norm hp.le]
      exact mul_le_mul_of_nonneg_left hde hp.le
    apply le_of_mul_le_mul_left _ hpn
    rw [← real_scale_norm hpn.le, smul_sub, smul_inv_smul₀ hpn.ne']
    apply le_trans ((norm_sub_le_tri _ (p • walkSum P T v) _).trans (add_le_add he hmul))
    exact le_of_eq (by ring)
  have hy := norm_add_le (walkSum P A g - p • walkSum P T g) (p • walkSum P T g)
  rw [sub_add_cancel, real_scale_norm hp.le] at hy
  have ht'' := ht' g
  rw [hg, mul_one] at ht''
  have hga : ‖walkSum P A g‖ ≤ 2 * p * N := by
    linarith only [hy, he', mul_le_mul_of_nonneg_left ht'' hp.le,
      mul_le_mul_of_nonneg_left hp' hpn.le]
  have heq : walkSum P (T \ A) g = walkSum P T g - walkSum P A g := by
    unfold walkSum
    exact eq_sub_of_add_eq (sum_sdiff ha)
  rw [heq, sub_right_comm]
  exact ((norm_sub_le _ _).trans (add_le_add htg hga)).trans (le_of_eq (by ring))

set_option maxHeartbeats 600000 in
lemma frame_walk {P : ι → E →ₗ[ℝ] E} {s : Finset ι} {g : E} {p N b : ℝ}
    {n : ℕ} (hP : ∀ i ∈ s, MaskPlane (P i))
    (hn : 0 < N) (hp : 0 < p) (hp' : p ≤ 1) (hN : 5 ≤ p^3 * N)
    (h : ∀ x, frameMass P s x ≤ N * ‖x‖^2)
    (hg : ‖g‖ = 1) (he : walkSum P s g = N • g)
    (hb : 0 ≤ b) (hw : wordBound P n s g b) (hm : (n:ℝ)^2 * p ≤ 1/4) :
    3/4 ≤ (s.card : ℝ)^n * b := by
  have hpn : 1 ≤ p*N := by
    have hq := mul_le_mul_of_nonneg_right
      (show p^3 ≤ p by simpa using pow_le_pow_of_le_one hp.le hp' (show 1 ≤ 3 by decide))
      hn.le
    linarith
  have hwalk (j : ℕ) (hj : j ≤ n) :
      ∃ T ⊆ s, ∃ v : E, ‖v - g‖ ≤ (j:ℝ)^2*p ∧
        ‖walkSum P T g - N • g‖ ≤ 2*j*p*N ∧
        wordBound P (n-j) T v ((s.card : ℝ)^j * b) := by
    induction j with
    | zero => exact ⟨s, Subset.rfl, g, by simp, by simp [he], by simpa using hw⟩
    | succ j ih =>
      obtain ⟨T,hT,v,hv,ht,hb'⟩ := ih (by omega)
      have hjp : (j:ℝ)^2*p ≤ 1 := by
        apply le_trans _ (hm.trans (by norm_num))
        gcongr
        omega
      obtain ⟨A,hA,hv',ht'⟩ := frame_walk_step hP hT hn hp hp' hN h hg hjp hv ht
      refine ⟨T \ A,(sdiff_subset.trans hT),(p*N)⁻¹ • walkSum P A v,?_,?_,?_⟩
      · simpa only [Nat.cast_succ] using hv'
      · simpa only [Nat.cast_succ] using ht'
      rw [show n-j = (n-(j+1))+1 by omega] at hb'
      rw [pow_succ', mul_assoc]
      exact wordBound_move P _ hA v (by positivity) (inv_le_one_of_one_le₀ hpn)
        (by positivity) (Nat.cast_le.mpr (card_le_card (hA.trans hT))) hb'
  obtain ⟨T,_,v,hv,_,hfinal⟩ := hwalk n le_rfl
  rw [Nat.sub_self,wordBound] at hfinal
  have hdiff := norm_sub_le (v - g) v
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, hg] at hdiff
  linarith only [hdiff,hfinal,hv,hm]

set_option maxHeartbeats 600000 in
theorem disjoint_word_bound [FiniteDimensional ℝ E] (P : ι → E →ₗ[ℝ] E)
    (s : Finset ι) (hP : ∀ i ∈ s, MaskPlane (P i)) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : (s.card:ℝ)^n * b ≤ 1/2)
    (hw : ∀ x, ‖x‖ = 1 → wordBound P n s x b) (v : E) :
    (∑ i ∈ s, ‖P i v‖^2) ≤ 320 * (n:ℝ)^6 * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨g,hg,h⟩ := frame_max P s v hv
  apply (h v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_contra! hc
  let p := 1 / (4 * (n:ℝ)^2)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hN : 5 ≤ p^3 * frameMass P s g := by
    unfold p
    field_simp
    linarith
  have hm : (n:ℝ)^2 * p ≤ 1/4 := by unfold p; field_simp; norm_num
  have hj := frame_walk hP (lt_trans (by positivity) hc) hp hp' hN h hg
    (frame_eigen hP hg h) hb (hw g hg) hm
  linarith

end
end Seven
end

-- MaskHigh
section
open scoped InnerProductSpace BigOperators
namespace Seven
noncomputable section

variable {ι E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection onto at least k hits among the specified coordinates. -/
def maskHigh (P : ι → E →ₗ[ℝ] E) : List ι → ℕ → E →ₗ[ℝ] E
  | [], 0 => LinearMap.id
  | [], _+1 => 0
  | _ :: _, 0 => LinearMap.id
  | i :: l, k+1 =>
    (maskHigh P l k).comp (P i) +
      (maskHigh P l (k+1)).comp (LinearMap.id - P i)

lemma maskHigh_zero (P : ι → E →ₗ[ℝ] E) (l : List ι) :
    maskHigh P l 0 = LinearMap.id := by cases l <;> rfl

lemma maskHigh_succ (P : ι → E →ₗ[ℝ] E) (i : ι) (l : List ι) (k : ℕ) (x : E) :
    maskHigh P (i :: l) (k+1) x =
      maskHigh P l k (P i x) + maskHigh P l (k+1) (x - P i x) := rfl

lemma maskHigh_intertwine {P Q : ι → E →ₗ[ℝ] E} (T : E →ₗ[ℝ] E)
    (l : List ι) (hc : ∀ i ∈ l, ∀ x, P i (T x) = T (Q i x)) (k : ℕ) (x : E) :
    maskHigh P l k (T x) = T (maskHigh Q l k x) := by
  induction l generalizing k x with
  | nil => cases k <;> simp [maskHigh]
  | cons i l ih =>
    cases k with
    | zero => simp [maskHigh_zero]
    | succ k =>
      have h := ih (fun j hj => hc j (List.mem_cons_of_mem i hj))
      rw [maskHigh_succ, maskHigh_succ, hc i (by simp), ← map_sub, h, h, map_add]

lemma MaskPlane.orth_add {P Q : E →ₗ[ℝ] E} (hp : MaskPlane P) (hq : MaskPlane Q)
    (hpq : ∀ x, P (Q x) = 0) (hqp : ∀ x, Q (P x) = 0) : MaskPlane (P+Q) := by
  constructor
  · intro x y
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hp.symm, hq.symm]
  intro x
  simp only [LinearMap.add_apply, map_add, hp.idem, hq.idem, hpq, hqp, add_zero, zero_add]

lemma maskHigh_plane (P : ι → E →ₗ[ℝ] E) (hp : ∀ i, MaskPlane (P i))
    (hc : ∀ i j x, P i (P j x) = P j (P i x)) (l : List ι) (k : ℕ) :
    MaskPlane (maskHigh P l k) := by
  induction l generalizing k with
  | nil =>
    cases k
    · exact ⟨fun _ _ => rfl,fun _ => rfl⟩
    exact ⟨by intros; simp [maskHigh],by intros; simp [maskHigh]⟩
  | cons i l ih =>
    cases k with
    | zero => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
    | succ k =>
      have h (n : ℕ) (x : E) : maskHigh P l n (P i x) = P i (maskHigh P l n x) :=
        maskHigh_intertwine (P i) l (fun j _ => hc j i) n x
      have hh (x : E) : maskHigh P l (k+1) (x - P i x) =
          maskHigh P l (k+1) x - P i (maskHigh P l (k+1) x) := by rw [map_sub,h]
      rw [maskHigh]
      refine ((ih k).comp (hp i) (h k)).orth_add
        ((ih (k+1)).comp (hp i).compl hh) ?_ ?_
      · intro x
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
        rw [hh, map_sub, (hp i).idem, sub_self, map_zero]
      intro x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [h, (hp i).idem, sub_self, map_zero]

/-- A test may use at most one allowed label at each of a list of coordinates. -/
def probe (P : Γ → ι → E →ₗ[ℝ] E) (δ : ℝ) (D : Finset Γ) :
    List ι → E → ℝ → Prop
  | [], x, C => ‖x‖ ≤ C
  | i :: l, x, C => probe P δ D l x C ∧
      ∀ a ∈ D, probe P δ D l (P a i x) (δ*C)

namespace probe
variable {P : Γ → ι → E →ₗ[ℝ] E} {δ : ℝ} {D D' : Finset Γ} {l : List ι}
    {x y : E} {C B : ℝ}

lemma norm (h : probe P δ D l x C) : ‖x‖ ≤ C := by
  induction l with
  | nil => exact h
  | cons i l ih => rw [probe] at h; exact ih h.1

lemma mono (h : probe P δ D l x C) (hd : 0 ≤ δ) (hs : D' ⊆ D) (hb : C ≤ B) :
    probe P δ D' l x B := by
  induction l generalizing x C B with
  | nil => exact h.norm.trans hb
  | cons i l ih =>
    rw [probe] at h ⊢
    exact ⟨ih h.1 hb,fun a ha =>
      ih (h.2 a (hs ha)) (mul_le_mul_of_nonneg_left hb hd)⟩

lemma add (h : probe P δ D l x C) (g : probe P δ D l y B) :
    probe P δ D l (x+y) (C+B) := by
  induction l generalizing x y C B with
  | nil => exact (norm_add_le _ _).trans (add_le_add h.norm g.norm)
  | cons i l ih =>
    rw [probe] at h g ⊢
    refine ⟨ih h.1 g.1,fun a ha => ?_⟩
    rw [map_add,mul_add]
    exact ih (h.2 _ ha) (g.2 _ ha)

lemma sub (h : probe P δ D l x C) (g : probe P δ D l y B) :
    probe P δ D l (x-y) (C+B) := by
  induction l generalizing x y C B with
  | nil => exact (norm_sub_le _ _).trans (add_le_add h.norm g.norm)
  | cons i l ih =>
    rw [probe] at h g ⊢
    refine ⟨ih h.1 g.1,fun a ha => ?_⟩
    rw [map_sub,mul_add]
    exact ih (h.2 _ ha) (g.2 _ ha)

lemma apply_map (h : probe P δ D l x C) (T : E →ₗ[ℝ] E)
    (hc : ∀ i ∈ l, ∀ d ∈ D, ∀ v, P d i (T v) = T (P d i v))
    {r : ℝ} (hr : 0 ≤ r) (hT : ∀ v, ‖T v‖ ≤ r * ‖v‖) :
    probe P δ D l (T x) (r*C) := by
  induction l generalizing x C with
  | nil => exact (hT x).trans (mul_le_mul_of_nonneg_left h.norm hr)
  | cons i l ih =>
    rw [probe] at h ⊢
    have hi := fun j hj => hc j (List.mem_cons_of_mem i hj)
    refine ⟨ih h.1 hi, fun d hd => ?_⟩
    rw [hc i (by simp) d hd, mul_left_comm δ]
    exact ih (h.2 d hd) hi

end probe

def probeFactor (δ r : ℝ) (m k : ℕ) := (1+δ+δ/r)^m * r^k

lemma probeFactor_step {δ r : ℝ} (hr : 0 < r) (m k : ℕ) (C : ℝ) :
    probeFactor δ r m k * (δ*C) + probeFactor δ r m (k+1) * (C+δ*C) =
      probeFactor δ r (m+1) (k+1) * C := by
  unfold probeFactor
  rw [pow_succ, pow_succ]
  field_simp
  ring

variable [AddCommGroup Γ] {P : Γ → ι → E →ₗ[ℝ] E} {M : Γ → E →ₗ[ℝ] E}
    {δ r : ℝ} {D S : Finset Γ}

namespace MaskCoordinates

lemma plane_high (h : MaskCoordinates P M D δ) (l : List ι) (k : ℕ) (a : Γ) :
    MaskPlane (maskHigh (P a) l k) := by
  refine maskHigh_plane _ (h.plane a) ?_ _ _
  intro i j x
  by_cases hi : i = j
  · rw [hi]
  exact h.commute a a i j hi x

lemma probe_initial (h : MaskCoordinates P M D δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (l : List ι) {x : E} (hx : ‖x‖ ≤ 1) :
    probe P δ S l x (δ⁻¹ ^ l.length) := by
  induction l generalizing x with
  | nil => simpa [probe] using hx
  | cons i l ih =>
    rw [probe, List.length_cons, pow_succ']
    refine ⟨(ih hx).mono hd.le (by rfl) ?_,fun d _ => ?_⟩
    · exact le_mul_of_one_le_left (by positivity) (one_le_inv₀ hd |>.mpr hd')
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    exact ih (((h.plane d i).contract x).trans hx)

open scoped Classical

set_option maxHeartbeats 700000 in
lemma probe_step (h : MaskCoordinates P M D δ) (hd : 0 < δ) (hr : 0 < r)
    (hs : S ⊆ D) {a : Γ} (ha : a ∈ S)
    {l : List ι} (hl : l.Nodup) (k : ℕ) {x : E} {C : ℝ} (hx : probe P δ S l x C) :
    probe P δ (S.erase a) l (maskHigh (P a) l k x)
      (probeFactor δ r l.length k * C) := by
  induction l generalizing k x C with
  | nil =>
    have hc : 0 ≤ C := (norm_nonneg _).trans hx.norm
    cases k with
    | zero => simpa [probeFactor, probe, maskHigh] using hx.norm
    | succ k => simp [maskHigh, probe, probeFactor]; positivity
  | cons i l ih =>
    cases k with
    | zero =>
      rw [maskHigh_zero, LinearMap.id_apply]
      apply hx.mono hd.le (Finset.erase_subset _ _)
      apply le_mul_of_one_le_left ((norm_nonneg _).trans hx.norm)
      simpa [probeFactor] using one_le_pow₀ (show 1 ≤ 1+δ+δ/r from
        le_add_of_le_of_nonneg (le_add_of_nonneg_right hd.le) (by positivity)) (n := (i::l).length)
    | succ k =>
      have hi := List.nodup_cons.mp hl
      have hne (j) (hj : j ∈ l) : j ≠ i := fun he => hi.1 (he ▸ hj)
      rw [probe] at hx
      have hax := hx.2 a ha
      rw [probe, List.length_cons, maskHigh_succ]
      constructor
      · rw [← probeFactor_step hr]
        exact (ih hi.2 k hax).add (ih hi.2 (k+1) (hx.1.sub hax))
      intro d hd'
      obtain ⟨hne',hdS⟩ := Finset.mem_erase.mp hd'
      have ht := hax.apply_map ((P d i).comp (P a i)) (by
        intro j hj e _ v
        simp only [LinearMap.comp_apply, h.commute e d j i (hne j hj),
          h.commute e a j i (hne j hj)]) hd.le (h.pair d (hs hdS) a (hs ha) hne' i)
      rw [LinearMap.comp_apply, (h.plane a i).idem] at ht
      have hm (m : ℕ) (v : E) : maskHigh (P a) l m (P d i v) =
          P d i (maskHigh (P a) l m v) :=
        maskHigh_intertwine (P d i) l (fun j hj => h.commute a d j i (hne j hj)) m v
      rw [map_add, ← hm, ← hm, map_sub, mul_left_comm δ, ← probeFactor_step hr]
      exact (ih hi.2 k ht).add (ih hi.2 (k+1) ((hx.2 d hdS).sub ht))

lemma probe_word (h : MaskCoordinates P M D δ) (hd : 0 < δ) (hr : 0 < r)
    (hs : S ⊆ D) {l : List ι} (hl : l.Nodup) (k n : ℕ) {x : E} {C : ℝ}
    (hx : probe P δ S l x C) :
    wordBound (fun a => maskHigh (P a) l k) n S x
      (probeFactor δ r l.length k ^ n * C) := by
  induction n generalizing S x C with
  | zero => simpa only [wordBound, pow_zero, one_mul] using hx.norm
  | succ n ih =>
    rw [wordBound, pow_succ, mul_assoc]
    intro a ha
    exact ih ((Finset.erase_subset _ _).trans hs) (h.probe_step hd hr hs ha hl k hx)

theorem frame_high [FiniteDimensional ℝ E] (h : MaskCoordinates P M D δ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r) {l : List ι} (hl : l.Nodup)
    (k : ℕ) {n : ℕ} (hn : 0 < n)
    (hb : (D.card:ℝ)^n * (probeFactor δ r l.length k ^ n * δ⁻¹ ^ l.length) ≤ 1/2)
    (v : E) :
    ∑ a ∈ D, ‖maskHigh (P a) l k v‖^2 ≤ 320 * (n:ℝ)^6 * ‖v‖^2 := by
  refine disjoint_word_bound (fun a => maskHigh (P a) l k) D
    (fun a _ => h.plane_high l k a) hn ?_ hb ?_ v
  · unfold probeFactor
    positivity
  intro x hx
  exact h.probe_word hd hr (Finset.Subset.refl _) hl k n (h.probe_initial hd hd' l hx.le)

end MaskCoordinates

variable [FiniteDimensional ℝ E] [DecidableEq Γ] [Fintype Γ]
  {α β : Type*} [Fintype β]

omit [FiniteDimensional ℝ E] [DecidableEq Γ] [Fintype Γ] in
lemma MaskCoordinates.high_inner (h : MaskCoordinates P M D δ)
    (l : List ι) (k : ℕ) {f : E} (hf : maskHigh (P 0) l k f = f) (d : Γ) :
    ⟪f, M d f⟫_ℝ ≤ ‖maskHigh (P d) l k f‖ * ‖f‖ := by
  have hm : maskHigh (P d) l k (M d f) = M d f := by
    rw [maskHigh_intertwine (P := P d) (Q := P 0) (M d) l
      (fun i _ y => by simpa using h.shift d 0 i y), hf]
  have hsymm := (h.plane_high l k d).symm f (M d f)
  rw [hm] at hsymm
  rw [← hsymm]
  exact (real_inner_le_norm _ _).trans (by rw [h.isometry])

set_option maxHeartbeats 500000 in
theorem mask_high_tail {s : Finset α} {x : α → Γ} {m k n : ℕ}
    (h : MaskCoordinates P M D δ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r) {l : List ι} (hl : l.Nodup)
    (hn : 0 < n)
    (hb : (D.card:ℝ)^n * (probeFactor δ r l.length k ^ n * δ⁻¹ ^ l.length) ≤ 1/2)
    (hs : (maskWords s m).image (maskDiff x) ⊆ D)
    {f : E} (hf : maskHigh (P 0) l k f = f)
    (μ : β → ℝ) (hμ : ∀ j, 0 ≤ μ j) (ξ : β → AddChar Γ ℂ)
    (hc : ∀ d ∈ D, ∑ j, μ j * (ξ j d).re = ⟪f, M d f⟫_ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hM : (𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ s, χ (x i)‖ ^ (2*(2*m))) ≤ C^2)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ (2*m) * (∑ j, if τ ≤ ‖∑ i ∈ s, ξ j (x i)‖ then μ j else 0) ≤
      18 * (n:ℝ)^3 * C * ‖f‖^2 := by
  let R (d : Γ) := ‖maskHigh (P d) l k f‖
  let b := maskCount s x m
  have hsum : (∑ d ∈ D, b d ^ 2) ≤ C^2 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ D) (fun _ _ _ => sq_nonneg _))
    exact (mask_count_squares s x m).le.trans hM
  have hh : (∑ d ∈ D, b d * R d) ≤ 18 * (n:ℝ)^3 * C * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq D b R)
    apply le_trans (mul_le_mul hsum (h.frame_high hd hd' hr hl k hn hb f)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    ring_nf
    gcongr
    norm_num
  have he := mask_weight_expansion s x m μ ξ
  rw [← Finset.sum_subset (Finset.subset_univ D) (by
    intro d _ hd0
    have hz : (maskWords s m).filter (fun w => maskDiff x w = d) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
        hd0 (hs (Finset.mem_image.mpr ⟨w,Finset.mem_filter.mp hw⟩))
    rw [maskCount, hz, Finset.card_empty, Nat.cast_zero, zero_mul])] at he
  calc
    _ ≤ ∑ j, μ j * ‖∑ i ∈ s, ξ j (x i)‖ ^ (2*m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · next hj => rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hj _) (hμ j)
      · rw [mul_zero]; exact mul_nonneg (hμ j) (by positivity)
    _ ≤ ∑ d ∈ D, b d * R d * ‖f‖ := by
      rw [he]
      refine Finset.sum_le_sum fun d hdD => ?_
      rw [hc d hdD, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.high_inner l k hf d) (mask_count_nonneg _ _ _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

end
end Seven
end

-- MaskOccupancy
section
open scoped InnerProductSpace
namespace Seven
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At each step either take one of t fixed hits, or project on one coordinate. -/
def jointEnergy (P : ι → E →ₗ[ℝ] E) (s : Finset ι) (t : ℕ) : ℕ → E → ℝ
  | 0, x => ‖x‖^2
  | j+1, x => t * jointEnergy P s t j x + ∑ i ∈ s, jointEnergy P s t j (P i x)

variable {P : ι → E →ₗ[ℝ] E}

lemma joint_nonneg (P : ι → E →ₗ[ℝ] E) (s : Finset ι) (t j : ℕ) (x : E) :
    0 ≤ jointEnergy P s t j x := by
  induction j generalizing x with
  | zero => exact sq_nonneg _
  | succ j ih =>
    rw [jointEnergy]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _))
      (Finset.sum_nonneg fun _ _ => ih _)

lemma joint_empty (P : ι → E →ₗ[ℝ] E) (t j : ℕ) (x : E) :
    jointEnergy P ∅ t j x = (t:ℝ)^j * ‖x‖^2 := by
  induction j with
  | zero => simp [jointEnergy]
  | succ j ih => simp [jointEnergy, ih, pow_succ', mul_assoc]

lemma joint_zero (P : ι → E →ₗ[ℝ] E) (s : Finset ι) (t j : ℕ) :
    jointEnergy P s t j 0 = 0 := by
  induction j with
  | zero => simp [jointEnergy]
  | succ j ih => simp [jointEnergy, ih]

lemma joint_mono (P : ι → E →ₗ[ℝ] E) {s u : Finset ι} (hs : s ⊆ u)
    (t j : ℕ) (x : E) : jointEnergy P s t j x ≤ jointEnergy P u t j x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [jointEnergy, jointEnergy]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih x) (Nat.cast_nonneg _))
      ((Finset.sum_le_sum (fun _ _ => ih _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => joint_nonneg _ _ _ _ _)))

lemma MaskPlane.split_energy {T : E →ₗ[ℝ] E} (h : MaskPlane T) (x : E) :
    ‖x‖^2 = ‖T x‖^2 + ‖x - T x‖^2 := by
  rw [norm_sub_sq_real, h.energy']
  ring

lemma joint_split (hp : ∀ i, MaskPlane (P i))
    (hc : ∀ i j x, P i (P j x) = P j (P i x))
    (s : Finset ι) (i : ι) (t j : ℕ) (x : E) :
    jointEnergy P s t j x =
      jointEnergy P s t j (P i x) + jointEnergy P s t j (x - P i x) := by
  induction j generalizing x with
  | zero => exact (hp i).split_energy x
  | succ j ih =>
    simp only [jointEnergy]
    rw [ih x, mul_add, add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by rw [ih (P d x), map_sub, hc d i x]

variable [DecidableEq ι]

lemma joint_insert_hit (hc : ∀ i j x, P i (P j x) = P j (P i x))
    {s : Finset ι} {i : ι} (hi : i ∉ s) (t j : ℕ) {x : E} (hx : P i x = x) :
    jointEnergy P (insert i s) t j x = jointEnergy P s (t+1) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hh (d : ι) : P i (P d x) = P d x := by rw [hc, hx]
    simp only [jointEnergy, Finset.sum_insert hi, hx, ih hx, ih (hh _), Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_assoc]

lemma joint_insert_miss (hc : ∀ i j x, P i (P j x) = P j (P i x))
    {s : Finset ι} {i : ι} (hi : i ∉ s) (t j : ℕ) {x : E} (hx : P i x = 0) :
    jointEnergy P (insert i s) t j x = jointEnergy P s t j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hh (d : ι) : P i (P d x) = 0 := by rw [hc, hx, map_zero]
    simp only [jointEnergy, Finset.sum_insert hi, hx, joint_zero, zero_add, ih hx, ih (hh _)]

omit [DecidableEq ι] in
lemma mask_high_split (hp : ∀ i, MaskPlane (P i))
    (hc : ∀ i j x, P i (P j x) = P j (P i x))
    (i : ι) (l : List ι) (k : ℕ) (x : E) :
    ‖maskHigh P (i :: l) k x‖^2 =
    ‖maskHigh P l (k-1) (P i x)‖^2 + ‖maskHigh P l k (x - P i x)‖^2 := by
  have h (m : ℕ) (v : E) :
      maskHigh P l m (P i v) = P i (maskHigh P l m v) :=
    maskHigh_intertwine (P i) l (fun d _ => hc d i) m v
  cases k with
  | zero => simpa [maskHigh_zero] using (hp i).split_energy x
  | succ k =>
    rw [maskHigh_succ, Nat.succ_sub_one, norm_add_sq_real]
    have hz : ⟪maskHigh P l k (P i x), maskHigh P l (k+1) (x - P i x)⟫_ℝ = 0 := by
      rw [h k, (hp i).symm, ← h, map_sub (P i), (hp i).idem, sub_self,
        map_zero, inner_zero_right]
    rw [hz, mul_zero, add_zero]

omit [DecidableEq ι] in
lemma mask_high_one (hc : ∀ i j x, P i (P j x) = P j (P i x))
    (l : List ι) (x : E) : maskHigh P l 1 x = maskAny P l x := by
  induction l generalizing x with
  | nil => simp [maskHigh, maskAny, maskNo]
  | cons i l ih =>
    rw [maskHigh_succ, maskHigh_zero, ih]
    simp only [maskAny, maskNo, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, mask_no_intertwine (P := P) (Q := P) l (P i) (fun j _ => hc j i)]
    abel

set_option maxHeartbeats 500000 in
lemma joint_two (hp : ∀ i, MaskPlane (P i))
    (hc : ∀ i j x, P i (P j x) = P j (P i x))
    {l : List ι} (hl : l.Nodup) (t j a b : ℕ) (A B : ℝ)
    (h : ∀ n ≤ l.length, ((t+n : ℕ):ℝ)^j ≤ (if a ≤ n then A else 0) +
      (if b ≤ n then B else 0)) (x : E) :
    jointEnergy P l.toFinset t j x ≤
      A * ‖maskHigh P l a x‖^2 + B * ‖maskHigh P l b x‖^2 := by
  induction l generalizing a b x t with
  | nil =>
    have hs (c : ℕ) (C : ℝ) : C * ‖maskHigh P [] c x‖^2 =
        (if c ≤ 0 then C else 0) * ‖x‖^2 := by cases c <;> simp [maskHigh]
    rw [List.toFinset_nil, joint_empty, hs, hs, ← add_mul]
    simpa using mul_le_mul_of_nonneg_right (h 0 le_rfl) (sq_nonneg ‖x‖)
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa
    have hx : P i (x - P i x) = 0 := by rw [map_sub,(hp i).idem,sub_self]
    rw [List.toFinset_cons, joint_split hp hc _ i,
      joint_insert_hit hc hn t j ((hp i).idem x), joint_insert_miss hc hn t j hx,
      mask_high_split hp hc i l a, mask_high_split hp hc i l b, mul_add, mul_add, add_add_add_comm]
    refine add_le_add (ih hl' (t+1) (a-1) (b-1) ?_ _) (ih hl' t a b ?_ _)
    · intro n hlen
      simp only [show t+1+n = t+(n+1) by omega, show a-1 ≤ n ↔ a ≤ n+1 by omega,
        show b-1 ≤ n ↔ b ≤ n+1 by omega]
      exact h (n+1) (by simp [hlen])
    exact fun n hlen => h n (by simp; omega)

theorem joint_bound (hp : ∀ i, MaskPlane (P i))
    (hc : ∀ i j x, P i (P j x) = P j (P i x))
    {l : List ι} (hl : l.Nodup) (k : ℕ) {j : ℕ} (hj : 0 < j) (x : E) :
    jointEnergy P l.toFinset 0 j x ≤
      (k:ℝ)^j * ‖maskAny P l x‖^2 + (l.length:ℝ)^j * ‖maskHigh P l k x‖^2 := by
  rw [← mask_high_one hc]
  apply joint_two hp hc hl
  intro n hn
  rw [zero_add]
  by_cases he : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_pow hj.ne']
    split_ifs <;> positivity
  rw [ite_eq_left (show 1 ≤ n by omega)]
  split
  · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  · rw [add_zero]
    gcongr
    omega

end
end Seven
end

-- MaskTensor
section
open scoped InnerProductSpace ComplexConjugate
open Function
namespace Seven
noncomputable section

abbrev MaskSpace (ι β : Type*) := EuclideanSpace ℂ (ι → β)

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- Rank-one maps acting on a single particle. The amplitudes include the
square roots of the point masses. -/
def maskKernelC (i : ι) (a b : β → ℂ) : MaskSpace ι β →ₗ[ℂ] MaskSpace ι β where
  toFun f := WithLp.toLp 2 fun w => a (w i) * ∑ v, conj (b v) * f (update w i v)
  map_add' f g := by
    apply PiLp.ext
    intro w
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    apply PiLp.ext
    intro w
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def maskKernel (i : ι) (a b : β → ℂ) : MaskSpace ι β →ₗ[ℝ] MaskSpace ι β :=
  (maskKernelC i a b).restrictScalars ℝ

omit [Fintype ι] in
lemma mask_kernel_apply (i : ι) (a b : β → ℂ) (f : MaskSpace ι β) (w : ι → β) :
    maskKernel i a b f w = a (w i) * ∑ v, conj (b v) * f (update w i v) := rfl

def maskSwap (i : ι) : ((ι → β) × β) ≃ ((ι → β) × β) where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

lemma mask_kernel_adjoint (i : ι) (a b : β → ℂ) (f g : MaskSpace ι β) :
    ⟪maskKernel i a b f, g⟫_ℝ = ⟪f, maskKernel i b a g⟫_ℝ := by
  simp only [PiLp.inner_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
    RCLike.re_to_complex, ← Complex.re_sum]
  congr 1
  simp only [mask_kernel_apply,
    map_mul, map_sum, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (maskSwap i) _ _ ?_
  intro z
  simp only [maskSwap, Equiv.coe_fn_mk, update_self, update_idem, update_eq_self]
  ring

omit [Fintype ι] in
lemma mask_kernel_comp (i : ι) (a b c d : β → ℂ) (f : MaskSpace ι β) :
    maskKernel i a b (maskKernel i c d f) = (∑ v, conj (b v) * c v) • maskKernel i a d f := by
  apply PiLp.ext
  intro w
  simp only [mask_kernel_apply, PiLp.smul_apply, smul_eq_mul, update_self, update_idem]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype ι] in
lemma mask_kernel_single (i : ι) (a b c : β → ℂ) (hb : ∑ v, conj (b v) * b v = 1)
    (f : MaskSpace ι β) : maskKernel i a b (maskKernel i b c f) = maskKernel i a c f := by
  rw [mask_kernel_comp, hb, one_smul]

lemma mask_kernel_plane (i : ι) {a : β → ℂ} (ha : ∑ v, conj (a v) * a v = 1) :
    MaskPlane (maskKernel i a a) :=
  ⟨mask_kernel_adjoint i a a, mask_kernel_single i a a a ha⟩

lemma mask_kernel_pair (i : ι) {a b : β → ℂ}
    (ha : ∑ v, conj (a v) * a v = 1) (hb : ∑ v, conj (b v) * b v = 1)
    {δ : ℝ} (hab : ‖∑ v, conj (a v) * b v‖ ≤ δ) (f : MaskSpace ι β) :
    ‖maskKernel i a a (maskKernel i b b f)‖ ≤ δ * ‖f‖ := by
  have he : ‖maskKernel i a b f‖ ^ 2 = ‖maskKernel i b b f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mask_kernel_adjoint, mask_kernel_single i b a b ha,
      (mask_kernel_plane i hb).energy']
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le
  rw [mask_kernel_comp, norm_smul]
  exact mul_le_mul hab (hnorm.trans ((mask_kernel_plane i hb).contract f))
    (norm_nonneg _) ((norm_nonneg _).trans hab)

omit [Fintype ι] in
lemma mask_kernel_commute {i j : ι} (h : i ≠ j) (a b c d : β → ℂ)
    (f : MaskSpace ι β) :
    maskKernel i a b (maskKernel j c d f) = maskKernel j c d (maskKernel i a b f) := by
  apply PiLp.ext
  intro w
  simp only [mask_kernel_apply, update_of_ne h, update_of_ne h.symm, update_comm h,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end Seven
end

