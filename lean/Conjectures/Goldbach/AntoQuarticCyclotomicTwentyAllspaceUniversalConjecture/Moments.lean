import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Layers

/- Adapted from @zhengjieji, Seven, 3 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- SmallMoment
section
open scoped BigOperators
namespace Twenty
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
end Twenty
end

-- MaskMoment
section
open scoped BigOperators
namespace Twenty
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


end
end Twenty
end
