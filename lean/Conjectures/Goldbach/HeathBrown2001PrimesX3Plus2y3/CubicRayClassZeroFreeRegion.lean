import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassZeroFree
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicLandauNonvanishing
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicOddThetaContinuation

/-!
# Quantitative Zero-Free Region and Log-Derivative Bound for Ray-Class Hecke L-Functions

For any fixed modulus `M >= 1`, this module establishes:
1. The 3-4-1 trigonometric positivity inequality for `-Re(L'/L)` on `{Re(s) > 1}`.
2. The classical de la Vallee Poussin zero-free region
   `Re(s) >= 1 - c_M / log(|j| + |k| + |Im(s)| + 4)` for `rayHeckeLExt chi j k s` (`s != 1`),
   uniformly over all `chi : RayChar M` and `(j, k) : Z x Z`, combining `landau_logDeriv_disk`,
   the 3-4-1 inequality, and unconditional Case B nonvanishing at `s = 1`.
3. The quantitative logarithmic derivative bound
   `||L'/L(s)|| <= C_M * (log(|j| + |k| + |Im(s)| + 4))^2` (with principal part `1/(s-1)`
   for the trivial character) on the half-width zero-free region up to `Re(s) <= 2`.
-/

namespace HeathBrown2001

open Complex Filter Topology
open scoped Classical

noncomputable section

/-! ## Section 1: The 3-4-1 Inequality for `-Re(L'/L)` on `{Re(s) > 1}` -/

/-- Exact prime-power expansion of `-deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s` on `{Re(s) > 1}`. -/
private lemma neg_log_deriv_rayHeckeL_eq_tsum {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s =
      ∑' n : ℕ, if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar χ j k π * (n : ℂ) ^ (-s)) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)
      else 0 := by
  rw [neg_log_deriv_rayHeckeL χ j k hs]
  unfold rayPrimeDirichlet rayLogDerivDiff
  have hsum1 : Summable (fun n : ℕ => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (summable_primeIdealNormCount_log_rpow hs) fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_rayPrimeCoeff_le χ j k n)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
        (Real.rpow_nonneg hn_pos.le _)
  have hsum2 : Summable (fun n : ℕ =>
      ∑ π ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
          (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s))) := by
    have hdom : Summable (fun n : ℕ =>
        2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)))) :=
      (summable_primeIdealNormCount_log_rpow (by linarith : 1 < 2 * s.re)).mul_left 2
    refine hdom.of_norm_bounded fun n => ?_
    by_cases hn2 : 2 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hr_half : (n : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h2_le (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ π ∈ primeIdealNormFinset n,
          ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
            (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s))‖ ≤
          2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by
        intro π _
        have hz_le : ‖rayGrossenchar χ j k π * (n : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
              ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
            _ = (n : ℝ) ^ (-s.re) := one_mul _
            _ ≤ 1 / 2 := hr_half
        have hden_ge : (1 : ℝ) / 2 ≤ ‖1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (rayGrossenchar χ j k π * (n : ℂ) ^ (-s))
          rw [norm_one] at this; linarith
        have hnum_le : ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s))‖ ≤
            Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) := by
          rw [norm_mul, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          have hre2 : (-(2 * s)).re = -(2 * s.re) := by simp
          rw [hre2]
          have h1 : ‖rayGrossenchar χ j k π‖ ^ 2 ≤ 1 := by
            have := norm_rayGrossenchar_le_one χ j k π
            nlinarith [norm_nonneg (rayGrossenchar χ j k π)]
          calc ‖rayGrossenchar χ j k π‖ ^ 2 * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))
              ≤ 1 * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) := by gcongr
            _ = Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) := by ring
        rw [norm_div]
        calc ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s))‖ /
              ‖1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s)‖
            ≤ (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ = 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by ring
      calc ∑ π ∈ primeIdealNormFinset n,
            ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
              (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s))‖
          ≤ ∑ _π ∈ primeIdealNormFinset n, (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)))) :=
            Finset.sum_le_sum hle
        _ = (primeIdealNormCount n : ℝ) * (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ = 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by ring
    · have hlt : n = 0 ∨ n = 1 := by omega
      rcases hlt with rfl | rfl
      · simp [primeIdealNormFinset_zero, primeIdealNormCount_zero]
      · simp [primeIdealNormFinset_one, primeIdealNormCount_one]
  have hsum1_eq : (fun n : ℕ => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s) =
      fun n => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0; simp [rayPrimeCoeff_zero]
    · rw [div_eq_mul_inv, Complex.cpow_neg]
  have hsum2_eq : (fun n : ℕ => ∑ π ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
          ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k π))) =
      fun n => ∑ π ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
          (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s)) := by
    ext n
    by_cases hn2 : 2 ≤ n
    · refine Finset.sum_congr rfl fun π _ => ?_
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hns_ne : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn_ne h.1
      have hpow2 : (n : ℂ) ^ (-(2 * s)) = ((n : ℂ) ^ s)⁻¹ * ((n : ℂ) ^ s)⁻¹ := by
        rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hn_ne]; congr 1; ring
      rw [hpow2, Complex.cpow_neg]
      have hden_ne : (n : ℂ) ^ s - rayGrossenchar χ j k π ≠ 0 := by
        intro h0
        have heq : (n : ℂ) ^ s = rayGrossenchar χ j k π := sub_eq_zero.mp h0
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnorm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hgt1 : 1 < (n : ℝ) ^ s.re := Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by linarith)
        have hle1 : ‖rayGrossenchar χ j k π‖ ≤ 1 := norm_rayGrossenchar_le_one χ j k π
        rw [← heq, hnorm] at hle1; linarith
      have h1mz_ne : 1 - rayGrossenchar χ j k π * ((n : ℂ) ^ s)⁻¹ ≠ 0 := by
        intro h0
        apply hden_ne
        have := congrArg (· * (n : ℂ) ^ s) h0
        simp only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hns_ne, mul_one, zero_mul] at this
        exact this
      field_simp [hns_ne, hden_ne, h1mz_ne]
    · have hlt : n = 0 ∨ n = 1 := by omega
      rcases hlt with rfl | rfl <;> simp [primeIdealNormFinset_zero, primeIdealNormFinset_one]
  rw [hsum1_eq, hsum2_eq, ← hsum1.tsum_add hsum2]
  congr 1; ext n
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    unfold rayPrimeCoeff
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    set z : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-s)
    have hz_lt1 : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have h1 : (n : ℝ) ^ (-s.re) < 1 := by
        rw [Real.rpow_neg hn_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
      calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
          ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
        _ = (n : ℝ) ^ (-s.re) := one_mul _
        _ < 1 := h1
    have hgeom : ∑' m : ℕ, z ^ m = (1 - z)⁻¹ := tsum_geometric_of_norm_lt_one hz_lt1
    have h1mz : 1 - z ≠ 0 := by
      intro h0
      have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz_lt1; linarith
    have hpow2 : (n : ℂ) ^ (-(2 * s)) = ((n : ℂ) ^ (-s)) ^ 2 := by
      rw [sq, ← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
      congr 1; ring
    have hsum_m : ∑' m : ℕ, z ^ (m + 1) * (Real.log (n : ℝ) : ℂ) =
        z * (Real.log (n : ℝ) : ℂ) / (1 - z) := by
      have h1 : (fun m : ℕ => z ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) =
          fun m => (z * (Real.log (n : ℝ) : ℂ)) * z ^ m := by
        ext m; rw [pow_succ']; ring
      rw [h1, tsum_mul_left, hgeom, div_eq_mul_inv]
    rw [hsum_m, hpow2]
    dsimp only [z]
    have h1mz' : 1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s) ≠ 0 := h1mz
    field_simp [h1mz']
    ring
  · simp only [hn2, ↓reduceIte]
    have hlt : n = 0 ∨ n = 1 := by omega
    rcases hlt with rfl | rfl
    · simp [rayPrimeCoeff_zero, primeIdealNormFinset_zero]
    · simp [rayPrimeCoeff_one, primeIdealNormFinset_one]

set_option maxHeartbeats 400000 in
/-- **The 3-4-1 Trigonometric Inequality** for `-Re(L'/L)` on `{Re(s) > 1}`:
    `3(-Re L'/L(σ, χ₀, 0, 0)) + 4(-Re L'/L(σ+it, χ, j, k)) + (-Re L'/L(σ+2it, χ², 2j+sqShift χ, 2k)) >= 0`. -/
theorem three_four_one_neg_logDeriv_ge_zero {M : ℕ} (hM : 1 ≤ M)
    (χ : RayChar M) (j k : ℤ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
          rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)).re +
        4 * (-deriv (rayHeckeL χ j k) ((σ : ℂ) + (t : ℂ) * I) /
          rayHeckeL χ j k ((σ : ℂ) + (t : ℂ) * I)).re +
        (-deriv (rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k)) ((σ : ℂ) + (2 * t : ℂ) * I) /
          rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I)).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + (2 * t : ℂ) * I).re := by simp [hσ]
  rw [neg_log_deriv_rayHeckeL_eq_tsum (RayChar.trivial M) 0 0 hs0,
    neg_log_deriv_rayHeckeL_eq_tsum χ j k hs1,
    neg_log_deriv_rayHeckeL_eq_tsum χ.sq (2 * j + sqShift χ) (2 * k) hs2]
  have hsumm_any : ∀ (χ' : RayChar M) (j' k' : ℤ) (s' : ℂ), s'.re = σ →
      Summable (fun n : ℕ => if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar χ' j' k' π * (n : ℂ) ^ (-s')) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)
      else 0) := by
    intro χ' j' k' s' hs'
    have hdom : Summable (fun n : ℕ => 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ))) :=
      (summable_primeIdealNormCount_log_rpow hσ).mul_left 2
    refine hdom.of_norm_bounded fun n => ?_
    by_cases hn2 : 2 ≤ n
    · simp only [hn2, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hr_half : (n : ℝ) ^ (-σ) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ π ∈ primeIdealNormFinset n,
          ‖∑' m : ℕ, (rayGrossenchar χ' j' k' π * (n : ℂ) ^ (-s')) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)‖ ≤
          2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
        intro π _
        set z : ℂ := rayGrossenchar χ' j' k' π * (n : ℂ) ^ (-s')
        have hz_le : ‖z‖ ≤ (n : ℝ) ^ (-σ) := by
          dsimp only [z]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.neg_re, hs']
          exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (norm_rayGrossenchar_le_one χ' j' k' π)
        have hz_lt1 : ‖z‖ < 1 := by linarith
        have h1 : (fun m : ℕ => z ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) =
            fun m => (z * (Real.log (n : ℝ) : ℂ)) * z ^ m := by ext m; rw [pow_succ']; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_lt1, norm_mul, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        have hden : (1 : ℝ) / 2 ≤ ‖1 - z‖ := by
          have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
        have hinv : ‖1 - z‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc ‖z‖ * Real.log (n : ℝ) * ‖1 - z‖⁻¹
            ≤ (n : ℝ) ^ (-σ) * Real.log (n : ℝ) * 2 := by gcongr
          _ = 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by ring
      calc ∑ π ∈ primeIdealNormFinset n,
            ‖∑' m : ℕ, (rayGrossenchar χ' j' k' π * (n : ℂ) ^ (-s')) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)‖
          ≤ ∑ _π ∈ primeIdealNormFinset n, (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ))) :=
            Finset.sum_le_sum hle
        _ = 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold primeIdealNormCount; ring
    · simp only [hn2, ↓reduceIte, norm_zero]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hs0_c := hsumm_any (RayChar.trivial M) 0 0 (σ : ℂ) (by simp)
  have hs1_c := hsumm_any χ j k ((σ : ℂ) + (t : ℂ) * I) (by simp)
  have hs2_c := hsumm_any χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) (by simp)
  rw [Complex.re_tsum hs0_c, Complex.re_tsum hs1_c, Complex.re_tsum hs2_c,
    ← tsum_mul_left, ← tsum_mul_left]
  have hr0 : Summable (fun n : ℕ => 3 * (if 2 ≤ n then
      ∑ π ∈ primeIdealNormFinset n,
        ∑' m : ℕ, (rayGrossenchar (RayChar.trivial M) 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)
      else 0).re) := (Complex.reCLM.summable hs0_c).mul_left 3
  have hr1 : Summable (fun n : ℕ => 4 * (if 2 ≤ n then
      ∑ π ∈ primeIdealNormFinset n,
        ∑' m : ℕ, (rayGrossenchar χ j k π * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)
      else 0).re) := (Complex.reCLM.summable hs1_c).mul_left 4
  have hr2 : Summable (fun n : ℕ => (if 2 ≤ n then
      ∑ π ∈ primeIdealNormFinset n,
        ∑' m : ℕ, (rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π * (n : ℂ) ^ (-((σ : ℂ) + (2 * t : ℂ) * I))) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)
      else 0).re) := Complex.reCLM.summable hs2_c
  rw [← hr0.tsum_add hr1, ← (hr0.add hr1).tsum_add hr2]
  refine tsum_nonneg fun n => ?_
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun π hπ => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hπ0 : π ≠ 0 := by
      intro h0; subst h0; have := (mem_primeIdealNormFinset_iff.mp hπ).2; simp at this; omega
    have hsum_m_any : ∀ (z : ℂ), ‖z‖ < 1 → Summable (fun m : ℕ => z ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) := by
      intro z hz
      have h1 : (fun m : ℕ => z ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) =
          fun m => (z * (Real.log (n : ℝ) : ℂ)) * z ^ m := by ext m; rw [pow_succ']; ring
      rw [h1]
      exact (summable_geometric_of_norm_lt_one hz).mul_left _
    have hz_lt : ∀ (χ' : RayChar M) (j' k' : ℤ) (s' : ℂ), s'.re = σ →
        ‖rayGrossenchar χ' j' k' π * (n : ℂ) ^ (-s')‖ < 1 := by
      intro χ' j' k' s' hs'
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.neg_re, hs']
      have h1 : (n : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg hn_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by linarith))
      calc ‖rayGrossenchar χ' j' k' π‖ * (n : ℝ) ^ (-σ)
          ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ' j' k' π) (by positivity)
        _ = (n : ℝ) ^ (-σ) := one_mul _
        _ < 1 := h1
    have hm0 := hsum_m_any _ (hz_lt (RayChar.trivial M) 0 0 (σ : ℂ) (by simp))
    have hm1 := hsum_m_any _ (hz_lt χ j k ((σ : ℂ) + (t : ℂ) * I) (by simp))
    have hm2 := hsum_m_any _ (hz_lt χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) (by simp))
    rw [Complex.re_tsum hm0, Complex.re_tsum hm1, Complex.re_tsum hm2,
      ← tsum_mul_left, ← tsum_mul_left]
    have hre_summ : ∀ {f : ℕ → ℂ}, Summable f → Summable (fun m => (f m).re) :=
      fun hf => Complex.reCLM.summable hf
    have hrm0 := (hre_summ hm0).mul_left 3
    have hrm1 := (hre_summ hm1).mul_left 4
    have hrm2 := hre_summ hm2
    rw [← hrm0.tsum_add hrm1, ← (hrm0.add hrm1).tsum_add hrm2]
    refine tsum_nonneg fun m => ?_
    by_cases hcop : Nat.Coprime π.norm.natAbs M
    · have htriv_val : rayGrossenchar (RayChar.trivial M) 0 0 π = 1 := by
        have h1 : (RayChar.trivial M).val π = 1 := by unfold RayChar.trivial; simp [hcop]
        have hfu : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
          unfold RayChar.trivial; simp [CubicInt.norm_fundUnit]
        have hneg : (RayChar.trivial M).val (-1) = 1 := by
          unfold RayChar.trivial; simp [CubicInt.norm_neg, CubicInt.norm_one]
        have hth : thetaOf (RayChar.trivial M) = 0 := by
          unfold thetaOf; rw [hfu, Complex.arg_one]; simp
        have hdel : deltaOf (RayChar.trivial M) = false := by
          unfold deltaOf; simp [hneg]; norm_num
        unfold rayGrossenchar; rw [h1, one_mul, hth, hdel, Int.cast_zero, add_zero]
        unfold grossencharReal; simp [hπ0]
      set w : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-((t : ℂ) * I))
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hre0 : (-((t : ℂ) * I)).re = 0 := by simp
        rw [hre0, Real.rpow_zero, mul_one]
        exact norm_rayGrossenchar_of_coprime χ j k hπ0 hcop
      have hsq_eq : rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π * (n : ℂ) ^ (-((2 * t : ℂ) * I)) = w ^ 2 := by
        dsimp only [w]
        rw [mul_pow, ← rayGrossenchar_sq χ j k π]
        congr 1
        rw [sq, ← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
        congr 1; ring
      have hfactor : ∀ (c : ℂ) (τ : ℝ),
          c * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)) =
            (c * (n : ℂ) ^ (-((τ : ℂ) * I))) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        intro c τ
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le, Complex.ofReal_neg,
          mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
        congr 2; ring
      have hterm0 : ((rayGrossenchar (RayChar.trivial M) 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
          (Real.log (n : ℝ) : ℂ)).re = ((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ) := by
        rw [htriv_val, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hterm1 : ((rayGrossenchar χ j k π * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ (m + 1) *
          (Real.log (n : ℝ) : ℂ)).re = (w ^ (m + 1)).re * (((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ)) := by
        rw [hfactor _ t, mul_pow, ← Complex.ofReal_pow, mul_assoc, ← Complex.ofReal_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hwm : ‖w ^ (m + 1)‖ = 1 := by rw [Complex.norm_pow, hw_norm, one_pow]
      have h341_u : ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ 3 + 4 * u.re + (u ^ 2).re := by
        intro u hu
        have hnsq : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := Complex.sq_norm u; rw [hu, one_pow, Complex.normSq_apply] at this; linarith
        have hsqre : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
          rw [sq, Complex.mul_re]; ring
        rw [hsqre]
        nlinarith [sq_nonneg (1 + u.re)]
      have hpos_fac : 0 ≤ ((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ) := by positivity
      have hterm2 : ((rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π *
          (n : ℂ) ^ (-((σ : ℂ) + (2 * t : ℂ) * I))) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)).re =
          ((w ^ (m + 1)) ^ 2).re * (((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ)) := by
        have h2c : ((2 * t : ℝ) : ℂ) = (2 * t : ℂ) := by push_cast; rfl
        rw [← h2c, hfactor _ (2 * t), h2c, hsq_eq, mul_pow, ← Complex.ofReal_pow, mul_assoc,
          ← Complex.ofReal_mul, ← pow_mul, ← pow_mul, mul_comm 2 (m + 1),
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hterm0, hterm1, hterm2]
      have hcomb := mul_nonneg (h341_u (w ^ (m + 1)) hwm) hpos_fac
      linarith
    · have h0_triv : rayGrossenchar (RayChar.trivial M) 0 0 π = 0 := by
        unfold rayGrossenchar; rw [(RayChar.trivial M).eq_zero_of_not_coprime π hcop, zero_mul]
      have h0_chi : rayGrossenchar χ j k π = 0 := by
        unfold rayGrossenchar; rw [χ.eq_zero_of_not_coprime π hcop, zero_mul]
      have h0_sq : rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π = 0 := by
        unfold rayGrossenchar; rw [χ.sq.eq_zero_of_not_coprime π hcop, zero_mul]
      simp [h0_triv, h0_chi, h0_sq]
  · simp [hn2]

/-! ## Section 2: Compactness Nonvanishing Strip for Trivial and Case B Characters -/

private lemma trivial_not_isNontrivial (M : ℕ) : ¬ (RayChar.trivial M).isNontrivial := by
  rintro ⟨r, hr, hne⟩
  apply hne
  unfold RayChar.trivial
  simp [(Finset.mem_filter.mp hr).2]

/-- The finite set of Case B characters modulo `M` has a uniform zero-free box
    `{1 - δ <= Re(s) <= 2, |Im(s)| <= 1/2}` (and likewise for the trivial character). -/
private lemma uniform_compact_zero_free_box {M : ℕ} (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
      (∀ (s : ℂ), 1 - δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 / 2 → s ≠ 1 →
        rayHeckeLExt (RayChar.trivial M) 0 0 s ≠ 0) ∧
      (∀ (χ : RayChar M) (s : ℂ),
        χ.isNontrivial → ¬ χ.sq.isNontrivial → sqShift χ = 0 →
        1 - δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 / 2 →
        rayHeckeLExt χ 0 0 s ≠ 0) := by
  -- Helper: if `f` is continuous on `{3/4 <= Re(s) <= 2}` and nonzero on `{1 <= Re(s) <= 2, |Im(s)| <= 1/2}`,
  -- then there exists `δ ∈ (0, 1/16]` with `f != 0` on `{1 - δ <= Re(s) <= 2, |Im(s)| <= 1/2}`.
  have hcompact_strip : ∀ (f : ℂ → ℂ),
      ContinuousOn f {z : ℂ | (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 / 2} →
      (∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 1 / 2 → f z ≠ 0) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
        ∀ z : ℂ, 1 - δ ≤ z.re → z.re ≤ 2 → |z.im| ≤ 1 / 2 → f z ≠ 0 := by
    intro f hf_cont hf_ne
    let K : Set ℂ := {z : ℂ | (1 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 / 2}
    have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      ext z
      simp only [K, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · intro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext rfl rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨h1, h2, h3, h4⟩
    have hK_comp : IsCompact K := by
      rw [hK_eq]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    let Ubox : Set ℂ := {z : ℂ | (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 / 2}
    have hK_sub : K ⊆ Ubox := fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
    -- By continuity at each `w ∈ K`, `f != 0` on `ball w r_w ∩ Ubox`; use compactness of `K`!
    have hcover : ∀ w ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Ubox, ‖z - w‖ < r → f z ≠ 0 := by
      intro w hw
      have hfw : f w ≠ 0 := hf_ne w hw.1 hw.2.1 hw.2.2
      have hopen_ne : {z : ℂ | f z ≠ 0} ∈ 𝓝[Ubox] w := by
        have hcont_w := hf_cont w (hK_sub hw)
        exact hcont_w.eventually (isOpen_ne.mem_nhds hfw)
      rw [Metric.mem_nhdsWithin_iff] at hopen_ne
      obtain ⟨r, hr_pos, hr_sub⟩ := hopen_ne
      exact ⟨r, hr_pos, fun z hz hdist => hr_sub ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hdist, hz⟩⟩
    choose rf hrf_pos hrf_ne using hcover
    -- Open cover `{ball w (rf w / 2) | w ∈ K}` of compact `K`:
    have hfin := hK_comp.elim_finite_subcover
      (fun w : K => Metric.ball w.1 (rf w.1 w.2 / 2))
      (fun _ => Metric.isOpen_ball)
      (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (by linarith [hrf_pos w hw])⟩)
    obtain ⟨S, hS⟩ := hfin
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1mem : (1 : ℂ) ∈ K := ⟨le_rfl, by norm_num, by simp⟩
      have := hS h1mem
      simp [hempty] at this
    set δ : ℝ := min (1 / 16) (S.inf' hS_ne fun w => rf w.1 w.2 / 2)
    have hδ_pos : 0 < δ := by
      refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro w _; linarith [hrf_pos w.1 w.2]
    refine ⟨δ, hδ_pos, min_le_left _ _, fun z hz1 hz2 hzim => ?_⟩
    by_cases hz_ge1 : 1 ≤ z.re
    · exact hf_ne z hz_ge1 hz2 hzim
    · let z1 : ℂ := 1 + (z.im : ℂ) * I
      have hz1_K : z1 ∈ K := ⟨by simp [z1], by simp [z1], by simpa [z1] using hzim⟩
      have hmem_cov := hS hz1_K
      rw [Set.mem_iUnion] at hmem_cov
      obtain ⟨w, hw⟩ := hmem_cov
      rw [Set.mem_iUnion] at hw
      obtain ⟨hwS, hz1_ball⟩ := hw
      have hdz1 : ‖z1 - w.1‖ < rf w.1 w.2 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz1_ball
      have hdz_z1 : ‖z - z1‖ ≤ δ := by
        have hsub : z - z1 = ((z.re - 1 : ℝ) : ℂ) := Complex.ext (by simp [z1]) (by simp [z1])
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have hδ_le_r : δ ≤ rf w.1 w.2 / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le (fun u : K => rf u.1 u.2 / 2) hwS)
      have hdist_lt : ‖z - w.1‖ < rf w.1 w.2 := by
        calc ‖z - w.1‖ = ‖(z - z1) + (z1 - w.1)‖ := by ring_nf
          _ ≤ ‖z - z1‖ + ‖z1 - w.1‖ := norm_add_le _ _
          _ < δ + rf w.1 w.2 / 2 := add_lt_add_of_le_of_lt hdz_z1 hdz1
          _ ≤ rf w.1 w.2 / 2 + rf w.1 w.2 / 2 := by linarith
          _ = rf w.1 w.2 := by ring
      have hz_U : z ∈ Ubox := ⟨by linarith [min_le_left (1 / 16) (S.inf' hS_ne fun w => rf w.1 w.2 / 2)], hz2, hzim⟩
      exact hrf_ne w.1 w.2 z hz_U hdist_lt
  -- Part 1: Trivial character `f₀(z) = (z - 1) * rayHeckeLExt (RayChar.trivial M) 0 0 z`
  let f₀ : ℂ → ℂ := fun z =>
    if z = 1 then (rayPrincipalResidue M : ℂ) else (z - 1) * rayHeckeLExt (RayChar.trivial M) 0 0 z
  have hf0_cont : ContinuousOn f₀ {z : ℂ | (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 / 2} := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      have hlim_zeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
        riemannZeta_residue_one
      have hrem_cont : ContinuousAt (rayHeckeLRemainder (RayChar.trivial M) 0 0) 1 :=
        ((differentiableOn_rayHeckeLRemainder hM (RayChar.trivial M) 0 0).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))).continuousAt
      have hlim_rem : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder (RayChar.trivial M) 0 0 w)
          (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
        have hsub : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
        have h1 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder (RayChar.trivial M) 0 0 w)
            (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) * rayHeckeLRemainder (RayChar.trivial M) 0 0 1)) :=
          (hsub.mul hrem_cont).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1
      have hlim : Tendsto f₀ (𝓝[≠] (1 : ℂ)) (𝓝 (f₀ 1)) := by
        have heq : f₀ =ᶠ[𝓝[≠] (1 : ℂ)] fun w =>
            (rayPrincipalResidue M : ℂ) * ((w - 1) * riemannZeta w) +
              (w - 1) * rayHeckeLRemainder (RayChar.trivial M) 0 0 w := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw' : w ≠ 1 := hw
          have hnot : ¬ ((RayChar.trivial M).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
            simp [trivial_not_isNontrivial]
          simp only [f₀, hw', ↓reduceIte, rayHeckeLExt, hnot]; ring
        have ht := (hlim_zeta.const_mul (rayPrincipalResidue M : ℂ)).add hlim_rem
        rw [mul_one, add_zero] at ht
        exact ht.congr' (heq.symm) |> fun h => by simpa [f₀] using h
      exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
    · have hev : f₀ =ᶠ[𝓝 z] fun w => (w - 1) * rayHeckeLExt (RayChar.trivial M) 0 0 w := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp only [f₀, hw, ↓reduceIte]
      have hdiff : DifferentiableAt ℂ (fun w => (w - 1) * rayHeckeLExt (RayChar.trivial M) 0 0 w) z :=
        (differentiableAt_id.sub (differentiableAt_const 1)).mul
          (differentiableAt_rayHeckeLExt hM (RayChar.trivial M) 0 0 (by linarith [hz.1]) hz1)
      exact (hdiff.continuousAt.congr hev.symm).continuousWithinAt
  have hf0_ne : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 1 / 2 → f₀ z ≠ 0 := by
    intro z hz1 _ _
    by_cases h1 : z = 1
    · subst h1; simp only [f₀, ↓reduceIte]; exact_mod_cast (rayPrincipalResidue_pos hM).ne'
    · simp only [f₀, h1, ↓reduceIte]
      refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
      by_cases hgt : 1 < z.re
      · rw [rayHeckeLExt_eq_of_re_gt_one hM (RayChar.trivial M) 0 0 hgt]
        exact rayHeckeL_ne_zero_of_re_gt_one (RayChar.trivial M) 0 0 hgt
      · have hz_re : z.re = 1 := le_antisymm (not_lt.mp hgt) hz1
        have him_ne : z.im ≠ 0 := fun h0 => h1 (Complex.ext hz_re h0)
        have hzeq : z = 1 + (z.im : ℂ) * I := Complex.ext (by simp [hz_re]) (by simp)
        rw [hzeq]
        exact rayHeckeLExt_ne_zero_of_sq_nontrivial_or_t_ne_zero hM (RayChar.trivial M) 0 0 z.im
          (Or.inr (Or.inr him_ne))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀_ne⟩ := hcompact_strip f₀ hf0_cont hf0_ne
  -- Part 2: Finitely many Case B characters (parametrized by `cubicUnitResidues M → Bool`).
  let sigOf : RayChar M → (cubicUnitResidues M → Bool) := fun χ r => decide (χ.val r.1 = 1)
  have hcaseB_eq_of_sig : ∀ (χ₁ χ₂ : RayChar M),
      ¬ χ₁.sq.isNontrivial → ¬ χ₂.sq.isNontrivial → sigOf χ₁ = sigOf χ₂ →
      ∀ z : CubicInt, χ₁.val z = χ₂.val z := by
    intro χ₁ χ₂ hsq1 hsq2 hsig z
    by_cases hcop : Nat.Coprime z.norm.natAbs M
    · have hmod_mem : cubicMod M z ∈ cubicUnitResidues M :=
        Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z,
          (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp hcop⟩
      rw [χ₁.periodic _ _ (cubicCongr_cubicMod z), χ₂.periodic _ _ (cubicCongr_cubicMod z)]
      have hsq_val : ∀ (χ : RayChar M), ¬ χ.sq.isNontrivial → ∀ r ∈ cubicUnitResidues M,
          χ.val r = 1 ∨ χ.val r = -1 := by
        intro χ hsq r hr
        have h1 : χ.sq.val r = 1 := by
          by_contra hne; exact hsq ⟨r, hr, hne⟩
        rw [RayChar.sq_val] at h1
        exact sq_eq_one_iff.mp h1
      have h1 := hsq_val χ₁ hsq1 _ hmod_mem
      have h2 := hsq_val χ₂ hsq2 _ hmod_mem
      have hb : decide (χ₁.val (cubicMod M z) = 1) = decide (χ₂.val (cubicMod M z) = 1) :=
        congrFun hsig ⟨cubicMod M z, hmod_mem⟩
      rcases h1 with ha | ha <;> rcases h2 with hb' | hb'
      · rw [ha, hb']
      · simp [ha, hb'] at hb; norm_num at hb
      · simp [ha, hb'] at hb; norm_num at hb
      · rw [ha, hb']
    · rw [χ₁.eq_zero_of_not_coprime z hcop, χ₂.eq_zero_of_not_coprime z hcop]
  have hL_eq_of_val : ∀ (χ₁ χ₂ : RayChar M), (∀ z : CubicInt, χ₁.val z = χ₂.val z) →
      ∀ s : ℂ, rayHeckeLExt χ₁ 0 0 s = rayHeckeLExt χ₂ 0 0 s := by
    intro χ₁ χ₂ hval s
    have hnt_iff : χ₁.isNontrivial ↔ χ₂.isNontrivial := by
      unfold RayChar.isNontrivial; simp_rw [hval]
    have hth : thetaOf χ₁ = thetaOf χ₂ := by unfold thetaOf; rw [hval]
    have hdel : deltaOf χ₁ = deltaOf χ₂ := by unfold deltaOf; rw [hval]
    have hgr : ∀ z : CubicInt, rayGrossenchar χ₁ 0 0 z = rayGrossenchar χ₂ 0 0 z := by
      intro z; unfold rayGrossenchar; rw [hval, hth, hdel]
    unfold rayHeckeLExt rayHeckeLRemainder
    simp only [hnt_iff, hgr]
  -- For each `b : cubicUnitResidues M → Bool`, pick `δ_b ∈ (0, 1/16]` if a Case B `χ` realizes `b`.
  have hB_one : ∀ b : cubicUnitResidues M → Bool,
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
        ∀ (χ : RayChar M), χ.isNontrivial → ¬ χ.sq.isNontrivial → sqShift χ = 0 → sigOf χ = b →
        ∀ z : ℂ, 1 - δ ≤ z.re → z.re ≤ 2 → |z.im| ≤ 1 / 2 → rayHeckeLExt χ 0 0 z ≠ 0 := by
    intro b
    by_cases hex : ∃ χ : RayChar M, χ.isNontrivial ∧ ¬ χ.sq.isNontrivial ∧ sqShift χ = 0 ∧ sigOf χ = b
    · obtain ⟨χ₀, hnt0, hsq0, hsh0, hsig0⟩ := hex
      have hcont : ContinuousOn (rayHeckeLExt χ₀ 0 0) {z : ℂ | (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 / 2} :=
        fun z hz => (differentiableAt_rayHeckeLExt_nontrivial hM χ₀ 0 0 (Or.inl hnt0)
          (by linarith [hz.1])).continuousAt.continuousWithinAt
      have hne : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 1 / 2 → rayHeckeLExt χ₀ 0 0 z ≠ 0 := by
        intro z hz1 _ _
        by_cases hgt : 1 < z.re
        · rw [rayHeckeLExt_eq_of_re_gt_one hM χ₀ 0 0 hgt]
          exact rayHeckeL_ne_zero_of_re_gt_one χ₀ 0 0 hgt
        · have hz_re : z.re = 1 := le_antisymm (not_lt.mp hgt) hz1
          by_cases him : z.im = 0
          · have hz1_eq : z = 1 := Complex.ext hz_re him
            rw [hz1_eq]
            exact caseB_nonvanishing_of_odd_continuation
              (fun M' hM' χ' hfu hneg => exists_holomorphic_ext_rayHeckeL_odd hM' χ' hfu hneg)
              M hM χ₀ hnt0 hsq0 hsh0
          · have hzeq : z = 1 + (z.im : ℂ) * I := Complex.ext (by simp [hz_re]) (by simp)
            rw [hzeq]
            exact rayHeckeLExt_ne_zero_of_sq_nontrivial_or_t_ne_zero hM χ₀ 0 0 z.im
              (Or.inr (Or.inr him))
      obtain ⟨δb, hδb_pos, hδb_le, hδb_ne⟩ := hcompact_strip (rayHeckeLExt χ₀ 0 0) hcont hne
      refine ⟨δb, hδb_pos, hδb_le, fun χ _ hsq _ hsig z hz1 hz2 hzim => ?_⟩
      rw [hL_eq_of_val χ χ₀ (hcaseB_eq_of_sig χ χ₀ hsq hsq0 (hsig.trans hsig0.symm)) z]
      exact hδb_ne z hz1 hz2 hzim
    · refine ⟨1 / 16, by norm_num, le_rfl, fun χ hnt hsq hsh hsig => ?_⟩
      exfalso; exact hex ⟨χ, hnt, hsq, hsh, hsig⟩
  choose δB hδB_pos hδB_le hδB_ne using hB_one
  let Uall : Finset (cubicUnitResidues M → Bool) := Finset.univ
  have hU_ne : Uall.Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  set δ : ℝ := min δ₀ (Uall.inf' hU_ne δB)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos ((Finset.lt_inf'_iff hU_ne).mpr fun b _ => hδB_pos b)
  refine ⟨δ, hδ_pos, (min_le_left _ _).trans hδ₀_le, ?_, ?_⟩
  · intro s hs1 hs2 hsim hsne
    have h1 : f₀ s ≠ 0 := hδ₀_ne s (by linarith [min_le_left δ₀ (Uall.inf' hU_ne δB)]) hs2 hsim
    simp only [f₀, hsne, ↓reduceIte] at h1
    exact right_ne_zero_of_mul h1
  · intro χ s hnt hsq hsh hs1 hs2 hsim
    have hδ_le_b : δ ≤ δB (sigOf χ) :=
      (min_le_right _ _).trans (Finset.inf'_le δB (Finset.mem_univ (sigOf χ)))
    exact hδB_ne (sigOf χ) χ hnt hsq hsh rfl s (by linarith) hs2 hsim

/-! ## Section 3: Quantitative de la Vallee Poussin Zero-Free Region -/

/-- Holomorphic completion `(w - 1) * rayHeckeLExt χ 0 0 w` on `{Re(w) > 2/3}` for trivial `χ`. -/
private def trivProd {M : ℕ} (χ : RayChar M) (w : ℂ) : ℂ :=
  if w = 1 then (rayPrincipalResidue M : ℂ) else (w - 1) * rayHeckeLExt χ 0 0 w

private lemma rayHeckeLExt_eq_trivial_of_not_isNontrivial {M : ℕ} (hM : 1 ≤ M)
    (χ : RayChar M) (htriv : ¬ χ.isNontrivial) (s : ℂ) :
    rayHeckeLExt χ 0 0 s = rayHeckeLExt (RayChar.trivial M) 0 0 s := by
  have hval : ∀ z : CubicInt, χ.val z = (RayChar.trivial M).val z := by
    intro z
    by_cases hcop : Nat.Coprime z.norm.natAbs M
    · have hmod_mem : cubicMod M z ∈ cubicUnitResidues M :=
        Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z,
          (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp hcop⟩
      have h1 : χ.val (cubicMod M z) = 1 := by
        by_contra hne; exact htriv ⟨cubicMod M z, hmod_mem, hne⟩
      rw [χ.periodic _ _ (cubicCongr_cubicMod z), h1]
      unfold RayChar.trivial; simp [hcop]
    · rw [χ.eq_zero_of_not_coprime z hcop, (RayChar.trivial M).eq_zero_of_not_coprime z hcop]
  have hnt_iff : χ.isNontrivial ↔ (RayChar.trivial M).isNontrivial := by
    unfold RayChar.isNontrivial; simp_rw [hval]
  have hth : thetaOf χ = thetaOf (RayChar.trivial M) := by unfold thetaOf; rw [hval]
  have hdel : deltaOf χ = deltaOf (RayChar.trivial M) := by unfold deltaOf; rw [hval]
  have hgr : ∀ z : CubicInt, rayGrossenchar χ 0 0 z = rayGrossenchar (RayChar.trivial M) 0 0 z := by
    intro z; unfold rayGrossenchar; rw [hval, hth, hdel]
  unfold rayHeckeLExt rayHeckeLRemainder
  simp only [hnt_iff, hgr]

private lemma differentiableOn_trivProd {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (htriv : ¬ χ.isNontrivial) :
    DifferentiableOn ℂ (trivProd χ) {w : ℂ | (2 : ℝ) / 3 < w.re} := by
  have hg_diff_ne1 : DifferentiableOn ℂ (trivProd χ) ({w : ℂ | (2 : ℝ) / 3 < w.re} \ {1}) := by
    intro w hw
    have hw1 : w ≠ 1 := by simpa using hw.2
    have hev : trivProd χ =ᶠ[𝓝 w] fun z => (z - 1) * rayHeckeLExt χ 0 0 z := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz; simp only [trivProd, hz, ↓reduceIte]
    have hd : DifferentiableAt ℂ (fun z => (z - 1) * rayHeckeLExt χ 0 0 z) w :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_rayHeckeLExt hM χ 0 0 hw.1 hw1)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_cont1 : ContinuousAt (trivProd χ) 1 := by
    have hlim_zeta : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one
    have hrem_cont : ContinuousAt (rayHeckeLRemainder χ 0 0) 1 :=
      ((differentiableOn_rayHeckeLRemainder hM χ 0 0).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))).continuousAt
    have hlim_rem : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have hsub : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
      have h1 : Tendsto (fun w : ℂ => (w - 1) * rayHeckeLRemainder χ 0 0 w)
          (𝓝[≠] (1 : ℂ)) (𝓝 (((1 : ℂ) - 1) * rayHeckeLRemainder χ 0 0 1)) :=
        (hsub.mul hrem_cont).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    have heq : trivProd χ =ᶠ[𝓝[≠] (1 : ℂ)] fun w =>
        (rayPrincipalResidue M : ℂ) * ((w - 1) * riemannZeta w) + (w - 1) * rayHeckeLRemainder χ 0 0 w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := hw
      have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
      simp only [trivProd, hw', ↓reduceIte, rayHeckeLExt, hnot]; ring
    have ht := (hlim_zeta.const_mul (rayPrincipalResidue M : ℂ)).add hlim_rem
    rw [mul_one, add_zero] at ht
    exact continuousAt_iff_punctured_nhds.mpr (by simpa [trivProd] using ht.congr' heq.symm)
  have hopen : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hball_sub : Metric.ball (1 : ℂ) (1 / 4) ⊆ {w : ℂ | (2 : ℝ) / 3 < w.re} := by
    intro w hw
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
    have h2 : ‖w - 1‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    change (2 : ℝ) / 3 < w.re; linarith [(abs_le.mp h1).1]
  have hg_diff1 : DifferentiableAt ℂ (trivProd χ) 1 := by
    have h1 : DifferentiableOn ℂ (trivProd χ) (Metric.ball (1 : ℂ) (1 / 4) \ {1}) :=
      hg_diff_ne1.mono fun w hw => ⟨hball_sub hw.1, hw.2⟩
    have hlo : (fun w : ℂ => trivProd χ w - trivProd χ 1) =o[𝓝[≠] (1 : ℂ)] fun w => (w - 1)⁻¹ := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw hinv
        exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hw)
      · have hlim : Tendsto (fun w : ℂ => (w - 1) * (trivProd χ w - trivProd χ 1)) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
          have hsub1 : ContinuousAt (fun w : ℂ => w - 1) 1 := continuousAt_id.sub continuousAt_const
          have hsub2 : ContinuousAt (fun w : ℂ => trivProd χ w - trivProd χ 1) 1 := hg_cont1.sub continuousAt_const
          have h2 : Tendsto (fun w : ℂ => (w - 1) * (trivProd χ w - trivProd χ 1)) (𝓝[≠] (1 : ℂ))
              (𝓝 (((1 : ℂ) - 1) * (trivProd χ 1 - trivProd χ 1))) :=
            (hsub1.mul hsub2).tendsto.mono_left nhdsWithin_le_nhds
          simpa using h2
        refine hlim.congr fun w => ?_
        rw [div_inv_eq_mul, mul_comm]
    have hd := (Complex.differentiableOn_update_limUnder_of_isLittleO
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
      h1 hlo).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have heq_upd : Function.update (trivProd χ) 1 (limUnder (𝓝[≠] 1) (trivProd χ)) = trivProd χ := by
      ext w; by_cases hw : w = 1
      · subst hw; rw [Function.update_self]
        exact (hg_cont1.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
      · rw [Function.update_of_ne hw]
    rwa [heq_upd] at hd
  intro w hw
  by_cases hw1 : w = 1
  · subst hw1; exact hg_diff1.differentiableWithinAt
  · exact (hg_diff_ne1.differentiableAt ((hopen.sdiff isClosed_singleton).mem_nhds ⟨hw, hw1⟩)).differentiableWithinAt

private lemma norm_trivProd_le_poly {M : ℕ} (hM : 1 ≤ M) :
    ∃ C_M > 0, ∀ (χ : RayChar M) (s : ℂ), ¬ χ.isNontrivial →
      (3 : ℝ) / 4 ≤ s.re → s.re ≤ 2 → ‖trivProd χ s‖ ≤ C_M * (1 + ‖s‖) ^ 2 := by
  obtain ⟨C0, hC0_pos, _, hC0_triv⟩ := norm_rayHeckeLExt_poly_bound hM
  refine ⟨C0 + rayPrincipalResidue M, by linarith [rayPrincipalResidue_pos hM], fun χ s htriv hs1 hs2 => ?_⟩
  by_cases hs : s = 1
  · subst hs
    simp only [trivProd, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (rayPrincipalResidue_pos hM).le, norm_one]
    nlinarith [rayPrincipalResidue_pos hM]
  · simp only [trivProd, hs, ↓reduceIte]
    have h1 := hC0_triv χ s htriv hs1 hs2
    have hsq : (0 : ℝ) ≤ (1 + ‖s‖) ^ 2 := by positivity
    nlinarith [rayPrincipalResidue_pos hM]

private lemma trivProd_lower_bound_compact {M : ℕ} (hM : 1 ≤ M) :
    ∃ c₀ > 0, ∀ (χ : RayChar M) (s : ℂ), ¬ χ.isNontrivial →
      1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → c₀ ≤ ‖trivProd χ s‖ := by
  let K : Set ℂ := {z : ℂ | (1 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext z; simp only [K, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
    constructor
    · intro ⟨h1, h2, h3, h4⟩; exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext rfl rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_ne : K.Nonempty := ⟨1, le_rfl, by norm_num, by simp⟩
  have hcont : ContinuousOn (fun z => ‖trivProd (RayChar.trivial M) z‖) K :=
    ((differentiableOn_trivProd hM (RayChar.trivial M) (trivial_not_isNontrivial M)).mono
      (fun z hz => by change (2 : ℝ) / 3 < z.re; linarith [hz.1])).continuousOn.norm
  obtain ⟨z0, hz0_K, hz0_min⟩ := hK_comp.exists_isMinOn hK_ne hcont
  have hz0_ne : trivProd (RayChar.trivial M) z0 ≠ 0 := by
    by_cases h1 : z0 = 1
    · subst h1; simp only [trivProd, ↓reduceIte]; exact_mod_cast (rayPrincipalResidue_pos hM).ne'
    · simp only [trivProd, h1, ↓reduceIte]
      refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
      by_cases hgt : 1 < z0.re
      · rw [rayHeckeLExt_eq_of_re_gt_one hM (RayChar.trivial M) 0 0 hgt]
        exact rayHeckeL_ne_zero_of_re_gt_one (RayChar.trivial M) 0 0 hgt
      · have hz_re : z0.re = 1 := le_antisymm (not_lt.mp hgt) hz0_K.1
        have him_ne : z0.im ≠ 0 := fun h0 => h1 (Complex.ext hz_re h0)
        have hzeq : z0 = 1 + (z0.im : ℂ) * I := Complex.ext (by simp [hz_re]) (by simp)
        rw [hzeq]
        exact rayHeckeLExt_ne_zero_of_sq_nontrivial_or_t_ne_zero hM (RayChar.trivial M) 0 0 z0.im
          (Or.inr (Or.inr him_ne))
  refine ⟨‖trivProd (RayChar.trivial M) z0‖, norm_pos_iff.mpr hz0_ne, fun χ s htriv hs1 hs2 hsim => ?_⟩
  have heq : trivProd χ s = trivProd (RayChar.trivial M) s := by
    unfold trivProd; split_ifs with h1
    · rfl
    · rw [rayHeckeLExt_eq_trivial_of_not_isNontrivial hM χ htriv s]
  rw [heq]
  exact hz0_min ⟨hs1, hs2, hsim⟩

set_option maxHeartbeats 600000 in
/-- Auxiliary log-derivative bound for `rayHeckeLExt χ j k` at `s₀ = σ + iγ` (`1 < σ <= 1 + 1/32`,
    `R = 1/4`) using `landau_logDeriv_disk`. -/
private lemma landau_bound_at_s0 {M : ℕ} (hM : 1 ≤ M) :
    ∃ K_M : ℝ, 1 ≤ K_M ∧
      -- (1) Trivial character at real `σ ∈ (1, 1 + 1/32]`:
      (∀ σ : ℝ, 1 < σ → σ ≤ 1 + 1 / 32 →
        -(deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
          rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)).re ≤ 1 / (σ - 1) + K_M) ∧
      -- (2) Any nontrivial `(χ, j, k)` at `s₀ = σ + iγ` (`1 < σ <= 1 + 1/32`):
      (∀ (χ : RayChar M) (j k : ℤ) (σ γ : ℝ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) → 1 < σ → σ ≤ 1 + 1 / 32 →
        -(deriv (rayHeckeL χ j k) ((σ : ℂ) + (γ : ℂ) * I) /
          rayHeckeL χ j k ((σ : ℂ) + (γ : ℂ) * I)).re ≤
          K_M * Real.log (((|j| : ℝ) + (|k| : ℝ) + |γ| + 4) / (σ - 1)) ∧
        ∀ β : ℝ, 1 - 1 / 32 ≤ β → β ≤ 1 →
          rayHeckeLExt χ j k ((β : ℂ) + (γ : ℂ) * I) = 0 →
          -(deriv (rayHeckeL χ j k) ((σ : ℂ) + (γ : ℂ) * I) /
            rayHeckeL χ j k ((σ : ℂ) + (γ : ℂ) * I)).re ≤
            K_M * Real.log (((|j| : ℝ) + (|k| : ℝ) + |γ| + 4) / (σ - 1)) -
              (15 : ℝ) / 16 / (σ - β)) ∧
      -- (3) Trivial character at `s₀ = σ + iγ` with `|γ| >= 1/2`:
      (∀ (χ : RayChar M) (σ γ : ℝ),
        ¬ χ.isNontrivial → 1 < σ → σ ≤ 1 + 1 / 32 → 1 / 2 ≤ |γ| →
        -(deriv (rayHeckeL χ 0 0) ((σ : ℂ) + (γ : ℂ) * I) /
          rayHeckeL χ 0 0 ((σ : ℂ) + (γ : ℂ) * I)).re ≤
          K_M * Real.log ((|γ| + 4) / (σ - 1)) ∧
        ∀ β : ℝ, 1 - 1 / 32 ≤ β → β ≤ 1 →
          rayHeckeLExt χ 0 0 ((β : ℂ) + (γ : ℂ) * I) = 0 →
          -(deriv (rayHeckeL χ 0 0) ((σ : ℂ) + (γ : ℂ) * I) /
            rayHeckeL χ 0 0 ((σ : ℂ) + (γ : ℂ) * I)).re ≤
            K_M * Real.log ((|γ| + 4) / (σ - 1)) - (15 : ℝ) / 16 / (σ - β)) := by
  obtain ⟨C_M, hCM_pos, hCM_nt, hCM_triv⟩ := norm_rayHeckeLExt_poly_bound hM
  obtain ⟨C_tp, hCtp_pos, hCtp⟩ := norm_trivProd_le_poly hM
  obtain ⟨c0, hc0_pos, hc0⟩ := trivProd_lower_bound_compact hM
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := norm_inv_rayHeckeL_le
  set B1 : ℝ := max 2 (16 * C_tp / c0 + 1)
  have hB1_gt1 : 1 < B1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set A_nt : ℝ := max 2 (C_M * C_inv + 1)
  have hAnt_gt1 : 1 < A_nt := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set A_tr : ℝ := max 2 (4 * C_M * C_inv + 1)
  have hAtr_gt1 : 1 < A_tr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K_M : ℝ := max 1 (16 * Real.log B1 + 16 * Real.log A_nt + 16 * Real.log A_tr + 64)
  have hKM_ge1 : 1 ≤ K_M := le_max_left _ _
  have hderiv_eq_ext : ∀ (χ : RayChar M) (j k : ℤ) (s₀ : ℂ), 1 < s₀.re →
      deriv (rayHeckeL χ j k) s₀ / rayHeckeL χ j k s₀ =
        deriv (rayHeckeLExt χ j k) s₀ / rayHeckeLExt χ j k s₀ := by
    intro χ j k s₀ hs0
    have hev : rayHeckeL χ j k =ᶠ[𝓝 s₀] rayHeckeLExt χ j k := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simpa using hs0 : s₀ ∈ {w : ℂ | (1 : ℝ) < w.re})] with w hw
      exact (rayHeckeLExt_eq_of_re_gt_one hM χ j k hw).symm
    rw [hev.deriv_eq, hev.self_of_nhds]
  refine ⟨K_M, hKM_ge1, ?_, ?_, ?_⟩
  · -- Part (1): Trivial character at real `σ ∈ (1, 1 + 1/32]`
    intro σ hσ1 hσ2
    let f : ℂ → ℂ := trivProd (RayChar.trivial M)
    have hf_diff : DifferentiableOn ℂ f (Metric.closedBall (σ : ℂ) (1 / 4)) := by
      refine (differentiableOn_trivProd hM (RayChar.trivial M) (trivial_not_isNontrivial M)).mono
        fun z hz => ?_
      have h1 : |z.re - σ| ≤ ‖z - (σ : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (σ : ℂ))
      have h2 : ‖z - (σ : ℂ)‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      change (2 : ℝ) / 3 < z.re; linarith [(abs_le.mp h1).1]
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hf_s0_ge : c0 ≤ ‖f (σ : ℂ)‖ := hc0 (RayChar.trivial M) (σ : ℂ)
      (trivial_not_isNontrivial M) (by simpa using hσ1.le) (by simp; linarith) (by simp)
    have hf0_ne : f (σ : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc0_pos hf_s0_ge)
    have hbound : ∀ z ∈ Metric.closedBall (σ : ℂ) (1 / 4), ‖f z / f (σ : ℂ)‖ ≤ B1 := by
      intro z hz
      have hdz : ‖z - (σ : ℂ)‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := (by simpa using Complex.abs_re_le_norm (z - (σ : ℂ)) : |z.re - σ| ≤ ‖z - (σ : ℂ)‖).trans hdz
      have hz_re1 : (3 : ℝ) / 4 ≤ z.re := by linarith [(abs_le.mp hre).1]
      have hz_re2 : z.re ≤ 2 := by linarith [(abs_le.mp hre).2]
      have hnorm_z : 1 + ‖z‖ ≤ 4 := by
        have htri : ‖z‖ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := by
          calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
            _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
        linarith
      have hfz : ‖f z‖ ≤ 16 * C_tp := by
        calc ‖f z‖ ≤ C_tp * (1 + ‖z‖) ^ 2 := hCtp (RayChar.trivial M) z (trivial_not_isNontrivial M) hz_re1 hz_re2
          _ ≤ C_tp * 4 ^ 2 := by gcongr
          _ = 16 * C_tp := by ring
      rw [norm_div]
      calc ‖f z‖ / ‖f (σ : ℂ)‖ ≤ (16 * C_tp) / c0 := div_le_div₀ (by positivity) hfz hc0_pos hf_s0_ge
        _ ≤ B1 := le_trans (by linarith) (le_max_right _ _)
    have hright : ∀ z ∈ Metric.closedBall (σ : ℂ) ((1 / 4) / 2), ((σ : ℂ)).re ≤ z.re → f z ≠ 0 := by
      intro z _ hzre
      have hz_gt1 : 1 < z.re := by simp at hzre; linarith
      have hz_ne1 : z ≠ 1 := by intro h; subst h; simp at hz_gt1
      simp only [f, trivProd, hz_ne1, ↓reduceIte, rayHeckeLExt_eq_of_re_gt_one hM (RayChar.trivial M) 0 0 hz_gt1]
      exact mul_ne_zero (sub_ne_zero.mpr hz_ne1) (rayHeckeL_ne_zero_of_re_gt_one (RayChar.trivial M) 0 0 hz_gt1)
    have hlandau := (landau_logDeriv_disk (by norm_num : (0 : ℝ) < 1 / 4) hB1_gt1 hf_diff hf0_ne hbound hright).1
    -- Relate `deriv f σ / f σ` to `1 / (σ - 1) + deriv L σ / L σ`:
    have hev_f : f =ᶠ[𝓝 (σ : ℂ)] fun w => (w - 1) * rayHeckeL (RayChar.trivial M) 0 0 w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ1)] with w hw
      have hw1 : w ≠ 1 := by intro h; subst h; simp at hw
      simp only [f, trivProd, hw1, ↓reduceIte, rayHeckeLExt_eq_of_re_gt_one hM (RayChar.trivial M) 0 0 hw]
    have hL_diff : DifferentiableAt ℂ (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) := by
      have hev : rayHeckeL (RayChar.trivial M) 0 0 =ᶠ[𝓝 (σ : ℂ)] rayHeckeLExt (RayChar.trivial M) 0 0 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ1)] with w hw
        exact (rayHeckeLExt_eq_of_re_gt_one hM (RayChar.trivial M) 0 0 hw).symm
      exact (differentiableAt_rayHeckeLExt hM (RayChar.trivial M) 0 0 (by simp; linarith) hσ_ne1).congr_of_eventuallyEq hev
    have hL_ne : rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ) ≠ 0 :=
      rayHeckeL_ne_zero_of_re_gt_one (RayChar.trivial M) 0 0 (by simpa using hσ1)
    have hlogderiv_eq : deriv f (σ : ℂ) / f (σ : ℂ) =
        ((σ : ℂ) - 1)⁻¹ + deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
          rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ) := by
      rw [hev_f.deriv_eq, hev_f.self_of_nhds]
      have hd_prod : deriv (fun w => (w - 1) * rayHeckeL (RayChar.trivial M) 0 0 w) (σ : ℂ) =
          1 * rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ) +
            ((σ : ℂ) - 1) * deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 (σ : ℂ) := (hasDerivAt_id (σ : ℂ)).sub_const 1
        exact (h1.mul hL_diff.hasDerivAt).deriv
      rw [hd_prod]
      have hsub_ne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hσ_ne1
      field_simp [hsub_ne, hL_ne]
    have hre_inv : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hlogderiv_eq, Complex.add_re, hre_inv] at hlandau
    have hlogB1 : 4 * Real.log B1 / (1 / 4) = 16 * Real.log B1 := by ring
    rw [hlogB1] at hlandau
    have hKM_ge : 16 * Real.log B1 ≤ K_M := by
      have h1 : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
      have h2 : 0 ≤ Real.log A_tr := (Real.log_pos hAtr_gt1).le
      exact le_trans (by linarith) (le_max_right _ _)
    linarith
  · -- Part (2): Nontrivial `(χ, j, k)` at `s₀ = σ + iγ` (`1 < σ <= 1 + 1/32`)
    intro χ j k σ γ hnt hσ1 hσ2
    set s₀ : ℂ := (σ : ℂ) + (γ : ℂ) * I
    set H : ℝ := (|j| : ℝ) + (|k| : ℝ) + |γ| + 4
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      linarith [abs_nonneg γ]
    have hs0_re : s₀.re = σ := by simp [s₀]
    have hrat_ge : 128 ≤ H / (σ - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hlog_ge1 : 1 ≤ Real.log (H / (σ - 1)) := by
      have hexp : Real.exp 1 ≤ H / (σ - 1) := (Real.exp_one_lt_d9.le).trans (by linarith)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (H / (σ - 1)) := Real.log_le_log (Real.exp_pos 1) hexp
    have hf_diff : DifferentiableOn ℂ (rayHeckeLExt χ j k) (Metric.closedBall s₀ (1 / 4)) := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₀); simp [s₀] at this; linarith
      exact (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt (by linarith [(abs_le.mp hre).1])).differentiableWithinAt
    have hf0_ne : rayHeckeLExt χ j k s₀ ≠ 0 := by
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k (by rw [hs0_re]; exact hσ1)]
      exact rayHeckeL_ne_zero_of_re_gt_one χ j k (by rw [hs0_re]; exact hσ1)
    set M_bnd : ℝ := A_nt * (H / (σ - 1)) ^ 2
    have hMbnd_gt1 : 1 < M_bnd := by
      have hsq : (1 : ℝ) ≤ (H / (σ - 1)) ^ 2 := by nlinarith
      nlinarith
    have hbound : ∀ z ∈ Metric.closedBall s₀ (1 / 4), ‖rayHeckeLExt χ j k z / rayHeckeLExt χ j k s₀‖ ≤ M_bnd := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₀); simp [s₀] at this; linarith
      have hz_re1 : (3 : ℝ) / 4 ≤ z.re := by linarith [(abs_le.mp hre).1]
      have hz_re2 : z.re ≤ 2 := by linarith [(abs_le.mp hre).2]
      have hnorm_s0 : ‖s₀‖ ≤ σ + |γ| := by
        calc ‖s₀‖ = ‖(σ : ℂ) + (γ : ℂ) * I‖ := rfl
          _ ≤ ‖(σ : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_add_le _ _
          _ = σ + |γ| := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1z_le : 1 + ‖z‖ ≤ H := by
        have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        dsimp only [H]; linarith
      have h1jk_le : 1 + (|j| : ℝ) + (|k| : ℝ) ≤ H := by dsimp only [H]; linarith [abs_nonneg γ]
      have hnum : ‖rayHeckeLExt χ j k z‖ ≤ C_M * H ^ 2 := by
        calc ‖rayHeckeLExt χ j k z‖ ≤ C_M * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖z‖) :=
              hCM_nt χ j k z hnt hz_re1 hz_re2
          _ ≤ C_M * H * H := by gcongr
          _ = C_M * H ^ 2 := by ring
      have hinv : ‖(rayHeckeLExt χ j k s₀)⁻¹‖ ≤ C_inv / (σ - 1) := by
        rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k (by rw [hs0_re]; exact hσ1)]
        exact hCinv M χ j k σ γ hσ1 (by linarith)
      rw [div_eq_mul_inv, norm_mul]
      have hCM_le : C_M * C_inv ≤ A_nt := le_trans (by linarith) (le_max_right _ _)
      have hsig_le1 : σ - 1 ≤ 1 := by linarith
      have hH2_le : H ^ 2 / (σ - 1) ≤ (H / (σ - 1)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
        have : (σ - 1) ^ 2 ≤ σ - 1 := by nlinarith
        nlinarith [sq_nonneg H]
      calc ‖rayHeckeLExt χ j k z‖ * ‖(rayHeckeLExt χ j k s₀)⁻¹‖
          ≤ (C_M * H ^ 2) * (C_inv / (σ - 1)) := by gcongr
        _ = (C_M * C_inv) * (H ^ 2 / (σ - 1)) := by ring
        _ ≤ A_nt * (H / (σ - 1)) ^ 2 := by gcongr
    have hright : ∀ z ∈ Metric.closedBall s₀ ((1 / 4) / 2), s₀.re ≤ z.re → rayHeckeLExt χ j k z ≠ 0 := by
      intro z _ hzre
      have hz_gt1 : 1 < z.re := by linarith
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hz_gt1]
      exact rayHeckeL_ne_zero_of_re_gt_one χ j k hz_gt1
    have hlandau := landau_logDeriv_disk (by norm_num : (0 : ℝ) < 1 / 4) hMbnd_gt1 hf_diff hf0_ne hbound hright
    have h4log_le : 4 * Real.log M_bnd / (1 / 4) ≤ K_M * Real.log (H / (σ - 1)) := by
      have hlogM : Real.log M_bnd = Real.log A_nt + 2 * Real.log (H / (σ - 1)) := by
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        ring
      have hKM_ge : 16 * Real.log A_nt + 32 ≤ K_M := by
        have h1 : 0 ≤ Real.log B1 := (Real.log_pos hB1_gt1).le
        have h2 : 0 ≤ Real.log A_tr := (Real.log_pos hAtr_gt1).le
        exact le_trans (by linarith) (le_max_right _ _)
      have hlogAnt_nn : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
      calc 4 * Real.log M_bnd / (1 / 4)
          = 16 * Real.log A_nt + 32 * Real.log (H / (σ - 1)) := by rw [hlogM]; ring
        _ ≤ (16 * Real.log A_nt) * Real.log (H / (σ - 1)) + 32 * Real.log (H / (σ - 1)) := by nlinarith
        _ = (16 * Real.log A_nt + 32) * Real.log (H / (σ - 1)) := by ring
        _ ≤ K_M * Real.log (H / (σ - 1)) := by gcongr
    rw [hderiv_eq_ext χ j k s₀ (by rw [hs0_re]; exact hσ1)]
    refine ⟨hlandau.1.trans h4log_le, fun β hβ1 hβ2 hzero => ?_⟩
    set ρ : ℂ := (β : ℂ) + (γ : ℂ) * I
    have hρ_mem : ρ ∈ Metric.closedBall s₀ ((1 / 4) / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : ρ - s₀ = ((β - σ : ℝ) : ℂ) := Complex.ext (by simp [ρ, s₀]) (by simp [ρ, s₀])
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have h2 := hlandau.2 ρ hρ_mem hzero
    have hre_inv : ((s₀ - ρ)⁻¹).re = 1 / (σ - β) := by
      have hsub : s₀ - ρ = ((σ - β : ℝ) : ℂ) := Complex.ext (by simp [ρ, s₀]) (by simp [ρ, s₀])
      rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hre_inv] at h2
    linarith [show (15 : ℝ) / 16 * (1 / (σ - β)) = (15 : ℝ) / 16 / (σ - β) by ring]
  · -- Part (3): Trivial `χ` at `s₀ = σ + iγ` with `1/2 <= |γ|`
    intro χ σ γ htriv hσ1 hσ2 hγ
    set s₀ : ℂ := (σ : ℂ) + (γ : ℂ) * I
    set H : ℝ := |γ| + 4
    have hH_ge4 : 4 ≤ H := by dsimp only [H]; linarith [abs_nonneg γ]
    have hs0_re : s₀.re = σ := by simp [s₀]
    have hrat_ge : 128 ≤ H / (σ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hlog_ge1 : 1 ≤ Real.log (H / (σ - 1)) := by
      have hexp : Real.exp 1 ≤ H / (σ - 1) := (Real.exp_one_lt_d9.le).trans (by linarith)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (H / (σ - 1)) := Real.log_le_log (Real.exp_pos 1) hexp
    have hball_ne1 : ∀ z ∈ Metric.closedBall s₀ (1 / 4), (1 : ℝ) / 4 ≤ ‖z - 1‖ := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have him : |z.im - γ| ≤ 1 / 4 := by
        have := Complex.abs_im_le_norm (z - s₀); simp [s₀] at this; linarith
      have hzim : 1 / 4 ≤ |z.im| := by
        have := abs_sub_abs_le_abs_sub γ z.im
        rw [abs_sub_comm] at this; linarith
      have h1 : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
      linarith
    have hf_diff : DifferentiableOn ℂ (rayHeckeLExt χ 0 0) (Metric.closedBall s₀ (1 / 4)) := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₀); simp [s₀] at this; linarith
      have hne1 : z ≠ 1 := by
        intro h; subst h; have := hball_ne1 1 hz; simp at this; linarith
      exact (differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith [(abs_le.mp hre).1]) hne1).differentiableWithinAt
    have hf0_ne : rayHeckeLExt χ 0 0 s₀ ≠ 0 := by
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 (by rw [hs0_re]; exact hσ1)]
      exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 (by rw [hs0_re]; exact hσ1)
    set M_bnd : ℝ := A_tr * (H / (σ - 1)) ^ 2
    have hMbnd_gt1 : 1 < M_bnd := by
      have hsq : (1 : ℝ) ≤ (H / (σ - 1)) ^ 2 := by nlinarith
      nlinarith
    have hbound : ∀ z ∈ Metric.closedBall s₀ (1 / 4), ‖rayHeckeLExt χ 0 0 z / rayHeckeLExt χ 0 0 s₀‖ ≤ M_bnd := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₀); simp [s₀] at this; linarith
      have hz_re1 : (3 : ℝ) / 4 ≤ z.re := by linarith [(abs_le.mp hre).1]
      have hz_re2 : z.re ≤ 2 := by linarith [(abs_le.mp hre).2]
      have hnorm_s0 : ‖s₀‖ ≤ σ + |γ| := by
        calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_add_le _ _
          _ = σ + |γ| := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1z_le : 1 + ‖z‖ ≤ H := by
        have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        dsimp only [H]; linarith
      have hzm1_ge : (1 : ℝ) / 4 ≤ ‖z - 1‖ := hball_ne1 z hz
      have hnum : ‖rayHeckeLExt χ 0 0 z‖ ≤ 4 * C_M * H ^ 2 := by
        have hprod := hCM_triv χ z htriv hz_re1 hz_re2
        rw [norm_mul] at hprod
        have hdiv : ‖rayHeckeLExt χ 0 0 z‖ ≤ (C_M * (1 + ‖z‖) ^ 2) / ‖z - 1‖ := by
          rw [le_div_iff₀ (by linarith)]; linarith
        calc ‖rayHeckeLExt χ 0 0 z‖ ≤ (C_M * (1 + ‖z‖) ^ 2) / ‖z - 1‖ := hdiv
          _ ≤ (C_M * H ^ 2) / (1 / 4) := div_le_div₀ (by positivity) (by gcongr) (by norm_num) hzm1_ge
          _ = 4 * C_M * H ^ 2 := by ring
      have hinv : ‖(rayHeckeLExt χ 0 0 s₀)⁻¹‖ ≤ C_inv / (σ - 1) := by
        rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 (by rw [hs0_re]; exact hσ1)]
        exact hCinv M χ 0 0 σ γ hσ1 (by linarith)
      rw [div_eq_mul_inv, norm_mul]
      have h4CM_le : 4 * C_M * C_inv ≤ A_tr := le_trans (by linarith) (le_max_right _ _)
      have hH2_le : H ^ 2 / (σ - 1) ≤ (H / (σ - 1)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
        have : (σ - 1) ^ 2 ≤ σ - 1 := by nlinarith
        nlinarith [sq_nonneg H]
      calc ‖rayHeckeLExt χ 0 0 z‖ * ‖(rayHeckeLExt χ 0 0 s₀)⁻¹‖
          ≤ (4 * C_M * H ^ 2) * (C_inv / (σ - 1)) := by gcongr
        _ = (4 * C_M * C_inv) * (H ^ 2 / (σ - 1)) := by ring
        _ ≤ A_tr * (H / (σ - 1)) ^ 2 := by gcongr
    have hright : ∀ z ∈ Metric.closedBall s₀ ((1 / 4) / 2), s₀.re ≤ z.re → rayHeckeLExt χ 0 0 z ≠ 0 := by
      intro z _ hzre
      have hz_gt1 : 1 < z.re := by linarith
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hz_gt1]
      exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hz_gt1
    have hlandau := landau_logDeriv_disk (by norm_num : (0 : ℝ) < 1 / 4) hMbnd_gt1 hf_diff hf0_ne hbound hright
    have h4log_le : 4 * Real.log M_bnd / (1 / 4) ≤ K_M * Real.log (H / (σ - 1)) := by
      have hlogM : Real.log M_bnd = Real.log A_tr + 2 * Real.log (H / (σ - 1)) := by
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; ring
      have hKM_ge : 16 * Real.log A_tr + 32 ≤ K_M := by
        have h1 : 0 ≤ Real.log B1 := (Real.log_pos hB1_gt1).le
        have h2 : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
        exact le_trans (by linarith) (le_max_right _ _)
      have hlogAtr_nn : 0 ≤ Real.log A_tr := (Real.log_pos hAtr_gt1).le
      calc 4 * Real.log M_bnd / (1 / 4)
          = 16 * Real.log A_tr + 32 * Real.log (H / (σ - 1)) := by rw [hlogM]; ring
        _ ≤ (16 * Real.log A_tr) * Real.log (H / (σ - 1)) + 32 * Real.log (H / (σ - 1)) := by nlinarith
        _ = (16 * Real.log A_tr + 32) * Real.log (H / (σ - 1)) := by ring
        _ ≤ K_M * Real.log (H / (σ - 1)) := by gcongr
    rw [hderiv_eq_ext χ 0 0 s₀ (by rw [hs0_re]; exact hσ1)]
    refine ⟨hlandau.1.trans h4log_le, fun β hβ1 hβ2 hzero => ?_⟩
    set ρ : ℂ := (β : ℂ) + (γ : ℂ) * I
    have hρ_mem : ρ ∈ Metric.closedBall s₀ ((1 / 4) / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : ρ - s₀ = ((β - σ : ℝ) : ℂ) := Complex.ext (by simp [ρ, s₀]) (by simp [ρ, s₀])
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have h2 := hlandau.2 ρ hρ_mem hzero
    have hre_inv : ((s₀ - ρ)⁻¹).re = 1 / (σ - β) := by
      have hsub : s₀ - ρ = ((σ - β : ℝ) : ℂ) := Complex.ext (by simp [ρ, s₀]) (by simp [ρ, s₀])
      rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hre_inv] at h2
    linarith [show (15 : ℝ) / 16 * (1 / (σ - β)) = (15 : ℝ) / 16 / (σ - β) by ring]

set_option maxHeartbeats 600000 in
/-- **Quantitative de la Vallee Poussin Zero-Free Region** for all ray-class Hecke L-functions
    at fixed modulus `M >= 1`, uniform over all `χ : RayChar M` and `(j, k) : Z x Z`. -/
theorem rayHeckeLExt_zero_free_region {M : ℕ} (hM : 1 ≤ M) :
    ∃ c_M : ℝ, 0 < c_M ∧ c_M ≤ 1 / 32 ∧
      ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ s ≠ 1) →
        1 - c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ s.re →
        s.re ≤ 2 →
        rayHeckeLExt χ j k s ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ_le, hbox_triv, hbox_B⟩ := uniform_compact_zero_free_box hM
  obtain ⟨K_M, hKM_ge1, hL_triv_real, hL_nt, hL_triv_hi⟩ := landau_bound_at_s0 hM
  -- Choose `K3 = (100 * K_M + 100)^2` so `3 * K_M + 5 * K_M * (log 60 + log K3 + 2) <= K3`.
  set K3 : ℝ := (100 * K_M + 100) ^ 2
  have hK3_ge : 80 ≤ K3 := by dsimp only [K3]; nlinarith
  -- Choose `c_M = min (δ * Real.log 4) (1 / (200 * K3))`:
  set c_M : ℝ := min (min (1 / 32) (δ * Real.log 4)) (1 / (200 * K3))
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcM_pos : 0 < c_M := lt_min (lt_min (by norm_num) (mul_pos hδ_pos hlog4_pos)) (by positivity)
  have hcM_le32 : c_M ≤ 1 / 32 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨c_M, hcM_pos, hcM_le32, fun χ j k s hs_ne1 hs_lo hs_hi => ?_⟩
  by_cases hs_gt1 : 1 < s.re
  · rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hs_gt1]
    exact rayHeckeL_ne_zero_of_re_gt_one χ j k hs_gt1
  · have hs_le1 : s.re ≤ 1 := not_lt.mp hs_gt1
    set β : ℝ := s.re
    set γ : ℝ := s.im
    have hs_eq : s = (β : ℂ) + (γ : ℂ) * I := Complex.ext (by simp [β]) (by simp [γ])
    set H : ℝ := (|j| : ℝ) + (|k| : ℝ) + |γ| + 4
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      linarith [abs_nonneg γ]
    have hlogH_ge : Real.log 4 ≤ Real.log H := Real.log_le_log (by norm_num) hH_ge4
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp : Real.exp 1 ≤ H := (Real.exp_one_lt_d9.le).trans (by linarith)
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
    have hcM_div_le_δ : c_M / Real.log H ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      calc c_M ≤ δ * Real.log 4 := (min_le_left _ _).trans (min_le_right _ _)
        _ ≤ δ * Real.log H := mul_le_mul_of_nonneg_left hlogH_ge hδ_pos.le
    -- Case 1: Trivial character with `(j, k) = (0, 0)` and `|γ| <= 1/2`
    by_cases hcase1 : ¬ χ.isNontrivial ∧ (j, k) = (0, 0) ∧ |γ| ≤ 1 / 2
    · obtain ⟨htriv, hjk, hγ⟩ := hcase1
      have hs_ne1_c : s ≠ 1 := by
        rcases hs_ne1 with h | h | h
        · exact absurd h htriv
        · exact absurd hjk h
        · exact h
      have hj0 : j = 0 := (Prod.mk.inj hjk).1
      have hk0 : k = 0 := (Prod.mk.inj hjk).2
      subst hj0; subst hk0
      rw [rayHeckeLExt_eq_trivial_of_not_isNontrivial hM χ htriv s]
      exact hbox_triv s (by linarith) hs_hi hγ hs_ne1_c
    -- Case 2: Case B character with `(j, k) = (0, 0)` and `|γ| <= 1/2`
    by_cases hcase2 : χ.isNontrivial ∧ ¬ χ.sq.isNontrivial ∧ sqShift χ = 0 ∧ (j, k) = (0, 0) ∧ |γ| ≤ 1 / 2
    · obtain ⟨hnt, hsq, hsh, hjk, hγ⟩ := hcase2
      have hj0 : j = 0 := (Prod.mk.inj hjk).1
      have hk0 : k = 0 := (Prod.mk.inj hjk).2
      subst hj0; subst hk0
      exact hbox_B χ s hnt hsq hsh (by linarith) hs_hi hγ
    -- Case 3: de la Vallee Poussin 3-4-1 contradiction!
    intro hzero
    -- Choose `η = 1 / (20 * K3 * Real.log H)` and `σ = 1 + η`:
    set η : ℝ := 1 / (20 * K3 * Real.log H)
    have hη_pos : 0 < η := by positivity
    have hη_le32 : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    set σ : ℝ := 1 + η
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 1 + 1 / 32 := by linarith
    have hβ_ge32 : 1 - 1 / 32 ≤ β := by
      have : c_M / Real.log H ≤ 1 / 32 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have h1mβ_le : 1 - β ≤ η / 10 := by
      have hcM_le : c_M ≤ 1 / (200 * K3) := min_le_right _ _
      calc 1 - β ≤ c_M / Real.log H := by linarith
        _ ≤ (1 / (200 * K3)) / Real.log H := div_le_div_of_nonneg_right hcM_le (by linarith)
        _ = η / 10 := by dsimp only [η]; ring
    -- Apply 3-4-1 inequality at `(σ, γ)`:
    have h341 := three_four_one_neg_logDeriv_ge_zero hM χ j k hσ1 γ
    -- Note `-deriv f / f = -(deriv f / f)` and `(-z).re = -z.re`:
    have hneg_re : ∀ z : ℂ, (-z).re = -z.re := fun z => Complex.neg_re z
    have hdiv_neg : ∀ a b : ℂ, (-a / b).re = -(a / b).re := fun a b => by rw [neg_div, Complex.neg_re]
    rw [hdiv_neg, hdiv_neg, hdiv_neg] at h341
    -- Term 0: trivial character at real `σ`
    have hT0 : -(deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
        rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)).re ≤ 1 / η + K_M := by
      have h := hL_triv_real σ hσ1 hσ2
      simpa [σ] using h
    -- Bound `Real.log (H / η)` and `Real.log ((3 * H) / η)` by `3 * Real.log (20 * K3) * Real.log H`?
    -- Wait: `1 / η = 20 * K3 * Real.log H`, so `H / η = 20 * K3 * H * Real.log H`.
    -- Using `Real.log x <= x` for `x > 0`, `Real.log (20 * K3 * Real.log H) <= Real.log (20 * K3) + Real.log H`!
    -- Even better: `Real.log (20 * K3) <= 20 * K3`? Wait: `K3` depends on `K_M`, so `K3` appears inside `log(20 * K3)`!
    -- CHECK THIS! If `η = 1 / (20 * K3 * log H)`, then `log(1/η) = log(20 * K3) + log(log H)`!
    -- And `K_M * log(20 * K3)` is a CONSTANT (independent of `H`), which is `<= K_M * log(20 * K3) * log H`!
    -- Choose `K3 := (100 * K_M + 100)^2` so `5 * K_M * (log(20 * K3) + 4) <= K3`.
    -- Term 1: `(χ, j, k)` at `σ + iγ` with zero at `β + iγ`:
    have hT1 : -(deriv (rayHeckeL χ j k) ((σ : ℂ) + (γ : ℂ) * I) /
        rayHeckeL χ j k ((σ : ℂ) + (γ : ℂ) * I)).re ≤
        K_M * Real.log (H / η) - (15 : ℝ) / 16 / (σ - β) := by
      by_cases hnt1 : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
      · have h := (hL_nt χ j k σ γ hnt1 hσ1 hσ2).2 β hβ_ge32 hs_le1 (by rwa [← hs_eq])
        simpa [σ, H] using h
      · push_neg at hnt1
        have hj0 : j = 0 := (Prod.mk.inj hnt1.2).1
        have hk0 : k = 0 := (Prod.mk.inj hnt1.2).2
        have hγ_hi : 1 / 2 ≤ |γ| := by
          by_contra hlt; push_neg at hlt
          exact hcase1 ⟨hnt1.1, hnt1.2, hlt.le⟩
        subst hj0; subst hk0
        have h := (hL_triv_hi χ σ γ hnt1.1 hσ1 hσ2 hγ_hi).2 β hβ_ge32 hs_le1 (by rwa [← hs_eq])
        simpa [σ, H] using h
    -- Term 2: `(χ.sq, 2*j + sqShift χ, 2*k)` at `σ + 2iγ`:
    have hT2 : -(deriv (rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k)) ((σ : ℂ) + (2 * γ : ℂ) * I) /
        rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * γ : ℂ) * I)).re ≤
        K_M * Real.log (3 * H / η) := by
      have hsh_bnd : |(sqShift χ : ℝ)| ≤ 1 := by
        unfold sqShift; split_ifs <;> norm_num
      have hH2_le : ((|(2 * j + sqShift χ : ℤ)| : ℝ) + (|(2 * k : ℤ)| : ℝ) + |2 * γ| + 4) ≤ 3 * H := by
        have h1 : (|(2 * j + sqShift χ : ℤ)| : ℝ) ≤ 2 * (|j| : ℝ) + 1 := by
          rw [← Int.cast_abs]; push_cast
          have htri := abs_add_le (2 * (j : ℝ)) (sqShift χ : ℝ)
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
          linarith
        have h2 : (|(2 * k : ℤ)| : ℝ) = 2 * (|k| : ℝ) := by
          rw [← Int.cast_abs]; push_cast; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h3 : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        dsimp only [H]; linarith
      have h2γ_eq : ((2 * γ : ℝ) : ℂ) = (2 * γ : ℂ) := by push_cast; rfl
      by_cases hnt2 : χ.sq.isNontrivial ∨ (2 * j + sqShift χ, 2 * k) ≠ (0, 0)
      · have h := (hL_nt χ.sq (2 * j + sqShift χ) (2 * k) σ (2 * γ) hnt2 hσ1 hσ2).1
        rw [h2γ_eq] at h
        refine h.trans ?_
        have hσm1 : σ - 1 = η := by dsimp only [σ]; ring
        rw [hσm1]
        have hpos_arg : 0 < ((|(2 * j + sqShift χ : ℤ)| : ℝ) + (|(2 * k : ℤ)| : ℝ) + |2 * γ| + 4) / η := by
          have h1 : (0 : ℝ) ≤ (|(2 * j + sqShift χ : ℤ)| : ℝ) := by exact_mod_cast abs_nonneg _
          have h2 : (0 : ℝ) ≤ (|(2 * k : ℤ)| : ℝ) := by exact_mod_cast abs_nonneg _
          exact div_pos (by linarith [abs_nonneg (2 * γ)]) hη_pos
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_arg (div_le_div_of_nonneg_right hH2_le hη_pos.le)) (by linarith)
      · push_neg at hnt2
        have h2j : 2 * j + sqShift χ = 0 := (Prod.mk.inj hnt2.2).1
        have h2k : 2 * k = 0 := (Prod.mk.inj hnt2.2).2
        have hk0 : k = 0 := by omega
        have hsh0 : sqShift χ = 0 := by
          unfold sqShift at h2j ⊢; split_ifs at h2j ⊢ <;> omega
        have hj0 : j = 0 := by omega
        have hγ_hi : 1 / 2 ≤ |γ| := by
          by_contra hlt; push_neg at hlt
          by_cases hnt_χ : χ.isNontrivial
          · exact hcase2 ⟨hnt_χ, hnt2.1, hsh0, Prod.ext hj0 hk0, hlt.le⟩
          · exact hcase1 ⟨hnt_χ, Prod.ext hj0 hk0, hlt.le⟩
        have h2γ_hi : 1 / 2 ≤ |2 * γ| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        have h := (hL_triv_hi χ.sq σ (2 * γ) hnt2.1 hσ1 hσ2 h2γ_hi).1
        rw [h2γ_eq] at h
        rw [h2j, h2k]
        refine h.trans ?_
        have hσm1 : σ - 1 = η := by dsimp only [σ]; ring
        rw [hσm1]
        have harg_le : (|2 * γ| + 4) / η ≤ 3 * H / η := by
          refine div_le_div_of_nonneg_right ?_ hη_pos.le
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          dsimp only [H]
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          linarith
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le) (by linarith)
    -- Combine 3-4-1 bounds to derive contradiction:
    have hlog_3H_eta : Real.log (3 * H / η) ≤ (Real.log 60 + Real.log K3 + 2) * Real.log H := by
      have heq : 3 * H / η = (60 * K3) * (H * Real.log H) := by dsimp only [η]; field_simp; ring
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by linarith)]
      have hloglog : Real.log (Real.log H) ≤ Real.log H := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log H); linarith
      have hlog60_nn : 0 ≤ Real.log 60 := Real.log_nonneg (by norm_num)
      have hlogK3_nn : 0 ≤ Real.log K3 := Real.log_nonneg (by linarith)
      nlinarith
    have hlog_H_eta : Real.log (H / η) ≤ Real.log (3 * H / η) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη_pos.le)
    have hcoeff_le_K3 : 3 * K_M + 5 * K_M * (Real.log 60 + Real.log K3 + 2) ≤ K3 := by
      have hlog60 : Real.log 60 ≤ 60 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 60); linarith
      have hlogK3 : Real.log K3 ≤ 2 * (100 * K_M + 100) := by
        dsimp only [K3]
        rw [Real.log_pow]
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 100 * K_M + 100)
        push_cast; linarith
      dsimp only [K3]
      nlinarith
    have hsum_upper : 3 * (1 / η + K_M) + 4 * (K_M * Real.log (H / η) - (15 : ℝ) / 16 / (σ - β)) +
        K_M * Real.log (3 * H / η) ≤ 3 / η + K3 * Real.log H - (15 : ℝ) / 4 / (σ - β) := by
      have h1 : 3 * K_M + 4 * (K_M * Real.log (H / η)) + K_M * Real.log (3 * H / η) ≤ K3 * Real.log H := by
        calc 3 * K_M + 4 * (K_M * Real.log (H / η)) + K_M * Real.log (3 * H / η)
            ≤ 3 * K_M * Real.log H + 5 * K_M * Real.log (3 * H / η) := by nlinarith
          _ ≤ 3 * K_M * Real.log H + 5 * K_M * ((Real.log 60 + Real.log K3 + 2) * Real.log H) := by gcongr
          _ = (3 * K_M + 5 * K_M * (Real.log 60 + Real.log K3 + 2)) * Real.log H := by ring
          _ ≤ K3 * Real.log H := by gcongr
      have h15 : 4 * ((15 : ℝ) / 16 / (σ - β)) = 15 / 4 / (σ - β) := by ring
      have h3e : 3 * (1 / η) = 3 / η := by ring
      linarith
    have hmain : (15 : ℝ) / 4 / (σ - β) ≤ 3 / η + K3 * Real.log H := by
      have hcomb : 0 ≤ 3 * (1 / η + K_M) + 4 * (K_M * Real.log (H / η) - (15 : ℝ) / 16 / (σ - β)) +
          K_M * Real.log (3 * H / η) := by
        linarith [h341, hT0, hT1, hT2]
      linarith [hcomb, hsum_upper]
    have hK3_eq : K3 * Real.log H = 1 / (20 * η) := by dsimp only [η]; field_simp
    have hσmβ_pos : 0 < σ - β := by linarith
    have hσmβ_le : σ - β ≤ 11 / 10 * η := by linarith
    have hLHS_ge : (75 : ℝ) / (22 * η) ≤ (15 : ℝ) / 4 / (σ - β) := by
      rw [div_le_div_iff₀ (by positivity) hσmβ_pos]
      nlinarith
    rw [hK3_eq] at hmain
    have hcontra : (75 : ℝ) / (22 * η) ≤ 3 / η + 1 / (20 * η) := hLHS_ge.trans hmain
    have hmul := mul_le_mul_of_nonneg_right hcontra hη_pos.le
    have h1 : (75 : ℝ) / (22 * η) * η = 75 / 22 := by field_simp
    have h2 : (3 / η + 1 / (20 * η)) * η = 61 / 20 := by field_simp; ring
    rw [h1, h2] at hmul
    norm_num at hmul

/-! ## Section 4: Quantitative Logarithmic Derivative Bound on the Zero-Free Region -/

private lemma norm_rayHeckeL_le_of_re_ge_two :
    ∃ C2 > 0, ∀ (M : ℕ) (χ : RayChar M) (j k : ℤ) (s : ℂ),
      2 ≤ s.re → ‖rayHeckeL χ j k s‖ ≤ C2 := by
  have hsum : Summable (fun n : ℕ => (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) :=
    summable_idealNormCount_rpow (by norm_num : (1 : ℝ) < 2)
  refine ⟨(∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) + 1, by
    have hnn : 0 ≤ ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) :=
      tsum_nonneg fun n => by positivity
    linarith, fun M χ j k s hs => ?_⟩
  unfold rayHeckeL
  have hdom : ∀ n : ℕ, ‖rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖ ≤
      (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [rayIdealCoeff_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hrp : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
      exact mul_le_mul (norm_rayIdealCoeff_le χ j k n) hrp (by positivity) (Nat.cast_nonneg _)
  have hnorm_sum : Summable (fun n : ℕ => ‖rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum
  have hle := norm_tsum_le_tsum_norm hnorm_sum
  calc ‖∑' n : ℕ, rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖
      ≤ ∑' n : ℕ, ‖rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)‖ := hle
    _ ≤ ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) :=
        hnorm_sum.tsum_le_tsum hdom hsum
    _ ≤ (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) + 1 := by linarith

set_option maxHeartbeats 800000 in
/-- **Quantitative Logarithmic Derivative Bound** for all ray-class Hecke L-functions on
    the half-width zero-free region `{1 - c_M / log H <= Re(s) <= 2}` at fixed modulus `M >= 1`. -/
theorem norm_logDeriv_rayHeckeLExt_le {M : ℕ} (hM : 1 ≤ M) :
    ∃ (c_M C_M : ℝ), 0 < c_M ∧ c_M ≤ 1 / 64 ∧ 0 < C_M ∧
      (∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
        1 - c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ s.re →
        s.re ≤ 2 →
        ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖ ≤
          C_M * (Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) ^ 2) ∧
      (∀ (χ : RayChar M) (s : ℂ),
        ¬ χ.isNontrivial → s ≠ 1 →
        1 - c_M / Real.log (|s.im| + 4) ≤ s.re →
        s.re ≤ 2 →
        ‖deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1)‖ ≤
          C_M * (Real.log (|s.im| + 4)) ^ 2) := by
  obtain ⟨c_zf, hczf_pos, hczf_le32, hzf⟩ := rayHeckeLExt_zero_free_region hM
  obtain ⟨C_poly, hCpoly_pos, hpoly_nt, _⟩ := norm_rayHeckeLExt_poly_bound hM
  obtain ⟨C_tp, hCtp_pos, hCtp⟩ := norm_trivProd_le_poly hM
  obtain ⟨c0, hc0_pos, hc0⟩ := trivProd_lower_bound_compact hM
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := norm_inv_rayHeckeL_le
  obtain ⟨C2, hC2_pos, hC2⟩ := norm_rayHeckeL_le_of_re_ge_two
  set c_M : ℝ := c_zf / 16
  have hcM_pos : 0 < c_M := by positivity
  have hcM_le64 : c_M ≤ 1 / 64 := by dsimp only [c_M]; linarith
  set C_nt : ℝ := max C_poly C2
  have hCnt_pos : 0 < C_nt := lt_of_lt_of_le hCpoly_pos (le_max_left _ _)
  set C_tr : ℝ := max C_tp C2
  have hCtr_pos : 0 < C_tr := lt_of_lt_of_le hCtp_pos (le_max_left _ _)
  set A_nt : ℝ := max 2 (C_nt * C_inv / c_M + 1)
  have hAnt_gt1 : 1 < A_nt := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set B_inv : ℝ := max (c0⁻¹) C_inv
  have hBinv_pos : 0 < B_inv := lt_of_lt_of_le (inv_pos.mpr hc0_pos) (le_max_left _ _)
  set A_tr : ℝ := max 2 (C_tr * B_inv / c_M + 1)
  have hAtr_gt1 : 1 < A_tr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set C_M : ℝ := 128 / c_M * (Real.log A_nt + Real.log A_tr + 4)
  have hCM_pos : 0 < C_M := by
    have h1 : 0 < Real.log A_nt := Real.log_pos hAnt_gt1
    have h2 : 0 < Real.log A_tr := Real.log_pos hAtr_gt1
    positivity
  -- Useful log inequality: for `H >= 4`, `Real.log (H + 1) <= 2 * Real.log H`.
  have hlog_add1 : ∀ H : ℝ, 4 ≤ H → Real.log (H + 1) ≤ 2 * Real.log H := by
    intro H hH
    have h1 : H + 1 ≤ H ^ 2 := by nlinarith
    calc Real.log (H + 1) ≤ Real.log (H ^ 2) := Real.log_le_log (by linarith) h1
      _ = 2 * Real.log H := by rw [Real.log_pow]; ring
  refine ⟨c_M, C_M, hcM_pos, hcM_le64, hCM_pos, ?_, ?_⟩
  · -- Part 1: Nontrivial `(χ, j, k)`
    intro χ j k s hnt hs_lo hs_hi
    set H : ℝ := (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      linarith [abs_nonneg s.im]
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp : Real.exp 1 ≤ H := (Real.exp_one_lt_d9.le).trans (by linarith)
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
    set r : ℝ := c_M / Real.log H
    have hr_pos : 0 < r := by positivity
    have hr_le64 : r ≤ 1 / 64 := by dsimp only [r]; rw [div_le_iff₀ (by linarith)]; linarith
    have hdisk : ∀ (s₀ : ℂ) (R : ℝ), r / 2 ≤ R → R ≤ 4 * r →
        1 + r ≤ s₀.re → s₀.re ≤ 2 → s₀.im = s.im →
        s ∈ Metric.closedBall s₀ (R / 2) →
        (∀ z ∈ Metric.closedBall s₀ R, 1 - c_zf / Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) ≤ z.re) →
        ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖ ≤ C_M * (Real.log H) ^ 2 := by
      intro s₀ R hR_lo hR_hi hs0_lo hs0_hi hs0_im hs_mem hball_zfr
      have hR_pos : 0 < R := by linarith
      have hball_re : ∀ z ∈ Metric.closedBall s₀ R, (3 : ℝ) / 4 ≤ z.re := by
        intro z hz
        have hdz : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hre : |z.re - s₀.re| ≤ R := (by simpa using Complex.abs_re_le_norm (z - s₀) : |z.re - s₀.re| ≤ ‖z - s₀‖).trans hdz
        linarith [(abs_le.mp hre).1]
      have hdiff : DifferentiableOn ℂ (rayHeckeLExt χ j k) (Metric.closedBall s₀ R) :=
        fun z hz => (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt (by linarith [hball_re z hz])).differentiableWithinAt
      have hne : ∀ z ∈ Metric.closedBall s₀ R, rayHeckeLExt χ j k z ≠ 0 := by
        intro z hz
        by_cases hgt : 1 < z.re
        · rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hgt]
          exact rayHeckeL_ne_zero_of_re_gt_one χ j k hgt
        · exact hzf χ j k z (by rcases hnt with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
            (hball_zfr z hz) (by linarith [not_lt.mp hgt])
      set M_bnd : ℝ := A_nt * (H ^ 2 * Real.log H)
      have hMbnd_gt1 : 1 < M_bnd := by
        have h1 : (1 : ℝ) ≤ H ^ 2 * Real.log H := by nlinarith
        nlinarith
      have hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖rayHeckeLExt χ j k z / rayHeckeLExt χ j k s₀‖ ≤ M_bnd := by
        intro z hz
        have hdz : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hnum : ‖rayHeckeLExt χ j k z‖ ≤ C_nt * H ^ 2 := by
          by_cases hz2 : z.re ≤ 2
          · have hnorm_s0 : ‖s₀‖ ≤ 2 + |s.im| := by
              calc ‖s₀‖ = ‖(s₀.re : ℂ) + (s₀.im : ℂ) * I‖ := by rw [Complex.re_add_im]
                _ ≤ ‖(s₀.re : ℂ)‖ + ‖(s₀.im : ℂ) * I‖ := norm_add_le _ _
                _ = |s₀.re| + |s₀.im| := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
                _ ≤ 2 + |s.im| := by rw [abs_of_nonneg (by linarith), hs0_im]; linarith
            have h1z_le : 1 + ‖z‖ ≤ H := by
              have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
                calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
                  _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
              have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
              have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
              dsimp only [H]; linarith
            have h1jk_le : 1 + (|j| : ℝ) + (|k| : ℝ) ≤ H := by dsimp only [H]; linarith [abs_nonneg s.im]
            calc ‖rayHeckeLExt χ j k z‖ ≤ C_poly * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖z‖) :=
                  hpoly_nt χ j k z hnt (hball_re z hz) hz2
              _ ≤ C_nt * H * H := by gcongr; exact le_max_left _ _
              _ = C_nt * H ^ 2 := by ring
          · have hz_gt2 : 2 < z.re := not_le.mp hz2
            rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k (by linarith)]
            calc ‖rayHeckeL χ j k z‖ ≤ C2 := hC2 M χ j k z hz_gt2.le
              _ ≤ C_nt * 1 := by rw [mul_one]; exact le_max_right _ _
              _ ≤ C_nt * H ^ 2 := by gcongr; nlinarith
        have hinv : ‖(rayHeckeLExt χ j k s₀)⁻¹‖ ≤ C_inv / r := by
          have hs0_gt1 : 1 < s₀.re := by linarith
          rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hs0_gt1]
          have hs0_eq : s₀ = (s₀.re : ℂ) + (s₀.im : ℂ) * I := (Complex.re_add_im s₀).symm
          rw [hs0_eq]
          refine (hCinv M χ j k s₀.re s₀.im hs0_gt1 hs0_hi).trans ?_
          exact div_le_div_of_nonneg_left hCinv_pos.le hr_pos (by linarith)
        rw [div_eq_mul_inv, norm_mul]
        have hA_ge : C_nt * C_inv / c_M ≤ A_nt := le_trans (by linarith) (le_max_right _ _)
        calc ‖rayHeckeLExt χ j k z‖ * ‖(rayHeckeLExt χ j k s₀)⁻¹‖
            ≤ (C_nt * H ^ 2) * (C_inv / r) := by gcongr
          _ = (C_nt * C_inv / c_M) * (H ^ 2 * Real.log H) := by dsimp only [r]; field_simp
          _ ≤ A_nt * (H ^ 2 * Real.log H) := by gcongr
      have hld := (norm_logDeriv_le_of_zero_free hR_pos hMbnd_gt1 hdiff hne hbound).2 s hs_mem
      have hlogM : Real.log M_bnd ≤ (Real.log A_nt + 3) * Real.log H := by
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_mul (by positivity) (by linarith), Real.log_pow]
        have hll : Real.log (Real.log H) ≤ Real.log H := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log H); linarith
        have hlogAnt_nn : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
        push_cast; nlinarith
      have hlogAnt_nn : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
      have hlogAtr_nn : 0 ≤ Real.log A_tr := (Real.log_pos hAtr_gt1).le
      calc ‖deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s‖
          ≤ 32 * Real.log M_bnd / R := hld
        _ ≤ 32 * ((Real.log A_nt + 3) * Real.log H) / (r / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hR_lo
        _ = (64 / c_M * (Real.log A_nt + 3)) * (Real.log H) ^ 2 := by dsimp only [r]; field_simp; ring
        _ ≤ C_M * (Real.log H) ^ 2 := by
            dsimp only [C_M]
            exact mul_le_mul_of_nonneg_right (by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              nlinarith [inv_pos.mpr hcM_pos]) (sq_nonneg _)
    by_cases hle : s.re ≤ 1 + r
    · set s₀ : ℂ := ((1 + r : ℝ) : ℂ) + (s.im : ℂ) * I
      have hs0_re : s₀.re = 1 + r := by simp [s₀]
      have hs0_im : s₀.im = s.im := by simp [s₀]
      refine hdisk s₀ (4 * r) (by linarith) le_rfl (by rw [hs0_re]) (by rw [hs0_re]; linarith) hs0_im ?_ ?_
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : s - s₀ = ((s.re - (1 + r) : ℝ) : ℂ) := Complex.ext (by simp [s₀]) (by simp [s₀])
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      · intro z hz
        have hdz : ‖z - s₀‖ ≤ 4 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hre : |z.re - (1 + r)| ≤ 4 * r := by
          have := Complex.abs_re_le_norm (z - s₀); rw [Complex.sub_re, hs0_re] at this; linarith
        have him : |z.im - s.im| ≤ 4 * r := by
          have := Complex.abs_im_le_norm (z - s₀); rw [Complex.sub_im, hs0_im] at this; linarith
        have hzim_le : |z.im| ≤ |s.im| + 4 * r := by
          have := abs_sub_abs_le_abs_sub z.im s.im; linarith
        have hHz_le : (|j| : ℝ) + (|k| : ℝ) + |z.im| + 4 ≤ H + 1 := by dsimp only [H]; linarith
        have hlogHz_le : Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) ≤ 2 * Real.log H :=
          (Real.log_le_log (by
            have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
            have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
            linarith [abs_nonneg z.im]) hHz_le).trans (hlog_add1 H hH_ge4)
        have hlogHz_pos : 0 < Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) := by
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          exact Real.log_pos (by linarith [abs_nonneg z.im])
        have h3r_le : 3 * r ≤ c_zf / Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) := by
          have hcoef : (3 : ℝ) / 16 ≤ 1 / 2 := by norm_num
          calc 3 * r = (3 / 16) * c_zf / Real.log H := by dsimp only [r, c_M]; ring
            _ ≤ (1 / 2) * c_zf / Real.log H := by gcongr
            _ = c_zf / (2 * Real.log H) := by ring
            _ ≤ c_zf / Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) :=
                div_le_div_of_nonneg_left hczf_pos.le hlogHz_pos hlogHz_le
        linarith [(abs_le.mp hre).1]
    · push_neg at hle
      refine hdisk s (r / 2) le_rfl (by linarith) hle.le hs_hi rfl (Metric.mem_closedBall_self (by linarith)) ?_
      intro z hz
      have hdz : ‖z - s‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - s.re| ≤ r / 2 := (by simpa using Complex.abs_re_le_norm (z - s) : |z.re - s.re| ≤ ‖z - s‖).trans hdz
      have hlogHz_pos : 0 < Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) := by
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        exact Real.log_pos (by linarith [abs_nonneg z.im])
      have hczf_nn : 0 ≤ c_zf / Real.log ((|j| : ℝ) + (|k| : ℝ) + |z.im| + 4) := div_nonneg hczf_pos.le hlogHz_pos.le
      linarith [(abs_le.mp hre).1]
  · -- Part 2: Trivial character `χ` at `s ≠ 1` via `f = trivProd χ`
    intro χ s htriv hs_ne1 hs_lo hs_hi
    set H : ℝ := |s.im| + 4
    have hH_ge4 : 4 ≤ H := by dsimp only [H]; linarith [abs_nonneg s.im]
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp : Real.exp 1 ≤ H := (Real.exp_one_lt_d9.le).trans (by linarith)
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
    set r : ℝ := c_M / Real.log H
    have hr_pos : 0 < r := by positivity
    have hr_le64 : r ≤ 1 / 64 := by dsimp only [r]; rw [div_le_iff₀ (by linarith)]; linarith
    -- Relate `deriv (trivProd χ) s / trivProd χ s` to `deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1)`:
    have hlogderiv_tp : deriv (trivProd χ) s / trivProd χ s =
        deriv (rayHeckeLExt χ 0 0) s / rayHeckeLExt χ 0 0 s + 1 / (s - 1) := by
      have hev : trivProd χ =ᶠ[𝓝 s] fun w => (w - 1) * rayHeckeLExt χ 0 0 w := by
        filter_upwards [isOpen_ne.mem_nhds hs_ne1] with w hw; simp only [trivProd, hw, ↓reduceIte]
      have hL_diff : DifferentiableAt ℂ (rayHeckeLExt χ 0 0) s :=
        differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hs_ne1
      have hL_ne : rayHeckeLExt χ 0 0 s ≠ 0 := by
        have hlog_eq : Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) = Real.log H := by
          simp [H]
        have hlo_zf : 1 - c_zf / Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) ≤ s.re := by
          rw [hlog_eq]
          have : c_M / Real.log H ≤ c_zf / Real.log H := div_le_div_of_nonneg_right (by dsimp only [c_M]; linarith) (by linarith)
          linarith
        exact hzf χ 0 0 s (Or.inr (Or.inr hs_ne1)) hlo_zf hs_hi
      rw [hev.deriv_eq, hev.self_of_nhds]
      have hd_prod : deriv (fun w => (w - 1) * rayHeckeLExt χ 0 0 w) s =
          1 * rayHeckeLExt χ 0 0 s + (s - 1) * deriv (rayHeckeLExt χ 0 0) s :=
        (((hasDerivAt_id s).sub_const 1).mul hL_diff.hasDerivAt).deriv
      rw [hd_prod]
      have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hsub_ne, hL_ne]
      ring
    rw [← hlogderiv_tp]
    have hdisk : ∀ (s₀ : ℂ) (R : ℝ), r / 2 ≤ R → R ≤ 4 * r →
        1 + r ≤ s₀.re → s₀.re ≤ 2 → s₀.im = s.im →
        s ∈ Metric.closedBall s₀ (R / 2) →
        (∀ z ∈ Metric.closedBall s₀ R, 1 - c_zf / Real.log (|z.im| + 4) ≤ z.re) →
        ‖deriv (trivProd χ) s / trivProd χ s‖ ≤ C_M * (Real.log H) ^ 2 := by
      intro s₀ R hR_lo hR_hi hs0_lo hs0_hi hs0_im hs_mem hball_zfr
      have hR_pos : 0 < R := by linarith
      have hball_re : ∀ z ∈ Metric.closedBall s₀ R, (3 : ℝ) / 4 ≤ z.re := by
        intro z hz
        have hdz : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hre : |z.re - s₀.re| ≤ R := (by simpa using Complex.abs_re_le_norm (z - s₀) : |z.re - s₀.re| ≤ ‖z - s₀‖).trans hdz
        linarith [(abs_le.mp hre).1]
      have hdiff : DifferentiableOn ℂ (trivProd χ) (Metric.closedBall s₀ R) :=
        (differentiableOn_trivProd hM χ htriv).mono fun z hz => by
          change (2 : ℝ) / 3 < z.re; linarith [hball_re z hz]
      have hne : ∀ z ∈ Metric.closedBall s₀ R, trivProd χ z ≠ 0 := by
        intro z hz
        by_cases hz1 : z = 1
        · subst hz1; simp only [trivProd, ↓reduceIte]; exact_mod_cast (rayPrincipalResidue_pos hM).ne'
        · simp only [trivProd, hz1, ↓reduceIte]
          refine mul_ne_zero (sub_ne_zero.mpr hz1) ?_
          by_cases hgt : 1 < z.re
          · rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hgt]
            exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hgt
          · have hlo_z := hball_zfr z hz
            have hlog_eq : Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |z.im| + 4) = Real.log (|z.im| + 4) := by simp
            exact hzf χ 0 0 z (Or.inr (Or.inr hz1)) (by rwa [hlog_eq]) (by linarith [not_lt.mp hgt])
      set M_bnd : ℝ := A_tr * (H ^ 2 * Real.log H)
      have hMbnd_gt1 : 1 < M_bnd := by
        have h1 : (1 : ℝ) ≤ H ^ 2 * Real.log H := by nlinarith
        nlinarith
      have hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖trivProd χ z / trivProd χ s₀‖ ≤ M_bnd := by
        intro z hz
        have hdz : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hnorm_s0 : ‖s₀‖ ≤ 2 + |s.im| := by
          calc ‖s₀‖ = ‖(s₀.re : ℂ) + (s₀.im : ℂ) * I‖ := by rw [Complex.re_add_im]
            _ ≤ ‖(s₀.re : ℂ)‖ + ‖(s₀.im : ℂ) * I‖ := norm_add_le _ _
            _ = |s₀.re| + |s₀.im| := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 + |s.im| := by rw [abs_of_nonneg (by linarith), hs0_im]; linarith
        have h1z_le : 1 + ‖z‖ ≤ H := by
          have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
            calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
              _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
          dsimp only [H]; linarith
        have hnum : ‖trivProd χ z‖ ≤ C_tr * H ^ 2 := by
          by_cases hz2 : z.re ≤ 2
          · calc ‖trivProd χ z‖ ≤ C_tp * (1 + ‖z‖) ^ 2 := hCtp χ z htriv (hball_re z hz) hz2
              _ ≤ C_tr * H ^ 2 := by gcongr; exact le_max_left _ _
          · have hz_gt2 : 2 < z.re := not_le.mp hz2
            have hz_ne1 : z ≠ 1 := by intro h; subst h; simp at hz_gt2
            simp only [trivProd, hz_ne1, ↓reduceIte, rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 (by linarith)]
            rw [norm_mul]
            have hzm1 : ‖z - 1‖ ≤ 1 + ‖z‖ := by
              calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 1 + ‖z‖ := by rw [norm_one]; ring
            calc ‖z - 1‖ * ‖rayHeckeL χ 0 0 z‖ ≤ H * C2 :=
                  mul_le_mul (hzm1.trans h1z_le) (hC2 M χ 0 0 z hz_gt2.le) (norm_nonneg _) (by linarith)
              _ ≤ C_tr * H ^ 2 := by
                  have hC2_le : C2 ≤ C_tr := le_max_right _ _
                  calc H * C2 ≤ H ^ 2 * C_tr := mul_le_mul (by nlinarith) hC2_le hC2_pos.le (by positivity)
                    _ = C_tr * H ^ 2 := by ring
        have hinv : ‖(trivProd χ s₀)⁻¹‖ ≤ B_inv / r := by
          by_cases him1 : |s.im| ≤ 1
          · have hge : c0 ≤ ‖trivProd χ s₀‖ := hc0 χ s₀ htriv (by linarith) hs0_hi (by rw [hs0_im]; exact him1)
            rw [norm_inv]
            calc ‖trivProd χ s₀‖⁻¹ ≤ c0⁻¹ := inv_anti₀ hc0_pos hge
              _ ≤ B_inv := le_max_left _ _
              _ ≤ B_inv / r := by rw [le_div_iff₀ hr_pos]; nlinarith
          · push_neg at him1
            have hs0_ne1 : s₀ ≠ 1 := by intro h; rw [h] at hs0_lo; simp at hs0_lo; linarith
            have hs0_gt1 : 1 < s₀.re := by linarith
            simp only [trivProd, hs0_ne1, ↓reduceIte, rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hs0_gt1]
            rw [mul_inv, norm_mul, norm_inv]
            have hzm1_ge : 1 ≤ ‖s₀ - 1‖ := by
              have h1 : |s₀.im| ≤ ‖s₀ - 1‖ := by simpa using Complex.abs_im_le_norm (s₀ - 1)
              rw [hs0_im] at h1; linarith
            have hinv1 : ‖s₀ - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hzm1_ge
            have hs0_eq : s₀ = (s₀.re : ℂ) + (s₀.im : ℂ) * I := (Complex.re_add_im s₀).symm
            have hL_inv : ‖(rayHeckeL χ 0 0 s₀)⁻¹‖ ≤ C_inv / r := by
              rw [hs0_eq]
              exact (hCinv M χ 0 0 s₀.re s₀.im hs0_gt1 hs0_hi).trans
                (div_le_div_of_nonneg_left hCinv_pos.le hr_pos (by linarith))
            calc ‖s₀ - 1‖⁻¹ * ‖(rayHeckeL χ 0 0 s₀)⁻¹‖
                ≤ 1 * (C_inv / r) := mul_le_mul hinv1 hL_inv (norm_nonneg _) (by norm_num)
              _ = C_inv / r := one_mul _
              _ ≤ B_inv / r := div_le_div_of_nonneg_right (le_max_right _ _) hr_pos.le
        rw [div_eq_mul_inv, norm_mul]
        have hA_ge : C_tr * B_inv / c_M ≤ A_tr := le_trans (by linarith) (le_max_right _ _)
        calc ‖trivProd χ z‖ * ‖(trivProd χ s₀)⁻¹‖
            ≤ (C_tr * H ^ 2) * (B_inv / r) := by gcongr
          _ = (C_tr * B_inv / c_M) * (H ^ 2 * Real.log H) := by dsimp only [r]; field_simp
          _ ≤ A_tr * (H ^ 2 * Real.log H) := by gcongr
      have hld := (norm_logDeriv_le_of_zero_free hR_pos hMbnd_gt1 hdiff hne hbound).2 s hs_mem
      have hlogM : Real.log M_bnd ≤ (Real.log A_tr + 3) * Real.log H := by
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_mul (by positivity) (by linarith), Real.log_pow]
        have hll : Real.log (Real.log H) ≤ Real.log H := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log H); linarith
        have hlogAtr_nn : 0 ≤ Real.log A_tr := (Real.log_pos hAtr_gt1).le
        push_cast; nlinarith
      have hlogAtr_nn : 0 ≤ Real.log A_tr := (Real.log_pos hAtr_gt1).le
      have hlogAnt_nn : 0 ≤ Real.log A_nt := (Real.log_pos hAnt_gt1).le
      calc ‖deriv (trivProd χ) s / trivProd χ s‖
          ≤ 32 * Real.log M_bnd / R := hld
        _ ≤ 32 * ((Real.log A_tr + 3) * Real.log H) / (r / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hR_lo
        _ = (64 / c_M * (Real.log A_tr + 3)) * (Real.log H) ^ 2 := by dsimp only [r]; field_simp; ring
        _ ≤ C_M * (Real.log H) ^ 2 := by
            dsimp only [C_M]
            exact mul_le_mul_of_nonneg_right (by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              nlinarith [inv_pos.mpr hcM_pos]) (sq_nonneg _)
    by_cases hle : s.re ≤ 1 + r
    · set s₀ : ℂ := ((1 + r : ℝ) : ℂ) + (s.im : ℂ) * I
      have hs0_re : s₀.re = 1 + r := by simp [s₀]
      have hs0_im : s₀.im = s.im := by simp [s₀]
      refine hdisk s₀ (4 * r) (by linarith) le_rfl (by rw [hs0_re]) (by rw [hs0_re]; linarith) hs0_im ?_ ?_
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : s - s₀ = ((s.re - (1 + r) : ℝ) : ℂ) := Complex.ext (by simp [s₀]) (by simp [s₀])
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      · intro z hz
        have hdz : ‖z - s₀‖ ≤ 4 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hre : |z.re - (1 + r)| ≤ 4 * r := by
          have := Complex.abs_re_le_norm (z - s₀); rw [Complex.sub_re, hs0_re] at this; linarith
        have him : |z.im - s.im| ≤ 4 * r := by
          have := Complex.abs_im_le_norm (z - s₀); rw [Complex.sub_im, hs0_im] at this; linarith
        have hzim_le : |z.im| ≤ |s.im| + 4 * r := by
          have := abs_sub_abs_le_abs_sub z.im s.im; linarith
        have hHz_le : |z.im| + 4 ≤ H + 1 := by dsimp only [H]; linarith
        have hlogHz_pos : 0 < Real.log (|z.im| + 4) := Real.log_pos (by linarith [abs_nonneg z.im])
        have hlogHz_le : Real.log (|z.im| + 4) ≤ 2 * Real.log H :=
          (Real.log_le_log (by linarith [abs_nonneg z.im]) hHz_le).trans (hlog_add1 H hH_ge4)
        have h3r_le : 3 * r ≤ c_zf / Real.log (|z.im| + 4) := by
          have hcoef : (3 : ℝ) / 16 ≤ 1 / 2 := by norm_num
          calc 3 * r = (3 / 16) * c_zf / Real.log H := by dsimp only [r, c_M]; ring
            _ ≤ (1 / 2) * c_zf / Real.log H := by gcongr
            _ = c_zf / (2 * Real.log H) := by ring
            _ ≤ c_zf / Real.log (|z.im| + 4) := div_le_div_of_nonneg_left hczf_pos.le hlogHz_pos hlogHz_le
        linarith [(abs_le.mp hre).1]
    · push_neg at hle
      refine hdisk s (r / 2) le_rfl (by linarith) hle.le hs_hi rfl (Metric.mem_closedBall_self (by linarith)) ?_
      intro z hz
      have hdz : ‖z - s‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - s.re| ≤ r / 2 := (by simpa using Complex.abs_re_le_norm (z - s) : |z.re - s.re| ≤ ‖z - s‖).trans hdz
      have hlogHz_pos : 0 < Real.log (|z.im| + 4) := Real.log_pos (by linarith [abs_nonneg z.im])
      have hczf_nn : 0 ≤ c_zf / Real.log (|z.im| + 4) := div_nonneg hczf_pos.le hlogHz_pos.le
      linarith [(abs_le.mp hre).1]

end

end HeathBrown2001
