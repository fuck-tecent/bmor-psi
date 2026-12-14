import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassLFunction
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.PrimeIdealCountingCubic

/-!
# Module 64: Ray-Class + Grossencharacter Prime Ideal Theorem in Z[2^(1/3)]

Establishes the cancellation Prime Ideal Theorem for every nontrivial ray-class
Grossencharacter `(chi, j, k)` modulo `M >= 1` in `K = Q(2^(1/3))`:
1. Ray-class prime counting sums `rayPrimeCoeff`, `rayTheta`, `rayPi` and elementary
   bounds `||rayTheta chi j k X|| <= cubicTheta X <= (3 * log 4) * X`.
2. Termwise logarithmic derivative of `rayHeckeL chi j k` on `{Re(s) > 1}`:
   `-deriv (rayHeckeL chi j k) s / rayHeckeL chi j k s = rayPrimeDirichlet + rayLogDerivDiff`,
   with `rayLogDerivDiff` holomorphic on `{Re(s) > 1/2}`.
3. Discrete summation-by-parts remainder `rayThetaSbpError` holomorphic on `{Re(z) > -1}`,
   and Newman Tauberian convergence `sum_{n=1}^N rayTheta chi j k n / n^2 -> L`
   from `Re(s) = 1` nonvanishing of `rayHeckeLExt chi j k`.
4. Generic monotone Tauberian step applied to `cubicTheta + Re(rayTheta)` and
   `cubicTheta + Im(rayTheta)` to conclude:
   - `tendsto_rayTheta_div_self_zero`: `rayTheta chi j k X / X -> 0`,
   - `tendsto_rayPi_div_x_div_log_zero`: `rayPi chi j k X / (X / log X) -> 0`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-! ### 1. Ray-Class Prime Counting Functions and Bounds -/

/-- Sum of `rayGrossenchar χ j k π` over canonical prime ideals of exact norm `n`. -/
def rayPrimeCoeff {M : ℕ} (χ : RayChar M) (j k : ℤ) (n : ℕ) : ℂ :=
  ∑ π ∈ primeIdealNormFinset n, rayGrossenchar χ j k π

/-- Ray-class Chebyshev theta sum `ϑ(X; χ, j, k) = ∑_{N(π) ≤ X} ψ(π) log N(π)`. -/
def rayTheta {M : ℕ} (χ : RayChar M) (j k : ℤ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ)

/-- Ray-class prime ideal counting sum `π(X; χ, j, k) = ∑_{N(π) ≤ X} ψ(π)`. -/
def rayPi {M : ℕ} (χ : RayChar M) (j k : ℤ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, rayPrimeCoeff χ j k n

lemma rayPrimeCoeff_zero {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayPrimeCoeff χ j k 0 = 0 := by
  simp [rayPrimeCoeff, primeIdealNormFinset_zero]

lemma rayPrimeCoeff_one {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayPrimeCoeff χ j k 1 = 0 := by
  simp [rayPrimeCoeff, primeIdealNormFinset_one]

lemma norm_rayPrimeCoeff_le {M : ℕ} (χ : RayChar M) (j k : ℤ) (n : ℕ) :
    ‖rayPrimeCoeff χ j k n‖ ≤ (primeIdealNormCount n : ℝ) := by
  unfold rayPrimeCoeff primeIdealNormCount
  calc ‖∑ π ∈ primeIdealNormFinset n, rayGrossenchar χ j k π‖
      ≤ ∑ π ∈ primeIdealNormFinset n, ‖rayGrossenchar χ j k π‖ := norm_sum_le _ _
    _ ≤ ∑ _π ∈ primeIdealNormFinset n, (1 : ℝ) :=
        Finset.sum_le_sum fun π _ => norm_rayGrossenchar_le_one χ j k π
    _ = ((primeIdealNormFinset n).card : ℝ) := by simp

lemma norm_rayTheta_le_cubicTheta {M : ℕ} (χ : RayChar M) (j k : ℤ) (X : ℝ) :
    ‖rayTheta χ j k X‖ ≤ cubicTheta X := by
  unfold rayTheta cubicTheta
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg h1)]
        exact mul_le_mul_of_nonneg_right (norm_rayPrimeCoeff_le χ j k n) (Real.log_nonneg h1)

lemma norm_rayTheta_le_three_log4_mul {M : ℕ} (χ : RayChar M) (j k : ℤ) {X : ℝ} (hX : 0 ≤ X) :
    ‖rayTheta χ j k X‖ ≤ (3 * Real.log 4) * X :=
  (norm_rayTheta_le_cubicTheta χ j k X).trans (cubicTheta_le_three_log4_mul X hX)

lemma rayTheta_nat_succ_sub {M : ℕ} (χ : RayChar M) (j k : ℤ) (n : ℕ) :
    rayTheta χ j k ((n + 1 : ℕ) : ℝ) - rayTheta χ j k (n : ℝ) =
      rayPrimeCoeff χ j k (n + 1) * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) := by
  unfold rayTheta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp)]
  ring

lemma rayTheta_zero {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayTheta χ j k 0 = 0 := by
  simp [rayTheta]

lemma rayTheta_floor {M : ℕ} (χ : RayChar M) (j k : ℤ) {X : ℝ} (_hX : 0 ≤ X) :
    rayTheta χ j k X = rayTheta χ j k ((⌊X⌋₊ : ℕ) : ℝ) := by
  unfold rayTheta
  rw [Nat.floor_natCast]

lemma rayTheta_re_add_cubicTheta_mono {M : ℕ} (χ : RayChar M) (j k : ℤ) {X Y : ℝ} (hXY : X ≤ Y) :
    cubicTheta X + (rayTheta χ j k X).re ≤ cubicTheta Y + (rayTheta χ j k Y).re := by
  unfold cubicTheta rayTheta
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono hXY)⟩
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
    have hre_mul : (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ)).re =
        (rayPrimeCoeff χ j k n).re * Real.log (n : ℝ) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_mul, ← add_mul]
    have hge : -(primeIdealNormCount n : ℝ) ≤ (rayPrimeCoeff χ j k n).re := by
      have h1' := neg_le_of_abs_le (Complex.abs_re_le_norm (rayPrimeCoeff χ j k n))
      linarith [norm_rayPrimeCoeff_le χ j k n]
    exact mul_nonneg (by linarith) hlog

lemma rayTheta_im_add_cubicTheta_mono {M : ℕ} (χ : RayChar M) (j k : ℤ) {X Y : ℝ} (hXY : X ≤ Y) :
    cubicTheta X + (rayTheta χ j k X).im ≤ cubicTheta Y + (rayTheta χ j k Y).im := by
  unfold cubicTheta rayTheta
  rw [Complex.im_sum, Complex.im_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono hXY)⟩
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
    have him_mul : (rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ)).im =
        (rayPrimeCoeff χ j k n).im * Real.log (n : ℝ) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [him_mul, ← add_mul]
    have hge : -(primeIdealNormCount n : ℝ) ≤ (rayPrimeCoeff χ j k n).im := by
      have h1' := neg_le_of_abs_le (Complex.abs_im_le_norm (rayPrimeCoeff χ j k n))
      linarith [norm_rayPrimeCoeff_le χ j k n]
    exact mul_nonneg (by linarith) hlog

/-! ### 2. Logarithmic Derivative of `rayHeckeL` on `{Re(s) > 1}` -/

/-- Prime ideal Dirichlet series `Φ(s; χ, j, k) = ∑_π ψ(π) log N(π) / N(π)^s`. -/
def rayPrimeDirichlet {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s

/-- Higher prime-power remainder `D(s; χ, j, k) = ∑_π ψ(π)^2 log N(π) / (N(π)^s * (N(π)^s - ψ(π)))`. -/
def rayLogDerivDiff {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ∑ π ∈ primeIdealNormFinset n,
    (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
      ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k π))

/-- Holomorphic log of `rayHeckeL` on `{Re(s) > 1}`. -/
def rayLogL {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π else 0

lemma norm_sub_rayGrossenchar_ge {M : ℕ} (χ : RayChar M) (j k : ℤ) (π : CubicInt)
    {n : ℕ} (hn : 2 ≤ n) {w : ℂ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw : σ₀ < w.re) :
    (1 - (2 : ℝ) ^ (-σ₀)) * (n : ℝ) ^ w.re ≤ ‖(n : ℂ) ^ w - rayGrossenchar χ j k π‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnw : ‖(n : ℂ) ^ w‖ = (n : ℝ) ^ w.re := Complex.norm_cpow_eq_rpow_re_of_pos hn_pos w
  have hrev : ‖(n : ℂ) ^ w‖ - ‖rayGrossenchar χ j k π‖ ≤ ‖(n : ℂ) ^ w - rayGrossenchar χ j k π‖ :=
    norm_sub_norm_le _ _
  have hpsi : ‖rayGrossenchar χ j k π‖ ≤ 1 := norm_rayGrossenchar_le_one χ j k π
  have hpow_ge : (2 : ℝ) ^ σ₀ ≤ (n : ℝ) ^ w.re := by
    calc (2 : ℝ) ^ σ₀ ≤ (2 : ℝ) ^ w.re := Real.rpow_le_rpow_of_exponent_le (by norm_num) hw.le
      _ ≤ (n : ℝ) ^ w.re := Real.rpow_le_rpow (by norm_num) h2_le (by linarith)
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (-σ₀) * (n : ℝ) ^ w.re := by
    have hmul : (2 : ℝ) ^ (-σ₀) * (2 : ℝ) ^ σ₀ = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    calc (1 : ℝ) = (2 : ℝ) ^ (-σ₀) * (2 : ℝ) ^ σ₀ := hmul.symm
      _ ≤ (2 : ℝ) ^ (-σ₀) * (n : ℝ) ^ w.re := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  rw [hnw] at hrev
  linarith

set_option maxHeartbeats 400000 in
/-- Holomorphicity of `rayLogDerivDiff χ j k` on `{Re(s) > 1/2}`. -/
theorem differentiableOn_rayLogDerivDiff {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    DifferentiableOn ℂ (rayLogDerivDiff χ j k) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  intro s₀ hs₀
  set σ₀ : ℝ := (s₀.re + 1 / 2) / 2
  have hσ₀_gt : (1 : ℝ) / 2 < σ₀ := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hs₀]
  have hσ₀_lt : σ₀ < s₀.re := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hs₀]
  have h2σ₀ : 1 < 2 * σ₀ := by linarith
  set U : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_U : s₀ ∈ U := hσ₀_lt
  set c0 : ℝ := 1 - (2 : ℝ) ^ (-σ₀)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    have hlt : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hdom : Summable (fun n : ℕ =>
      (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀)))) :=
    (summable_primeIdealNormCount_log_rpow h2σ₀).mul_left (1 / c0)
  have hdiffU : DifferentiableOn ℂ (rayLogDerivDiff χ j k) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hdom (fun n => ?_) hU_open (fun n w hw => ?_)
    · by_cases hn : n ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
        · simp [primeIdealNormFinset_zero]
        · simp [primeIdealNormFinset_one]
      · have hn2 : 2 ≤ n := by omega
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        refine fun w hw => ?_
        have hw_gt : σ₀ < w.re := hw
        have hcp : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z) w :=
          DifferentiableAt.const_cpow differentiableAt_id (Or.inl hn_ne)
        have hsum_at : DifferentiableAt ℂ (fun z : ℂ => ∑ π ∈ primeIdealNormFinset n,
            (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
              ((n : ℂ) ^ z * ((n : ℂ) ^ z - rayGrossenchar χ j k π))) w := by
          refine DifferentiableAt.fun_sum fun π _ => ?_
          have hden_at : DifferentiableAt ℂ
              (fun z : ℂ => (n : ℂ) ^ z * ((n : ℂ) ^ z - rayGrossenchar χ j k π)) w :=
            hcp.fun_mul (hcp.fun_sub (differentiableAt_const _))
          have hden_ne : (n : ℂ) ^ w * ((n : ℂ) ^ w - rayGrossenchar χ j k π) ≠ 0 := by
            refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)) ?_
            intro h0
            have hge := norm_sub_rayGrossenchar_ge χ j k π hn2 (by linarith) hw_gt
            rw [h0, norm_zero] at hge
            have hpos : 0 < c0 * (n : ℝ) ^ w.re := mul_pos hc0_pos (Real.rpow_pos_of_pos hn_pos _)
            linarith
          exact (differentiableAt_const _).fun_div hden_at hden_ne
        exact hsum_at.differentiableWithinAt
    · by_cases hn : n ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
        · simp [primeIdealNormFinset_zero, primeIdealNormCount_zero]
        · simp [primeIdealNormFinset_one, primeIdealNormCount_one]
      · have hn2 : 2 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
        have hw_gt : σ₀ < w.re := hw
        have hpow_le : (n : ℝ) ^ (-(2 * w.re)) ≤ (n : ℝ) ^ (-(2 * σ₀)) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
        calc ‖∑ π ∈ primeIdealNormFinset n,
              (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
                ((n : ℂ) ^ w * ((n : ℂ) ^ w - rayGrossenchar χ j k π))‖
            ≤ ∑ π ∈ primeIdealNormFinset n,
              ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
                ((n : ℂ) ^ w * ((n : ℂ) ^ w - rayGrossenchar χ j k π))‖ := norm_sum_le _ _
          _ ≤ ∑ _π ∈ primeIdealNormFinset n,
              (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by
              refine Finset.sum_le_sum fun π _ => ?_
              rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hlog_nn, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
              have hpsi2 : ‖rayGrossenchar χ j k π‖ ^ 2 ≤ 1 := by
                have hle := norm_rayGrossenchar_le_one χ j k π
                nlinarith [norm_nonneg (rayGrossenchar χ j k π)]
              have hnum : ‖rayGrossenchar χ j k π‖ ^ 2 * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by
                nlinarith
              have hden_ge := norm_sub_rayGrossenchar_ge χ j k π hn2 (by linarith) hw_gt
              have hden_pos : 0 < c0 * (n : ℝ) ^ w.re := mul_pos hc0_pos (Real.rpow_pos_of_pos hn_pos _)
              have hprod_ge : (n : ℝ) ^ w.re * (c0 * (n : ℝ) ^ w.re) ≤
                  (n : ℝ) ^ w.re * ‖(n : ℂ) ^ w - rayGrossenchar χ j k π‖ :=
                mul_le_mul_of_nonneg_left hden_ge (Real.rpow_nonneg hn_pos.le _)
              have hprod_pos : 0 < (n : ℝ) ^ w.re * (c0 * (n : ℝ) ^ w.re) :=
                mul_pos (Real.rpow_pos_of_pos hn_pos _) hden_pos
              have hrew : Real.log (n : ℝ) / ((n : ℝ) ^ w.re * (c0 * (n : ℝ) ^ w.re)) =
                  (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * w.re))) := by
                have hmul : (n : ℝ) ^ w.re * (n : ℝ) ^ w.re = (n : ℝ) ^ (2 * w.re) := by
                  rw [← Real.rpow_add hn_pos]; congr 1; ring
                rw [Real.rpow_neg hn_pos.le, ← hmul]
                field_simp [hc0_pos.ne', (Real.rpow_pos_of_pos hn_pos w.re).ne']
              calc ‖rayGrossenchar χ j k π‖ ^ 2 * Real.log (n : ℝ) /
                    ((n : ℝ) ^ w.re * ‖(n : ℂ) ^ w - rayGrossenchar χ j k π‖)
                  ≤ Real.log (n : ℝ) / ((n : ℝ) ^ w.re * (c0 * (n : ℝ) ^ w.re)) :=
                    div_le_div₀ hlog_nn hnum hprod_pos hprod_ge
                _ = (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * w.re))) := hrew
                _ ≤ (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by gcongr
          _ = (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; unfold primeIdealNormCount; ring
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt

/-- `exp (rayLogL χ j k s) = rayHeckeL χ j k s` for `Re(s) > 1`. -/
lemma exp_rayLogL_eq_rayHeckeL {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (rayLogL χ j k s) = rayHeckeL χ j k s := by
  have hdom : Summable (fun n : ℕ => 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))) :=
    (summable_idealNormCount_rpow hs).mul_left 2
  have hsumm : Summable (fun n : ℕ =>
      if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π else 0) := by
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_rpow_le : (n : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h2_le (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have hterm_le : ∀ π ∈ primeIdealNormFinset n, ‖rayLogTerm χ j k s π‖ ≤ 2 * (n : ℝ) ^ (-s.re) := by
        intro π hπ
        have ⟨hcp, hnorm⟩ := mem_primeIdealNormFinset_iff.mp hπ
        set z : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-s)
        have hz_norm : ‖z‖ ≤ (n : ℝ) ^ (-s.re) := by
          dsimp only [z]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
              ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
            _ = (n : ℝ) ^ (-s.re) := one_mul _
        have hz_le_half : ‖z‖ ≤ 1 / 2 := hz_norm.trans hn_rpow_le
        have hz_lt1 : ‖z‖ < 1 := by linarith
        have hlog_eq : rayLogTerm χ j k s π = ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
          unfold rayLogTerm; rw [hnorm]
        rw [hlog_eq]
        have hgeom : Summable (fun m : ℕ => ‖z‖ * ‖z‖ ^ m) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hz_lt1).mul_left ‖z‖
        have hsn : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
          rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
        have h1 : ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤ ∑' m : ℕ, ‖z‖ * ‖z‖ ^ m :=
          (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m => by
            rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
            exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)) hgeom)
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hz_lt1] at h1
        have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖
            ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := h1
          _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
          _ ≤ (n : ℝ) ^ (-s.re) * 2 := mul_le_mul_of_nonneg_right hz_norm (by norm_num)
          _ = 2 * (n : ℝ) ^ (-s.re) := by ring
      calc ‖∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π‖
          ≤ ∑ π ∈ primeIdealNormFinset n, ‖rayLogTerm χ j k s π‖ := norm_sum_le _ _
        _ ≤ ∑ _π ∈ primeIdealNormFinset n, 2 * (n : ℝ) ^ (-s.re) := Finset.sum_le_sum hterm_le
        _ = (primeIdealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ (idealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast primeIdealNormCount_le_idealNormCount n) (by positivity)
        _ = 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
    · simp only [hn, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hsum_range : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1),
        if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π else 0) =
      ∑ π ∈ canonPrimesLe N, rayLogTerm χ j k s π := by
    intro N
    rw [canonPrimesLe_eq_biUnion, Finset.sum_biUnion]
    · have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h2 : 2 ≤ n
      · simp only [h2, ↓reduceIte]
      · have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
        subst hn1
        simp [primeIdealNormFinset_one]
    · intro i _ j' _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hij ((mem_primeIdealNormFinset_iff.mp h1).2.symm.trans
        (mem_primeIdealNormFinset_iff.mp h2).2)
  have htend_log : Tendsto (fun N : ℕ => ∑ π ∈ canonPrimesLe N, rayLogTerm χ j k s π)
      atTop (nhds (rayLogL χ j k s)) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun N => hsum_range N
  have htend_exp : Tendsto (fun N : ℕ => rayFiniteEulerProd χ j k s (canonPrimesLe N))
      atTop (nhds (Complex.exp (rayLogL χ j k s))) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp htend_log
    refine h1.congr fun N => ?_
    exact (rayFiniteEulerProd_eq_exp_sum χ j k hs (canonPrimesLe N)
      (fun π hπ => (mem_canonPrimesLe.mp hπ).1)).symm
  have htend_L := tendsto_rayFiniteEulerProd χ j k hs
  exact tendsto_nhds_unique htend_exp htend_L

set_option maxHeartbeats 600000 in
/-- **Logarithmic Derivative Identity for `rayHeckeL` on `{Re(s) > 1}`**:
    `-deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s = rayPrimeDirichlet χ j k s + rayLogDerivDiff χ j k s`. -/
theorem neg_log_deriv_rayHeckeL {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    -deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s =
      rayPrimeDirichlet χ j k s + rayLogDerivDiff χ j k s := by
  set σ₀ : ℝ := (s.re + 1) / 2
  have hσ₀_gt1 : 1 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lts : σ₀ < s.re := by dsimp only [σ₀]; linarith
  set t : Set ℂ := {w : ℂ | σ₀ < w.re}
  have ht_open : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have ht_conv : Convex ℝ t := by
    intro x hx y hy a b ha hb hab
    have hx' : σ₀ < x.re := hx
    have hy' : σ₀ < y.re := hy
    change σ₀ < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsum_sig : a * σ₀ + b * σ₀ = σ₀ := by linear_combination σ₀ * hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have ht_preconn : IsPreconnected t := ht_conv.isPreconnected
  let g : ℕ → ℂ → ℂ := fun n w =>
    if 2 ≤ n then ∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k w π else 0
  let g' : ℕ → ℂ → ℂ := fun n w =>
    if 2 ≤ n then
      ∑ π ∈ primeIdealNormFinset n,
        -(rayGrossenchar χ j k π * (Real.log (n : ℝ) : ℂ) / ((n : ℂ) ^ w - rayGrossenchar χ j k π))
    else 0
  have hg_deriv : ∀ n : ℕ, ∀ w ∈ t, HasDerivAt (g n) (g' n w) w := by
    intro n w hw
    dsimp only [g, g']
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hw_gt1 : 1 < w.re := lt_trans hσ₀_gt1 hw
      refine HasDerivAt.fun_sum fun π hπ => ?_
      have hnorm : π.norm.natAbs = n := (mem_primeIdealNormFinset_iff.mp hπ).2
      have hfn_eq : (fun z : ℂ => rayLogTerm χ j k z π) =ᶠ[nhds w]
          (fun z : ℂ => -Complex.log (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-z))) := by
        filter_upwards [ht_open.mem_nhds hw] with z hz_t
        have hz_gt1 : 1 < z.re := lt_trans hσ₀_gt1 hz_t
        set ζ : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-z)
        have hζ : ‖ζ‖ < 1 := by
          dsimp only [ζ]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          have hpow : (n : ℝ) ^ (-z.re) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) (by linarith)
          calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-z.re) ≤ 1 * (n : ℝ) ^ (-z.re) :=
                mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
            _ < 1 := by linarith
        have hlog := Complex.hasSum_taylorSeries_neg_log hζ
        have hshift := hlog.summable.tsum_eq_zero_add
        simp only [Nat.cast_zero, div_zero, zero_add] at hshift
        unfold rayLogTerm
        rw [hnorm, ← hlog.tsum_eq, hshift]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hfn_eq
      set ψ : ℂ := rayGrossenchar χ j k π
      have h1_deriv : HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z))
          ((n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1)) w := by
        have hneg : HasDerivAt (fun z : ℂ => -z) (-1) w := (hasDerivAt_id w).neg
        have hcp := HasDerivAt.const_cpow (c := (n : ℂ)) hneg (Or.inl hn_ne)
        simpa [mul_assoc, mul_comm, mul_left_comm] using hcp
      have h2_deriv : HasDerivAt (fun z : ℂ => (1 : ℂ) - ψ * (n : ℂ) ^ (-z))
          (-(ψ * ((n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1)))) w := by
        have hsub := (hasDerivAt_const w (1 : ℂ)).fun_sub (h1_deriv.const_mul ψ)
        convert hsub using 1; ring
      have hslit : (1 : ℂ) - ψ * (n : ℂ) ^ (-w) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        have hnorm_lt : ‖ψ * (n : ℂ) ^ (-w)‖ < 1 := by
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          have hpow : (n : ℝ) ^ (-w.re) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) (by linarith)
          calc ‖ψ‖ * (n : ℝ) ^ (-w.re) ≤ 1 * (n : ℝ) ^ (-w.re) :=
                mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
            _ < 1 := by linarith
        have hre_le : (ψ * (n : ℂ) ^ (-w)).re ≤ ‖ψ * (n : ℂ) ^ (-w)‖ := Complex.re_le_norm _
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have h3_deriv : HasDerivAt (fun z : ℂ => -Complex.log (1 - ψ * (n : ℂ) ^ (-z)))
          (-((-(ψ * ((n : ℂ) ^ (-w) * Complex.log (n : ℂ) * (-1)))) /
            (1 - ψ * (n : ℂ) ^ (-w)))) w := (h2_deriv.clog hslit).neg
      convert h3_deriv using 1
      have hcp_ne : (n : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
      have hlog_eq : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      have hsub_ne : (n : ℂ) ^ w - ψ ≠ 0 := by
        intro h0
        have hge := norm_sub_rayGrossenchar_ge χ j k π hn (by linarith : 0 < σ₀) hw
        rw [h0, norm_zero] at hge
        have hc0 : 0 < 1 - (2 : ℝ) ^ (-σ₀) := by
          have : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
          linarith
        have hpos : 0 < (1 - (2 : ℝ) ^ (-σ₀)) * (n : ℝ) ^ w.re :=
          mul_pos hc0 (Real.rpow_pos_of_pos hn_pos _)
        linarith
      have h1_sub_ne : (1 : ℂ) - ψ * (n : ℂ) ^ (-w) ≠ 0 := by
        intro h0
        apply hsub_ne
        have hmul : (n : ℂ) ^ w * ((1 : ℂ) - ψ * (n : ℂ) ^ (-w)) = (n : ℂ) ^ w - ψ := by
          rw [mul_sub, mul_one, ← mul_assoc, mul_comm ((n : ℂ) ^ w) ψ, mul_assoc,
            ← Complex.cpow_add _ _ hn_ne, add_neg_cancel, Complex.cpow_zero, mul_one]
        rw [← hmul, h0, mul_zero]
      have hneg_pow : (n : ℂ) ^ (-w) = ((n : ℂ) ^ w)⁻¹ := Complex.cpow_neg (n : ℂ) w
      rw [hlog_eq, hneg_pow]
      field_simp [hcp_ne, hsub_ne, h1_sub_ne]
    · simp only [hn, ↓reduceIte]
      exact hasDerivAt_const w 0
  -- Uniform bound on `‖g' n w‖` for `w ∈ t`.
  set c0 : ℝ := 1 - (2 : ℝ) ^ (-σ₀)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    have : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hdom' : Summable (fun n : ℕ =>
      (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀))) :=
    (summable_primeIdealNormCount_log_rpow hσ₀_gt1).mul_left (1 / c0)
  have hg'_bound : ∀ n : ℕ, ∀ w ∈ t,
      ‖g' n w‖ ≤ (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀)) := by
    intro n w hw
    dsimp only [g']
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
      have hpow_le : (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (by linarith [show σ₀ < w.re from hw])
      calc ‖∑ π ∈ primeIdealNormFinset n,
            -(rayGrossenchar χ j k π * (Real.log (n : ℝ) : ℂ) / ((n : ℂ) ^ w - rayGrossenchar χ j k π))‖
          ≤ ∑ π ∈ primeIdealNormFinset n,
            ‖-(rayGrossenchar χ j k π * (Real.log (n : ℝ) : ℂ) / ((n : ℂ) ^ w - rayGrossenchar χ j k π))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _π ∈ primeIdealNormFinset n, (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀)) := by
            refine Finset.sum_le_sum fun π _ => ?_
            rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
            have hnum : ‖rayGrossenchar χ j k π‖ * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by
              nlinarith [norm_rayGrossenchar_le_one χ j k π]
            have hden_ge := norm_sub_rayGrossenchar_ge χ j k π hn (by linarith : 0 < σ₀) hw
            have hden_pos : 0 < c0 * (n : ℝ) ^ w.re := mul_pos hc0_pos (Real.rpow_pos_of_pos hn_pos _)
            have hrew : Real.log (n : ℝ) / (c0 * (n : ℝ) ^ w.re) =
                (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-w.re)) := by
              rw [Real.rpow_neg hn_pos.le]; field_simp [hc0_pos.ne', (Real.rpow_pos_of_pos hn_pos w.re).ne']
            calc ‖rayGrossenchar χ j k π‖ * Real.log (n : ℝ) / ‖(n : ℂ) ^ w - rayGrossenchar χ j k π‖
                ≤ Real.log (n : ℝ) / (c0 * (n : ℝ) ^ w.re) :=
                  div_le_div₀ hlog_nn hnum hden_pos hden_ge
              _ = (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-w.re)) := hrew
              _ ≤ (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀)) := by gcongr
        _ = (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ₀)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold primeIdealNormCount; ring
    · simp only [hn, ↓reduceIte, norm_zero]
      have h1 : n = 0 ∨ 1 ≤ n := by omega
      rcases h1 with rfl | h1
      · simp [primeIdealNormCount_zero]
      · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast h1))) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  -- Summability of `g n s` at `s ∈ t`.
  have hgs_summ : Summable (fun n : ℕ => g n s) := by
    have hdom_g : Summable (fun n : ℕ => 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))) :=
      (summable_idealNormCount_rpow hs).mul_left 2
    refine Summable.of_norm_bounded hdom_g fun n => ?_
    dsimp only [g]
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_rpow_le : (n : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h2_le (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      calc ‖∑ π ∈ primeIdealNormFinset n, rayLogTerm χ j k s π‖
          ≤ ∑ π ∈ primeIdealNormFinset n, ‖rayLogTerm χ j k s π‖ := norm_sum_le _ _
        _ ≤ ∑ _π ∈ primeIdealNormFinset n, 2 * (n : ℝ) ^ (-s.re) := by
            refine Finset.sum_le_sum fun π hπ => ?_
            have hnorm := (mem_primeIdealNormFinset_iff.mp hπ).2
            set z : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-s)
            have hz_norm : ‖z‖ ≤ (n : ℝ) ^ (-s.re) := by
              dsimp only [z]
              rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
              calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
                  ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
                _ = (n : ℝ) ^ (-s.re) := one_mul _
            have hz_lt1 : ‖z‖ < 1 := by linarith
            have hlog_eq : rayLogTerm χ j k s π = ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
              unfold rayLogTerm; rw [hnorm]
            rw [hlog_eq]
            have hgeom : Summable (fun m : ℕ => ‖z‖ * ‖z‖ ^ m) :=
              (summable_geometric_of_lt_one (norm_nonneg _) hz_lt1).mul_left ‖z‖
            have hsn : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
              rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
              exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
            have h1 : ‖∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖ ≤ ∑' m : ℕ, ‖z‖ * ‖z‖ ^ m :=
              (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m => by
                rw [norm_div, norm_pow, pow_succ', Complex.norm_natCast]
                exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)) hgeom)
            rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hz_lt1] at h1
            have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
            calc _ ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := h1
              _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
              _ ≤ (n : ℝ) ^ (-s.re) * 2 := mul_le_mul_of_nonneg_right hz_norm (by norm_num)
              _ = 2 * (n : ℝ) ^ (-s.re) := by ring
        _ = (primeIdealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ (idealNormCount n : ℝ) * (2 * (n : ℝ) ^ (-s.re)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast primeIdealNormCount_le_idealNormCount n) (by positivity)
        _ = 2 * ((idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
    · simp only [hn, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have htsum_deriv : HasDerivAt (rayLogL χ j k) (∑' n : ℕ, g' n s) s :=
    hasDerivAt_tsum_of_isPreconnected hdom' ht_open ht_preconn hg_deriv hg'_bound hσ₀_lts hgs_summ hσ₀_lts
  have hexp_deriv : HasDerivAt (fun w : ℂ => Complex.exp (rayLogL χ j k w))
      (Complex.exp (rayLogL χ j k s) * ∑' n : ℕ, g' n s) s :=
    htsum_deriv.cexp
  have heq_nhds : (fun w : ℂ => Complex.exp (rayLogL χ j k w)) =ᶠ[nhds s] rayHeckeL χ j k := by
    filter_upwards [ht_open.mem_nhds hσ₀_lts] with w hw
    exact exp_rayLogL_eq_rayHeckeL χ j k (lt_trans hσ₀_gt1 hw)
  have hL_deriv : HasDerivAt (rayHeckeL χ j k) (rayHeckeL χ j k s * ∑' n : ℕ, g' n s) s := by
    have h1 := hexp_deriv.congr_of_eventuallyEq heq_nhds.symm
    rwa [exp_rayLogL_eq_rayHeckeL χ j k hs] at h1
  have hL_ne : rayHeckeL χ j k s ≠ 0 := rayHeckeL_ne_zero_of_re_gt_one χ j k hs
  have hlogderiv : -deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s = -(∑' n : ℕ, g' n s) := by
    rw [hL_deriv.deriv]
    field_simp [hL_ne]
  rw [hlogderiv, ← tsum_neg]
  -- Split `-g' n s` into `rayPrimeDirichlet` term + `rayLogDerivDiff` term.
  have hsumm_P : Summable (fun n : ℕ => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s) := by
    refine Summable.of_norm_bounded (summable_primeIdealNormCount_log_rpow hs) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg h1),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_rayPrimeCoeff_le χ j k n) (Real.log_nonneg h1)) (by positivity)
  have hsumm_D : Summable (fun n : ℕ => ∑ π ∈ primeIdealNormFinset n,
      (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
        ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k π))) := by
    have hdom_D : Summable (fun n : ℕ =>
        (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀)))) :=
      (summable_primeIdealNormCount_log_rpow (by linarith)).mul_left (1 / c0)
    refine Summable.of_norm_bounded hdom_D fun n => ?_
    by_cases hn : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [primeIdealNormFinset_zero, primeIdealNormCount_zero]
      · simp [primeIdealNormFinset_one, primeIdealNormCount_one]
    · have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
      have hpow_le : (n : ℝ) ^ (-(2 * s.re)) ≤ (n : ℝ) ^ (-(2 * σ₀)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
      calc ‖∑ π ∈ primeIdealNormFinset n,
            (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
              ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k π))‖
          ≤ ∑ π ∈ primeIdealNormFinset n,
            ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
              ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k π))‖ := norm_sum_le _ _
        _ ≤ ∑ _π ∈ primeIdealNormFinset n, (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by
            refine Finset.sum_le_sum fun π _ => ?_
            rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hlog_nn, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            have hpsi2 : ‖rayGrossenchar χ j k π‖ ^ 2 ≤ 1 := by
              have hle := norm_rayGrossenchar_le_one χ j k π
              nlinarith [norm_nonneg (rayGrossenchar χ j k π)]
            have hnum : ‖rayGrossenchar χ j k π‖ ^ 2 * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by nlinarith
            have hden_ge := norm_sub_rayGrossenchar_ge χ j k π hn2 (by linarith) hσ₀_lts
            have hden_pos : 0 < c0 * (n : ℝ) ^ s.re := mul_pos hc0_pos (Real.rpow_pos_of_pos hn_pos _)
            have hprod_ge : (n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re) ≤
                (n : ℝ) ^ s.re * ‖(n : ℂ) ^ s - rayGrossenchar χ j k π‖ :=
              mul_le_mul_of_nonneg_left hden_ge (Real.rpow_nonneg hn_pos.le _)
            have hprod_pos : 0 < (n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re) :=
              mul_pos (Real.rpow_pos_of_pos hn_pos _) hden_pos
            have hrew : Real.log (n : ℝ) / ((n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re)) =
                (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by
              have hmul : (n : ℝ) ^ s.re * (n : ℝ) ^ s.re = (n : ℝ) ^ (2 * s.re) := by
                rw [← Real.rpow_add hn_pos]; congr 1; ring
              rw [Real.rpow_neg hn_pos.le, ← hmul]
              field_simp [hc0_pos.ne', (Real.rpow_pos_of_pos hn_pos s.re).ne']
            calc _ ≤ Real.log (n : ℝ) / ((n : ℝ) ^ s.re * (c0 * (n : ℝ) ^ s.re)) :=
                  div_le_div₀ hlog_nn hnum hprod_pos hprod_ge
              _ = (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := hrew
              _ ≤ (1 / c0) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by gcongr
        _ = (1 / c0) * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * σ₀))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold primeIdealNormCount; ring
  rw [rayPrimeDirichlet, rayLogDerivDiff, ← hsumm_P.tsum_add hsumm_D]
  refine tsum_congr fun n => ?_
  dsimp only [g']
  by_cases hn : 2 ≤ n
  · simp only [hn, ↓reduceIte, ← Finset.sum_neg_distrib, neg_neg]
    unfold rayPrimeCoeff
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcp_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
    have hsub_ne : (n : ℂ) ^ s - rayGrossenchar χ j k π ≠ 0 := by
      intro h0
      have hge := norm_sub_rayGrossenchar_ge χ j k π hn (by linarith) hσ₀_lts
      rw [h0, norm_zero] at hge
      have hpos : 0 < c0 * (n : ℝ) ^ s.re := mul_pos hc0_pos (Real.rpow_pos_of_pos hn_pos _)
      linarith
    field_simp [hcp_ne, hsub_ne]
    ring
  · have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl
    · simp [primeIdealNormFinset_zero, rayPrimeCoeff_zero]
    · simp [primeIdealNormFinset_one, rayPrimeCoeff_one]

/-! ### 3. Summation by Parts & Newman Tauberian Convergence -/

/-- Summation-by-parts remainder term comparing `∑ rayTheta(n) / n^(2+z)` with `Φ(1+z) / (1+z)`. -/
def rayThetaSbpErrorTerm {M : ℕ} (χ : RayChar M) (j k : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then 0
  else rayTheta χ j k (n : ℝ) *
    (1 / (n : ℂ) ^ ((2 : ℂ) + z) -
      ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z))

def rayThetaSbpError {M : ℕ} (χ : RayChar M) (j k : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, rayThetaSbpErrorTerm χ j k n z

/-- Holomorphicity of `rayThetaSbpError χ j k` on `{Re(z) > -1}`. -/
theorem differentiableOn_rayThetaSbpError {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    DifferentiableOn ℂ (rayThetaSbpError χ j k) {z : ℂ | (-1 : ℝ) < z.re} := by
  intro z₀ hz₀
  set δ : ℝ := (z₀.re + 1) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [Set.mem_ofPred.mp hz₀]
  set U : Set ℂ := Metric.ball z₀ δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hz₀_U : z₀ ∈ U := Metric.mem_ball_self hδ_pos
  set σ₀ : ℝ := z₀.re - δ
  have hσ₀_gt : (-1 : ℝ) < σ₀ := by dsimp only [σ₀, δ]; linarith [Set.mem_ofPred.mp hz₀]
  set M_z : ℝ := ‖(2 : ℂ) + z₀‖ + δ
  have hM_nn : 0 ≤ M_z := by positivity
  have hdom : Summable (fun n : ℕ => ((3 * Real.log 4) * M_z) * (n : ℝ) ^ (-(2 + σ₀))) := by
    have hp : 1 < 2 + σ₀ := by linarith
    exact (Real.summable_nat_rpow_inv.mpr hp).congr (fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]) |>.mul_left ((3 * Real.log 4) * M_z)
  have hdiffU : DifferentiableOn ℂ (rayThetaSbpError χ j k) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hdom (fun n => ?_) hU_open (fun n w hw => ?_)
    · unfold rayThetaSbpErrorTerm
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have h1 : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (n : ℂ) ^ ((2 : ℂ) + w)) U :=
          (differentiableOn_const 1).div
            (fun w _ => (DifferentiableAt.const_cpow ((differentiableAt_const 2).add differentiableAt_id)
              (Or.inl hn_ne)).differentiableWithinAt)
            (fun w _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
        have h2 : DifferentiableOn ℂ (fun w : ℂ => (n : ℂ) ^ (-((1 : ℂ) + w))) U := fun w _ =>
          (DifferentiableAt.const_cpow (((differentiableAt_const 1).add differentiableAt_id).neg)
            (Or.inl hn_ne)).differentiableWithinAt
        have h3 : DifferentiableOn ℂ (fun w : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + w))) U := fun w _ =>
          (DifferentiableAt.const_cpow (((differentiableAt_const 1).add differentiableAt_id).neg)
            (Or.inl hn1_ne)).differentiableWithinAt
        have hden : ∀ w ∈ U, (1 : ℂ) + w ≠ 0 := by
          intro w hw h0
          have hw_dist : ‖w - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          have hre_diff : |w.re - z₀.re| < δ :=
            lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)) hw_dist
          have hw_re : σ₀ < w.re := by linarith [(abs_lt.mp hre_diff).1]
          have hre0 := congrArg Complex.re h0
          simp at hre0; linarith
        exact (differentiableOn_const _).mul (h1.sub ((h2.sub h3).div
          ((differentiableOn_const 1).add differentiableOn_id) hden))
    · unfold rayThetaSbpErrorTerm
      by_cases hn : n = 0
      · simp [hn]; positivity
      · simp only [hn, ↓reduceIte, norm_mul]
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hw_dist : ‖w - z₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have hre_diff : |w.re - z₀.re| < δ :=
          lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)) hw_dist
        have hw_re : σ₀ < w.re := by linarith [(abs_lt.mp hre_diff).1]
        have h2w_le : ‖(2 : ℂ) + w‖ ≤ M_z := by
          have heq : (2 : ℂ) + w = ((2 : ℂ) + z₀) + (w - z₀) := by ring
          rw [heq]
          exact (norm_add_le _ _).trans (by linarith)
        have hbr := norm_sbp_bracket_le hn1 (by linarith : -1 < w.re)
        have hth := norm_rayTheta_le_three_log4_mul χ j k hn_pos.le
        have hpow_le : (n : ℝ) ^ (-(3 + w.re)) ≤ (n : ℝ) ^ (-(3 + σ₀)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        have hcombine : (n : ℝ) * (n : ℝ) ^ (-(3 + σ₀)) = (n : ℝ) ^ (-(2 + σ₀)) := by
          calc (n : ℝ) * (n : ℝ) ^ (-(3 + σ₀)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 + σ₀)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 + -(3 + σ₀)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (-(2 + σ₀)) := by congr 1; ring
        calc ‖rayTheta χ j k (n : ℝ)‖ *
              ‖1 / (n : ℂ) ^ ((2 : ℂ) + w) -
                ((n : ℂ) ^ (-((1 : ℂ) + w)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + w))) / ((1 : ℂ) + w)‖
            ≤ ((3 * Real.log 4) * (n : ℝ)) * (‖(2 : ℂ) + w‖ * (n : ℝ) ^ (-(3 + w.re))) :=
              mul_le_mul hth hbr (norm_nonneg _) (by positivity)
          _ ≤ ((3 * Real.log 4) * (n : ℝ)) * (M_z * (n : ℝ) ^ (-(3 + σ₀))) := by gcongr
          _ = ((3 * Real.log 4) * M_z) * ((n : ℝ) * (n : ℝ) ^ (-(3 + σ₀))) := by ring
          _ = ((3 * Real.log 4) * M_z) * (n : ℝ) ^ (-(2 + σ₀)) := by rw [hcombine]
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hz₀_U)).differentiableWithinAt

/-- Dirichlet series identity on `{Re(z) > 0}`:
    `∑' n, (rayTheta(n) / n) / n^(1+z) = rayPrimeDirichlet(1+z)/(1+z) + rayThetaSbpError z`. -/
lemma tsum_rayTheta_div_cpow_eq {M : ℕ} (χ : RayChar M) (j k : ℤ) {z : ℂ} (hz : 0 < z.re) :
    (∑' n : ℕ, (if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ)) / (n : ℂ) ^ ((1 : ℂ) + z)) =
      rayPrimeDirichlet χ j k ((1 : ℂ) + z) / ((1 : ℂ) + z) + rayThetaSbpError χ j k z := by
  have h1z_re : 1 < ((1 : ℂ) + z).re := by simp [hz]
  have h1z_ne : (1 : ℂ) + z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  -- Summability of `rayTheta n / n^(2+z)`.
  have hsumm_th : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ) ^ ((2 : ℂ) + z)) := by
    have hdom : Summable (fun n : ℕ => (3 * Real.log 4) * (n : ℝ) ^ (-(1 + z.re))) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + z.re)).congr (fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]) |>.mul_left (3 * Real.log 4)
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : n = 0
    · simp [hn]; positivity
    · simp only [hn, ↓reduceIte, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : ((2 : ℂ) + z).re = 2 + z.re := by simp
      rw [hre]
      have hth := norm_rayTheta_le_three_log4_mul χ j k hn_pos.le
      have hrew : (3 * Real.log 4) * (n : ℝ) / (n : ℝ) ^ (2 + z.re) =
          (3 * Real.log 4) * (n : ℝ) ^ (-(1 + z.re)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, mul_assoc]
        congr 1
        calc (n : ℝ) * (n : ℝ) ^ (-(2 + z.re)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 + z.re)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(2 + z.re)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(1 + z.re)) := by congr 1; ring
      calc ‖rayTheta χ j k (n : ℝ)‖ / (n : ℝ) ^ (2 + z.re)
          ≤ ((3 * Real.log 4) * (n : ℝ)) / (n : ℝ) ^ (2 + z.re) :=
            div_le_div_of_nonneg_right hth (Real.rpow_nonneg hn_pos.le _)
        _ = (3 * Real.log 4) * (n : ℝ) ^ (-(1 + z.re)) := hrew
  -- Summability of `rayThetaSbpErrorTerm n z`.
  have hsumm_err : Summable (fun n : ℕ => rayThetaSbpErrorTerm χ j k n z) := by
    have hdom : Summable (fun n : ℕ => ((3 * Real.log 4) * ‖(2 : ℂ) + z‖) * (n : ℝ) ^ (-(2 + z.re))) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 + z.re)).congr (fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]) |>.mul_left ((3 * Real.log 4) * ‖(2 : ℂ) + z‖)
    refine Summable.of_norm_bounded hdom fun n => ?_
    unfold rayThetaSbpErrorTerm
    by_cases hn : n = 0
    · simp [hn]; positivity
    · simp only [hn, ↓reduceIte, norm_mul]
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hbr := norm_sbp_bracket_le hn1 (by linarith : -1 < z.re)
      have hth := norm_rayTheta_le_three_log4_mul χ j k hn_pos.le
      have hcomb : (n : ℝ) * (n : ℝ) ^ (-(3 + z.re)) = (n : ℝ) ^ (-(2 + z.re)) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(3 + z.re)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 + z.re)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(3 + z.re)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(2 + z.re)) := by congr 1; ring
      calc _ ≤ ((3 * Real.log 4) * (n : ℝ)) * (‖(2 : ℂ) + z‖ * (n : ℝ) ^ (-(3 + z.re))) :=
            mul_le_mul hth hbr (norm_nonneg _) (by positivity)
        _ = ((3 * Real.log 4) * ‖(2 : ℂ) + z‖) * (n : ℝ) ^ (-(2 + z.re)) := by rw [← hcomb]; ring
  -- Summability of `rayPrimeCoeff n * log n / n^(1+z)`.
  have hsumm_P : Summable (fun n : ℕ =>
      rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((1 : ℂ) + z)) := by
    refine Summable.of_norm_bounded (summable_primeIdealNormCount_log_rpow h1z_re) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg h1),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_rayPrimeCoeff_le χ j k n) (Real.log_nonneg h1)) (by positivity)
  -- Finite Abel summation identity for `N ≥ 1`.
  have habel : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, rayTheta χ j k (n : ℝ) *
        ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)))) =
      (∑ n ∈ Finset.Icc 1 N, rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-((1 : ℂ) + z))) -
        rayTheta χ j k (N : ℝ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) := by
    intro N
    induction N with
    | zero => simp [rayTheta_zero]
    | succ m ih =>
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      have hstep := rayTheta_nat_succ_sub χ j k m
      linear_combination hstep * ((m + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))
  -- Boundary term `rayTheta N * (N+1)^(-(1+z)) → 0`.
  have hbd_zero : Tendsto (fun N : ℕ =>
      rayTheta χ j k (N : ℝ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_zero : Tendsto (fun N : ℕ => (3 * Real.log 4) * ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-z.re)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hz
      have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa using (h1.comp h2).const_mul (3 * Real.log 4)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hpow_zero
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN1_pos]
    have hre : (-((1 : ℂ) + z)).re = -(1 + z.re) := by simp
    rw [hre]
    have hth := norm_rayTheta_le_three_log4_mul χ j k (Nat.cast_nonneg N)
    have hle1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    have hcomb : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) = ((N + 1 : ℕ) : ℝ) ^ (-z.re) := by
      calc ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re))
          = ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) := by rw [Real.rpow_one]
        _ = ((N + 1 : ℕ) : ℝ) ^ (1 + -(1 + z.re)) := (Real.rpow_add hN1_pos _ _).symm
        _ = ((N + 1 : ℕ) : ℝ) ^ (-z.re) := by congr 1; ring
    calc ‖rayTheta χ j k (N : ℝ)‖ * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re))
        ≤ ((3 * Real.log 4) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) :=
          mul_le_mul_of_nonneg_right hth (Real.rpow_nonneg hN1_pos.le _)
      _ ≤ ((3 * Real.log 4) * ((N + 1 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 + z.re)) := by gcongr
      _ = (3 * Real.log 4) * ((N + 1 : ℕ) : ℝ) ^ (-z.re) := by rw [← hcomb]; ring
  -- Take limits of both sides of `habel`.
  have htsum_diff : (∑' n : ℕ, if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ) ^ ((2 : ℂ) + z)) -
      rayThetaSbpError χ j k z = rayPrimeDirichlet χ j k ((1 : ℂ) + z) / ((1 : ℂ) + z) := by
    unfold rayThetaSbpError
    rw [← hsumm_th.tsum_sub hsumm_err]
    have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        ((if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ) ^ ((2 : ℂ) + z)) -
          rayThetaSbpErrorTerm χ j k n z))
        atTop (nhds (∑' n : ℕ,
          ((if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ) ^ ((2 : ℂ) + z)) -
            rayThetaSbpErrorTerm χ j k n z))) :=
      (hsumm_th.sub hsumm_err).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1),
          rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((1 : ℂ) + z)) / ((1 : ℂ) + z) -
        rayTheta χ j k (N : ℝ) * ((N + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z)) / ((1 : ℂ) + z))
        atTop (nhds (rayPrimeDirichlet χ j k ((1 : ℂ) + z) / ((1 : ℂ) + z))) := by
      have hp := (hsumm_P.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_const ((1 : ℂ) + z)
      have hb := hbd_zero.div_const ((1 : ℂ) + z)
      simpa [rayPrimeDirichlet] using hp.sub hb
    refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [↓reduceIte, rayThetaSbpErrorTerm, rayPrimeCoeff_zero, zero_mul, zero_div, sub_zero, zero_add]
    have hterm_eq : ∀ n ∈ Finset.Icc 1 N,
        (if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ) ^ ((2 : ℂ) + z)) -
          (if n = 0 then 0 else rayTheta χ j k (n : ℝ) *
            (1 / (n : ℂ) ^ ((2 : ℂ) + z) -
              ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z))) =
        rayTheta χ j k (n : ℝ) *
          ((n : ℂ) ^ (-((1 : ℂ) + z)) - ((n + 1 : ℕ) : ℂ) ^ (-((1 : ℂ) + z))) / ((1 : ℂ) + z) := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [hn0, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, habel N, sub_div]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.cpow_neg, div_eq_mul_inv]
  have hlhs : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ)) / (n : ℂ) ^ ((1 : ℂ) + z)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else rayTheta χ j k (n : ℝ) / (n : ℂ) ^ ((2 : ℂ) + z) := by
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpow : (n : ℂ) ^ ((2 : ℂ) + z) = (n : ℂ) * (n : ℂ) ^ ((1 : ℂ) + z) := by
        rw [show (2 : ℂ) + z = (1 : ℂ) + ((1 : ℂ) + z) by ring, Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
      rw [hpow, div_div]
  rw [hlhs]
  linear_combination htsum_diff

set_option maxHeartbeats 600000 in
/-- **Newman Tauberian Convergence for Nontrivial Ray-Class Grossencharacters**:
    If `M >= 1`, `χ.isNontrivial ∨ (j, k) ≠ (0, 0)`, and `rayHeckeLExt χ j k (1 + it) ≠ 0`
    for all `t ∈ ℝ`, then `∑_{n=1}^N rayTheta χ j k n / n^2` converges as `N → ∞`. -/
theorem exists_tendsto_sum_rayTheta_div_sq {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0))
    (hL_ne : ∀ t : ℝ, rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0) :
    ∃ L : ℂ, Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, rayTheta χ j k (n : ℝ) / ((n : ℂ) ^ 2)) atTop (nhds L) := by
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else rayTheta χ j k (n : ℝ) / (n : ℂ)
  set B : ℝ := 3 * Real.log 4
  have hB : 0 ≤ B := by positivity
  have hc0 : c 0 = 0 := by simp [c]
  have hc_bound : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ B := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp only [c]
    simp only [hn0, ↓reduceIte, norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ hn_pos).mpr (norm_rayTheta_le_three_log4_mul χ j k hn_pos.le)
  let g : ℂ → ℂ := fun z =>
    (-deriv (rayHeckeLExt χ j k) ((1 : ℂ) + z) / rayHeckeLExt χ j k ((1 : ℂ) + z) -
      rayLogDerivDiff χ j k ((1 : ℂ) + z)) / ((1 : ℂ) + z) +
    rayThetaSbpError χ j k z
  have hL_ne_ge : ∀ w : ℂ, 1 ≤ w.re → rayHeckeLExt χ j k w ≠ 0 := by
    intro w hw
    by_cases hgt : 1 < w.re
    · rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hgt]
      exact rayHeckeL_ne_zero_of_re_gt_one χ j k hgt
    · have hre1 : w.re = 1 := le_antisymm (not_lt.mp hgt) hw
      have hw_eq : w = 1 + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hre1]
      rw [hw_eq]
      exact hL_ne w.im
  have h_ext : ∀ R : ℝ, 2 ≤ R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∃ g' : ℂ → ℂ,
        (∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ g' z) ∧
        (∀ z : ℂ, 0 < z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
          g' z = ∑' n : ℕ, c n / (n : ℂ) ^ ((1 : ℂ) + z)) ∧
        g' 0 = g 0 := by
    intro R hR
    have hL_cont_line : ContinuousOn (fun t : ℝ => ‖rayHeckeLExt χ j k (1 + (t : ℂ) * I)‖)
        (Set.Icc (-R) R) := by
      refine ContinuousOn.norm fun t _ => ?_
      have hd : DifferentiableAt ℂ (rayHeckeLExt χ j k) (1 + (t : ℂ) * I) :=
        differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt (by simp; norm_num)
      have hmap : ContinuousAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) t :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (ContinuousAt.comp (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * I) hd.continuousAt hmap).continuousWithinAt
    obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩ hL_cont_line
    set η : ℝ := ‖rayHeckeLExt χ j k (1 + (t₀ : ℂ) * I)‖
    have hη_pos : 0 < η := norm_pos_iff.mpr (hL_ne t₀)
    set K : Set ℂ := {w : ℂ | (5 : ℝ) / 6 ≤ w.re ∧ w.re ≤ 1 ∧ -R ≤ w.im ∧ w.im ≤ R}
    have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc ((5 : ℝ) / 6) 1 ×ˢ Set.Icc (-R) R) := by
      ext w
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(w.re, w.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨h1, h2, h3, h4⟩
    have hK_comp : IsCompact K := by
      rw [hK_eq]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hL_cont_K : ContinuousOn (rayHeckeLExt χ j k) K := fun w hw =>
      (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt (by linarith [hw.1])).continuousAt.continuousWithinAt
    have huc := hK_comp.uniformContinuousOn_of_continuous hL_cont_K
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (η / 2) (by linarith)
    set δ : ℝ := min (1 / 6) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le_sixth : δ ≤ 1 / 6 := min_le_left _ _
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hL_ne_box : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
        rayHeckeLExt χ j k ((1 : ℂ) + z) ≠ 0 := by
      intro z hz1 hz2 hz3 hz4
      by_cases hre : 0 ≤ z.re
      · exact hL_ne_ge ((1 : ℂ) + z) (by simp; linarith)
      · have hw_K : (1 : ℂ) + z ∈ K := ⟨by simp; linarith, by simp; linarith, by simp; exact hz3, by simp; exact hz4⟩
        have hw1_K : (1 : ℂ) + (z.im : ℂ) * I ∈ K := ⟨by simp; norm_num, by simp, by simp; exact hz3, by simp; exact hz4⟩
        have hdist : dist ((1 : ℂ) + z) ((1 : ℂ) + (z.im : ℂ) * I) < δ₀ := by
          rw [dist_eq_norm]
          have hsub : ((1 : ℂ) + z) - ((1 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (not_le.mp hre)]
          linarith
        have hdiff_lt := hδ₀ _ hw_K _ hw1_K hdist
        rw [dist_eq_norm] at hdiff_lt
        have hmin_ge : η ≤ ‖rayHeckeLExt χ j k (1 + (z.im : ℂ) * I)‖ := ht₀_min ⟨hz3, hz4⟩
        intro hzero
        rw [hzero, zero_sub, norm_neg] at hdiff_lt
        linarith
    refine ⟨δ, hδ_pos, by linarith, g, ?_, ?_, rfl⟩
    · intro z hz1 hz2 hz3 hz4
      have h1z_gt : (2 : ℝ) / 3 < ((1 : ℂ) + z).re := by simp; linarith
      have h1z_half : (1 : ℝ) / 2 < ((1 : ℂ) + z).re := by simp; linarith
      have h1z_ne : (1 : ℂ) + z ≠ 0 := by
        intro h; have hre := congrArg Complex.re h; simp at hre; linarith
      have hshift : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) + w) z :=
        (differentiableAt_const (1 : ℂ)).add differentiableAt_id
      have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hL_diff_on : DifferentiableOn ℂ (rayHeckeLExt χ j k) {w : ℂ | (2 : ℝ) / 3 < w.re} :=
        fun w hw => (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt hw).differentiableWithinAt
      have hL_diff : DifferentiableAt ℂ (rayHeckeLExt χ j k) ((1 : ℂ) + z) :=
        hL_diff_on.differentiableAt (hU_open.mem_nhds h1z_gt)
      have hL'_diff : DifferentiableAt ℂ (deriv (rayHeckeLExt χ j k)) ((1 : ℂ) + z) :=
        (hL_diff_on.deriv hU_open).differentiableAt (hU_open.mem_nhds h1z_gt)
      have hD_open : IsOpen {w : ℂ | (1 : ℝ) / 2 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hD_diff : DifferentiableAt ℂ (rayLogDerivDiff χ j k) ((1 : ℂ) + z) :=
        (differentiableOn_rayLogDerivDiff χ j k).differentiableAt (hD_open.mem_nhds h1z_half)
      have hE_open : IsOpen {w : ℂ | (-1 : ℝ) < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hE_diff : DifferentiableAt ℂ (rayThetaSbpError χ j k) z :=
        (differentiableOn_rayThetaSbpError χ j k).differentiableAt
          (hE_open.mem_nhds (by change (-1 : ℝ) < z.re; linarith))
      have h1 : DifferentiableAt ℂ (fun w : ℂ => -deriv (rayHeckeLExt χ j k) ((1 : ℂ) + w)) z :=
        (hL'_diff.comp z hshift).neg
      have h2 : DifferentiableAt ℂ (fun w : ℂ => rayHeckeLExt χ j k ((1 : ℂ) + w)) z :=
        hL_diff.comp z hshift
      have h3 : DifferentiableAt ℂ (fun w : ℂ => rayLogDerivDiff χ j k ((1 : ℂ) + w)) z :=
        hD_diff.comp z hshift
      exact ((h1.div h2 (hL_ne_box z hz1 hz2 hz3 hz4)).sub h3).div hshift h1z_ne |>.add hE_diff
    · intro z hz_pos _ _ _
      have h1z_gt1 : 1 < ((1 : ℂ) + z).re := by simp [hz_pos]
      have hopen1 : IsOpen {w : ℂ | (1 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hev : rayHeckeLExt χ j k =ᶠ[nhds ((1 : ℂ) + z)] rayHeckeL χ j k := by
        filter_upwards [hopen1.mem_nhds h1z_gt1] with w hw
        exact rayHeckeLExt_eq_of_re_gt_one hM χ j k hw
      have hL_eq : rayHeckeLExt χ j k ((1 : ℂ) + z) = rayHeckeL χ j k ((1 : ℂ) + z) :=
        rayHeckeLExt_eq_of_re_gt_one hM χ j k h1z_gt1
      have hd_eq : deriv (rayHeckeLExt χ j k) ((1 : ℂ) + z) = deriv (rayHeckeL χ j k) ((1 : ℂ) + z) :=
        hev.deriv_eq
      have hld := neg_log_deriv_rayHeckeL χ j k h1z_gt1
      have hsub : -deriv (rayHeckeLExt χ j k) ((1 : ℂ) + z) / rayHeckeLExt χ j k ((1 : ℂ) + z) -
          rayLogDerivDiff χ j k ((1 : ℂ) + z) = rayPrimeDirichlet χ j k ((1 : ℂ) + z) := by
        rw [hd_eq, hL_eq, hld]; ring
      dsimp only [g]
      rw [hsub, ← tsum_rayTheta_div_cpow_eq χ j k hz_pos]
  have hnewman := newman_tauberian_dirichlet hB hc0 hc_bound (g 0) h_ext
  refine ⟨g 0, hnewman.congr fun N => ?_⟩
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  dsimp only [c]
  simp only [hn0, ↓reduceIte]
  rw [div_div, pow_two]

/-! ### 4. Generic Monotone Tauberian Lemma & Ray-Class Prime Ideal Theorem -/

/-- Generic Newman-Korevaar monotone Tauberian step:
    if `A : ℝ → ℝ` is monotone nondecreasing, step-constant at `⌊X⌋₊`, and
    `∑_{n=1}^N (A(n) - n) / n^2` converges, then `A(X) / X → 1` as `X → ∞`. -/
lemma tendsto_div_self_of_mono_and_sum_sub_div_sq
    {A : ℝ → ℝ} (hmono : ∀ {x y : ℝ}, x ≤ y → A x ≤ A y)
    (hfloor : ∀ X : ℝ, 0 ≤ X → A X = A ((⌊X⌋₊ : ℕ) : ℝ))
    (hsum : ∃ L : ℝ, Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) atTop (nhds L)) :
    Tendsto (fun X : ℝ => A X / X) atTop (nhds 1) := by
  obtain ⟨L, hL⟩ := hsum
  have hCauchy : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → M ≤ N →
      |∑ n ∈ Finset.Ioc M N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)| < δ := by
    intro δ hδ
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N₀, hN₀⟩ := hL (δ / 2) (by linarith)
    refine ⟨max N₀ 1, fun M N hM hMN => ?_⟩
    have hM0 : N₀ ≤ M := le_trans (le_max_left _ _) hM
    have hN0 : N₀ ≤ N := le_trans hM0 hMN
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hsplit : (∑ n ∈ Finset.Icc 1 N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) -
        (∑ n ∈ Finset.Icc 1 M, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) =
        ∑ n ∈ Finset.Ioc M N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]
        intro k h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [← hsplit]
    have dM := hN₀ M hM0
    have dN := hN₀ N hN0
    rw [Real.dist_eq] at dM dN
    have htri := abs_sub_le
      (∑ n ∈ Finset.Icc 1 N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) L
      (∑ n ∈ Finset.Icc 1 M, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2))
    rw [abs_sub_comm L] at htri
    linarith
  have hupper : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      A (m : ℝ) ≤ (1 + 2 * ε) * (m : ℝ) := by
    intro ε hε hε1
    set δ : ℝ := ε ^ 2 / (4 * (1 + ε) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₀, hN₀⟩ := hCauchy δ hδ_pos
    refine ⟨max N₀ (Nat.ceil (4 / ε) + 2), fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hm_N0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_large : 4 / ε + 2 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (4 / ε) + 2 ≤ m := le_trans (le_max_right _ _) hm
      have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 / ε) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    set N : ℕ := ⌊(1 + ε) * (m : ℝ)⌋₊
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 4 / ε := by positivity
      linarith
    have hN_gt : (1 + ε) * (m : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have hN_le : (N : ℝ) ≤ (1 + ε) * (m : ℝ) := Nat.floor_le (by positivity)
    have hεm : 4 ≤ ε * (m : ℝ) := by
      have h1 : 4 / ε ≤ (m : ℝ) := by linarith
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hMN : m ≤ N := by
      have : (m : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hcard : ε * (m : ℝ) / 2 ≤ ((N - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hMN]; linarith
    have hterm_ge : ∀ n ∈ Finset.Ioc m N,
        ε / ((1 + ε) ^ 2 * (m : ℝ)) ≤ (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      intro n hn
      have hn1 : m < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ N := (Finset.mem_Ioc.mp hn).2
      have hth_ge : (1 + 2 * ε) * (m : ℝ) ≤ A (n : ℝ) :=
        le_trans (le_of_lt hlt) (hmono (by exact_mod_cast (le_of_lt hn1)))
      have hn_le : (n : ℝ) ≤ (1 + ε) * (m : ℝ) := le_trans (by exact_mod_cast hn2) hN_le
      have hnum : ε * (m : ℝ) ≤ A (n : ℝ) - (n : ℝ) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hden : (n : ℝ) ^ 2 ≤ ((1 + ε) * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hn_pos.le hn_le 2
      calc ε / ((1 + ε) ^ 2 * (m : ℝ))
          = (ε * (m : ℝ)) / ((1 + ε) * (m : ℝ)) ^ 2 := by
            field_simp [hm_pos.ne', (show (1 + ε : ℝ) ≠ 0 by linarith)]
        _ ≤ (A (n : ℝ) - (n : ℝ)) / ((1 + ε) * (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (A (n : ℝ) - (n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith [mul_pos hε hm_pos]) (by positivity) hden
    have hsum_ge : δ * 2 ≤ ∑ n ∈ Finset.Ioc m N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      calc δ * 2 = (ε * (m : ℝ) / 2) * (ε / ((1 + ε) ^ 2 * (m : ℝ))) := by
            dsimp only [δ]; field_simp [hm_pos.ne', (show (1 + ε : ℝ) ≠ 0 by linarith)]; ring
        _ ≤ ((N - m : ℕ) : ℝ) * (ε / ((1 + ε) ^ 2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ∑ _n ∈ Finset.Ioc m N, ε / ((1 + ε) ^ 2 * (m : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ioc m N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_ge
    have hcau := hN₀ m N hm_N0 hMN
    have hlt_abs : ∑ n ∈ Finset.Ioc m N, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) < δ :=
      lt_of_le_of_lt (le_abs_self _) hcau
    linarith
  have hlower : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      (1 - 2 * ε) * (m : ℝ) ≤ A (m : ℝ) := by
    intro ε hε hεhalf
    set δ : ℝ := ε ^ 2 / 4
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N₀, hN₀⟩ := hCauchy δ hδ_pos
    refine ⟨max (2 * N₀ + 2) (Nat.ceil (4 / ε) + 4), fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hm_N0 : 2 * N₀ + 2 ≤ m := le_trans (le_max_left _ _) hm
    have hm_large : 4 / ε + 4 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (4 / ε) + 4 ≤ m := le_trans (le_max_right _ _) hm
      have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 / ε) : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 4 / ε := by positivity
      linarith
    set M : ℕ := ⌊(1 - ε) * (m : ℝ)⌋₊
    have hM_gt : (1 - ε) * (m : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM_le : (M : ℝ) ≤ (1 - ε) * (m : ℝ) := Nat.floor_le (by nlinarith)
    have hεm : 4 ≤ ε * (m : ℝ) := by
      have h1 : 4 / ε ≤ (m : ℝ) := by linarith
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hM_ge_N0 : N₀ ≤ M := by
      have h1 : (N₀ : ℝ) ≤ (M : ℝ) := by
        have h2 : (2 * N₀ + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_N0
        nlinarith
      exact_mod_cast h1
    have hMm : M ≤ m := by
      have : (M : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast this
    have hcard : ε * (m : ℝ) / 2 ≤ ((m - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub hMm]; linarith
    have hterm_le : ∀ n ∈ Finset.Ioc M m,
        (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) ≤ -(ε / (2 * (m : ℝ))) := by
      intro n hn
      have hn1 : M < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ m := (Finset.mem_Ioc.mp hn).2
      have hth_le : A (n : ℝ) ≤ (1 - 2 * ε) * (m : ℝ) :=
        le_trans (hmono (by exact_mod_cast hn2)) (le_of_lt hlt)
      have hn_ge : (1 - ε) * (m : ℝ) - 1 < (n : ℝ) := lt_trans hM_gt (by exact_mod_cast hn1)
      have hnum_le : A (n : ℝ) - (n : ℝ) ≤ -(ε * (m : ℝ) / 2) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn2
      have hden_le : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le_m 2
      have hneg_ge : ε * (m : ℝ) / 2 ≤ (n : ℝ) - A (n : ℝ) := by linarith
      have hdiv_ge : ε / (2 * (m : ℝ)) ≤ ((n : ℝ) - A (n : ℝ)) / (n : ℝ) ^ 2 := by
        calc ε / (2 * (m : ℝ))
            = (ε * (m : ℝ) / 2) / (m : ℝ) ^ 2 := by field_simp [hm_pos.ne']
          _ ≤ ((n : ℝ) - A (n : ℝ)) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hneg_ge (by positivity)
          _ ≤ ((n : ℝ) - A (n : ℝ)) / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by linarith [mul_pos hε hm_pos]) (by positivity) hden_le
      have hneg_eq : (A (n : ℝ) - (n : ℝ)) / (n : ℝ) ^ 2 = -(((n : ℝ) - A (n : ℝ)) / (n : ℝ) ^ 2) := by ring
      rw [hneg_eq]; linarith
    have hsum_le : ∑ n ∈ Finset.Ioc M m, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) ≤ -δ := by
      have h1 : ∑ n ∈ Finset.Ioc M m, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) ≤
          ∑ _n ∈ Finset.Ioc M m, -(ε / (2 * (m : ℝ))) := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      have h2 : δ ≤ ((m - M : ℕ) : ℝ) * (ε / (2 * (m : ℝ))) := by
        calc δ = (ε * (m : ℝ) / 2) * (ε / (2 * (m : ℝ))) := by
              dsimp only [δ]; field_simp [hm_pos.ne']; ring
          _ ≤ ((m - M : ℕ) : ℝ) * (ε / (2 * (m : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hcau := hN₀ M m hM_ge_N0 hMm
    have hgt_neg : -δ < ∑ n ∈ Finset.Ioc M m, (A (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) := by
      linarith [(abs_lt.mp hcau).1]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_half : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_lt1 : η < 1 := by linarith
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  obtain ⟨M₁, hM₁⟩ := hupper η hη_pos hη_lt1
  obtain ⟨M₂, hM₂⟩ := hlower η hη_pos hη_half
  refine ⟨max ((max M₁ M₂ + 1 : ℕ) : ℝ) (2 / η + 2), fun X hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / η + 2) (le_trans (le_max_right _ _) hX)
  set m : ℕ := ⌊X⌋₊
  have hm_le : (m : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_lt : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
  have hm_ge : max M₁ M₂ ≤ m := by
    have h1 : ((max M₁ M₂ + 1 : ℕ) : ℝ) ≤ X := le_trans (le_max_left _ _) hX
    have h2 : (max M₁ M₂ : ℝ) < (m : ℝ) := by push_cast at h1; linarith
    exact_mod_cast h2.le
  have hX_large : 2 / η + 2 ≤ X := le_trans (le_max_right _ _) hX
  have h1_div_X : 1 / X ≤ η / 2 := by
    rw [div_le_div_iff₀ hX_pos (by norm_num)]
    have h2 : 2 / η ≤ X := by linarith
    have h3 := (div_le_iff₀ hη_pos).mp h2
    linarith
  rw [hfloor X hX_pos.le]
  have hup := hM₁ m (le_trans (le_max_left _ _) hm_ge)
  have hlo := hM₂ m (le_trans (le_max_right _ _) hm_ge)
  have hdiv_up : A (m : ℝ) / X ≤ 1 + 2 * η := by
    rw [div_le_iff₀ hX_pos]
    calc A (m : ℝ) ≤ (1 + 2 * η) * (m : ℝ) := hup
      _ ≤ (1 + 2 * η) * X := mul_le_mul_of_nonneg_left hm_le (by linarith)
  have hdiv_lo : 1 - 3 * η ≤ A (m : ℝ) / X := by
    rw [le_div_iff₀ hX_pos]
    have hXm : X - 1 ≤ (m : ℝ) := by linarith
    have h1 : (1 - 2 * η) * (X - 1) ≤ A (m : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hXm (by linarith)) hlo
    have h2 : 1 ≤ η * X := by
      have : 1 / X ≤ η / 2 := h1_div_X
      have := (div_le_iff₀ hX_pos).mp this
      linarith
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Ray-Class + Grossencharacter Prime Ideal Theorem (Chebyshev Form)**:
    For every nontrivial `(χ, j, k)` with `rayHeckeLExt χ j k (1 + it) ≠ 0`,
    `rayTheta χ j k X / X → 0` as `X → ∞`. -/
theorem tendsto_rayTheta_div_self_zero {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0))
    (hL_ne : ∀ t : ℝ, rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0) :
    Tendsto (fun X : ℝ => rayTheta χ j k X / (X : ℂ)) atTop (nhds 0) := by
  obtain ⟨L_ray, hL_ray⟩ := exists_tendsto_sum_rayTheta_div_sq hM χ j k hnt hL_ne
  obtain ⟨L_c, hL_c⟩ := exists_tendsto_sum_cubicTheta_sub_div_sq
  have hRe_sum : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) + (rayTheta χ j k (n : ℝ)).re - (n : ℝ)) / ((n : ℝ) ^ 2))
      atTop (nhds (L_c + L_ray.re)) := by
    have hr := (Complex.continuous_re.tendsto L_ray).comp hL_ray
    have hadd := hL_c.add hr
    refine hadd.congr fun N => ?_
    change (∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) +
        (∑ n ∈ Finset.Icc 1 N, rayTheta χ j k (n : ℝ) / ((n : ℂ) ^ 2)).re = _
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdiv_re : (rayTheta χ j k (n : ℝ) / ((n : ℂ) ^ 2)).re =
        (rayTheta χ j k (n : ℝ)).re / ((n : ℝ) ^ 2) := by
      have hcast : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_re]
    rw [hdiv_re]; ring
  have hIm_sum : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) + (rayTheta χ j k (n : ℝ)).im - (n : ℝ)) / ((n : ℝ) ^ 2))
      atTop (nhds (L_c + L_ray.im)) := by
    have hi := (Complex.continuous_im.tendsto L_ray).comp hL_ray
    have hadd := hL_c.add hi
    refine hadd.congr fun N => ?_
    change (∑ n ∈ Finset.Icc 1 N, (cubicTheta (n : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)) +
        (∑ n ∈ Finset.Icc 1 N, rayTheta χ j k (n : ℝ) / ((n : ℂ) ^ 2)).im = _
    rw [Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdiv_im : (rayTheta χ j k (n : ℝ) / ((n : ℂ) ^ 2)).im =
        (rayTheta χ j k (n : ℝ)).im / ((n : ℝ) ^ 2) := by
      have hcast : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_im]
    rw [hdiv_im]; ring
  have hRe_tend := tendsto_div_self_of_mono_and_sum_sub_div_sq
    (A := fun X => cubicTheta X + (rayTheta χ j k X).re)
    (fun hXY => rayTheta_re_add_cubicTheta_mono χ j k hXY)
    (fun X hX => by
      have hc : cubicTheta X = cubicTheta ((⌊X⌋₊ : ℕ) : ℝ) := by unfold cubicTheta; rw [Nat.floor_natCast]
      rw [hc, rayTheta_floor χ j k hX])
    ⟨L_c + L_ray.re, hRe_sum⟩
  have hIm_tend := tendsto_div_self_of_mono_and_sum_sub_div_sq
    (A := fun X => cubicTheta X + (rayTheta χ j k X).im)
    (fun hXY => rayTheta_im_add_cubicTheta_mono χ j k hXY)
    (fun X hX => by
      have hc : cubicTheta X = cubicTheta ((⌊X⌋₊ : ℕ) : ℝ) := by unfold cubicTheta; rw [Nat.floor_natCast]
      rw [hc, rayTheta_floor χ j k hX])
    ⟨L_c + L_ray.im, hIm_sum⟩
  have hre0 : Tendsto (fun X : ℝ => (rayTheta χ j k X).re / X) atTop (nhds 0) := by
    have hsub := hRe_tend.sub tendsto_cubicTheta_div_self
    rw [sub_self] at hsub
    refine hsub.congr fun X => by ring
  have him0 : Tendsto (fun X : ℝ => (rayTheta χ j k X).im / X) atTop (nhds 0) := by
    have hsub := hIm_tend.sub tendsto_cubicTheta_div_self
    rw [sub_self] at hsub
    refine hsub.congr fun X => by ring
  have hcomb : Tendsto (fun X : ℝ => ((rayTheta χ j k X).re / X : ℂ) + ((rayTheta χ j k X).im / X : ℂ) * I)
      atTop (nhds 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hre0
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp him0).mul_const I
    simpa using h1.add h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- **Ray-Class + Grossencharacter Prime Ideal Theorem (`π_K` Form)**:
    For every nontrivial `(χ, j, k)` with `rayHeckeLExt χ j k (1 + it) ≠ 0`,
    `rayPi χ j k X / (X / Real.log X) → 0` as `X → ∞`. -/
theorem tendsto_rayPi_div_x_div_log_zero {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0))
    (hL_ne : ∀ t : ℝ, rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0) :
    Tendsto (fun X : ℝ => rayPi χ j k X / ((X / Real.log X : ℝ) : ℂ)) atTop (nhds 0) := by
  have hth := tendsto_rayTheta_div_self_zero hM χ j k hnt hL_ne
  rw [tendsto_zero_iff_norm_tendsto_zero] at hth ⊢
  rw [Metric.tendsto_atTop] at hth ⊢
  intro ε hε
  -- For any `δ ∈ (0, 1/2)`, split `rayPi X` at `Y = X^(1 - δ)`.
  -- On `[1, Y]`, `‖∑_{n ≤ Y} rayPrimeCoeff n‖ ≤ cubicPi Y ≤ 3 * Y`.
  -- On `(Y, X]`, `rayPrimeCoeff n = (rayPrimeCoeff n * log n) / log n`, and by Abel summation
  -- `‖∑_{Y < n ≤ X} rayPrimeCoeff n‖ ≤ 2 * sup_{Y ≤ u ≤ X} ‖rayTheta u‖ / log Y`.
  set δ : ℝ := min (ε / 12) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 12 := min_le_left _ _
  obtain ⟨X₁, hX₁⟩ := hth δ hδ_pos
  -- Choose `X₀` large enough so that `X^(1 - δ) ≥ max X₁ 4` and `X^(-δ) * log X ≤ ε / 12`.
  have hpow_log : Tendsto (fun X : ℝ => X ^ (-δ) * Real.log X) atTop (nhds 0) := by
    have htop : Tendsto (fun X : ℝ => (2 / δ) * X ^ (-(δ / 2))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < δ / 2)).const_mul (2 / δ)
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hX)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hX_pos : 0 < X := by linarith
      have hlog_le : Real.log X ≤ (2 / δ) * X ^ (δ / 2) := by
        have h1 := Real.add_one_le_exp ((δ / 2) * Real.log X)
        have h2 : Real.exp ((δ / 2) * Real.log X) = X ^ (δ / 2) := by
          rw [Real.rpow_def_of_pos hX_pos, mul_comm]
        rw [h2] at h1
        have h3 : (δ / 2) * Real.log X ≤ X ^ (δ / 2) := by linarith
        have h4 : (2 / δ) * ((δ / 2) * Real.log X) ≤ (2 / δ) * X ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : (2 / δ) * ((δ / 2) * Real.log X) = Real.log X := by field_simp [hδ_pos.ne']
        linarith
      calc X ^ (-δ) * Real.log X ≤ X ^ (-δ) * ((2 / δ) * X ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hX_pos.le _)
        _ = (2 / δ) * (X ^ (-δ) * X ^ (δ / 2)) := by ring
        _ = (2 / δ) * X ^ (-(δ / 2)) := by rw [← Real.rpow_add hX_pos]; congr 2; ring
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hpow_log (ε / 12) (by linarith)
  set B₁ : ℝ := max (max X₁ 4) 1
  have hB₁_pos : 0 < B₁ := by positivity
  set X₀ : ℝ := max (max X₂ 16) (B₁ ^ ((1 : ℝ) / (1 - δ)) + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_ge16 : 16 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX_geX2 : X₂ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set Y : ℝ := X ^ (1 - δ)
  have hY_ge_B1 : B₁ ≤ Y := by
    have hX_geB : B₁ ^ ((1 : ℝ) / (1 - δ)) ≤ X := by
      have := le_trans (le_max_right _ _) hX; linarith
    calc B₁ = (B₁ ^ ((1 : ℝ) / (1 - δ))) ^ (1 - δ) := by
          rw [← Real.rpow_mul hB₁_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
      _ ≤ X ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hX_geB (by linarith)
  have hY_ge_X1 : X₁ ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hY_ge_B1)
  have hY_ge4 : 4 ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hY_ge_B1)
  have hY_pos : 0 < Y := by linarith
  have hY_le_X : Y ≤ X := by
    calc X ^ (1 - δ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hlogY_eq : Real.log Y = (1 - δ) * Real.log X := by
    dsimp only [Y]; rw [Real.log_rpow hX_pos]
  have hlogY_pos : 0 < Real.log Y := by rw [hlogY_eq]; nlinarith
  set M₀ : ℕ := ⌊Y⌋₊
  set N₀ : ℕ := ⌊X⌋₊
  have hM0_le_N0 : M₀ ≤ N₀ := Nat.floor_mono hY_le_X
  have hM0_ge4 : 4 ≤ M₀ := Nat.le_floor hY_ge4
  -- Split `rayPi X` into `[1, M₀]` and `(M₀, N₀]`.
  have hsplit : rayPi χ j k X =
      (∑ n ∈ Finset.Icc 1 M₀, rayPrimeCoeff χ j k n) +
      (∑ n ∈ Finset.Ioc M₀ N₀, rayPrimeCoeff χ j k n) := by
    unfold rayPi
    have hunion : Finset.Icc 1 N₀ = Finset.Icc 1 M₀ ∪ Finset.Ioc M₀ N₀ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M₀) (Finset.Ioc M₀ N₀) := by
      rw [Finset.disjoint_left]
      intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  -- Bound Part 1: `‖∑_{n ≤ M₀} rayPrimeCoeff n‖ ≤ cubicTheta Y / log 2 ≤ 3 * log 4 / log 2 * Y = 6 * Y`.
  have hpart1 : ‖∑ n ∈ Finset.Icc 1 M₀, rayPrimeCoeff χ j k n‖ ≤ 6 * Y := by
    have h1 : ‖∑ n ∈ Finset.Icc 1 M₀, rayPrimeCoeff χ j k n‖ ≤
        ∑ n ∈ Finset.Icc 1 M₀, (primeIdealNormCount n : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_rayPrimeCoeff_le χ j k n)
    have h2 : (∑ n ∈ Finset.Icc 1 M₀, (primeIdealNormCount n : ℝ)) * Real.log 2 ≤ cubicTheta Y := by
      rw [Finset.sum_mul]
      unfold cubicTheta
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hn1 : n = 1
      · subst hn1; simp [primeIdealNormCount_one]
      · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)) (Nat.cast_nonneg _)
    have hthY : cubicTheta Y ≤ (3 * Real.log 4) * Y := cubicTheta_le_three_log4_mul Y hY_pos.le
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hlog4] at hthY
    have h3 : ∑ n ∈ Finset.Icc 1 M₀, (primeIdealNormCount n : ℝ) ≤ 6 * Y := by nlinarith
    exact h1.trans h3
  -- Bound Part 2 by Abel summation on `(M₀, N₀]`.
  have habel_tail : ∀ K : ℕ, M₀ ≤ K →
      (∑ n ∈ Finset.Ioc M₀ K, rayPrimeCoeff χ j k n) =
        rayTheta χ j k (K : ℝ) / (Real.log (K : ℝ) : ℂ) -
        rayTheta χ j k (M₀ : ℝ) / (Real.log (M₀ : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ico M₀ K, rayTheta χ j k (n : ℝ) *
          ((1 : ℂ) / (Real.log (n : ℝ) : ℂ) - (1 : ℂ) / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc M₀ (m + 1) = insert (m + 1) (Finset.Ioc M₀ m) := by
        ext k'; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico M₀ (m + 1) = insert m (Finset.Ico M₀ m) := by
        ext k'; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ih]
      have hlog_ne : (Real.log ((m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))).ne'
      have hstep := rayTheta_nat_succ_sub χ j k m
      have hcoeff : rayPrimeCoeff χ j k (m + 1) =
          (rayTheta χ j k ((m + 1 : ℕ) : ℝ) - rayTheta χ j k (m : ℝ)) / (Real.log ((m + 1 : ℕ) : ℝ) : ℂ) := by
        rw [hstep, mul_div_cancel_right₀ _ hlog_ne]
      rw [hcoeff]
      ring
  have hth_bd : ∀ n : ℕ, M₀ ≤ n → n ≤ N₀ → ‖rayTheta χ j k (n : ℝ)‖ ≤ δ * X := by
    intro n hn1 hn2
    by_cases hnm : n = M₀
    · subst hnm
      have h1 := hX₁ Y hY_ge_X1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div,
        Complex.norm_real, Real.norm_of_nonneg hY_pos.le, div_lt_iff₀ hY_pos] at h1
      rw [← rayTheta_floor χ j k hY_pos.le]
      exact (le_of_lt h1).trans (mul_le_mul_of_nonneg_left hY_le_X hδ_pos.le)
    · have hn_gt_Y : Y ≤ (n : ℝ) := by
        have hlt : M₀ < n := by omega
        have h1 : Y < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one Y
        have h2 : (M₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      have hn_le_X : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn2) (Nat.floor_le hX_pos.le)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hY_pos hn_gt_Y
      have h1 := hX₁ (n : ℝ) (le_trans hY_ge_X1 hn_gt_Y)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div,
        Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_lt_iff₀ hn_pos] at h1
      exact (le_of_lt h1).trans (mul_le_mul_of_nonneg_left hn_le_X hδ_pos.le)
  have hlogM0_pos : 0 < Real.log (M₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M₀))
  have hlogN0_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  have hpart2 : ‖∑ n ∈ Finset.Ioc M₀ N₀, rayPrimeCoeff χ j k n‖ ≤ 3 * δ * X / Real.log (M₀ : ℝ) := by
    rw [habel_tail N₀ hM0_le_N0]
    have htri := norm_add_le
      (rayTheta χ j k (N₀ : ℝ) / (Real.log (N₀ : ℝ) : ℂ) - rayTheta χ j k (M₀ : ℝ) / (Real.log (M₀ : ℝ) : ℂ))
      (∑ n ∈ Finset.Ico M₀ N₀, rayTheta χ j k (n : ℝ) *
        ((1 : ℂ) / (Real.log (n : ℝ) : ℂ) - (1 : ℂ) / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)))
    have htri2 := norm_sub_le
      (rayTheta χ j k (N₀ : ℝ) / (Real.log (N₀ : ℝ) : ℂ))
      (rayTheta χ j k (M₀ : ℝ) / (Real.log (M₀ : ℝ) : ℂ))
    have htN : ‖rayTheta χ j k (N₀ : ℝ) / (Real.log (N₀ : ℝ) : ℂ)‖ ≤ δ * X / Real.log (M₀ : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlogN0_pos.le]
      calc ‖rayTheta χ j k (N₀ : ℝ)‖ / Real.log (N₀ : ℝ)
          ≤ (δ * X) / Real.log (N₀ : ℝ) := div_le_div_of_nonneg_right (hth_bd N₀ hM0_le_N0 le_rfl) hlogN0_pos.le
        _ ≤ (δ * X) / Real.log (M₀ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogM0_pos
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < M₀)) (by exact_mod_cast hM0_le_N0))
    have htM : ‖rayTheta χ j k (M₀ : ℝ) / (Real.log (M₀ : ℝ) : ℂ)‖ ≤ δ * X / Real.log (M₀ : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlogM0_pos.le]
      exact div_le_div_of_nonneg_right (hth_bd M₀ le_rfl hM0_le_N0) hlogM0_pos.le
    have hsum_bd : ‖∑ n ∈ Finset.Ico M₀ N₀, rayTheta χ j k (n : ℝ) *
          ((1 : ℂ) / (Real.log (n : ℝ) : ℂ) - (1 : ℂ) / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ))‖ ≤
        δ * X / Real.log (M₀ : ℝ) := by
      have h1 : ‖∑ n ∈ Finset.Ico M₀ N₀, rayTheta χ j k (n : ℝ) *
            ((1 : ℂ) / (Real.log (n : ℝ) : ℂ) - (1 : ℂ) / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ))‖ ≤
          ∑ n ∈ Finset.Ico M₀ N₀, (δ * X) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hnM : M₀ ≤ n := (Finset.mem_Ico.mp hn).1
        have hnN : n < N₀ := (Finset.mem_Ico.mp hn).2
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
        have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
          have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn_le' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          have hle := Real.log_le_log hn_pos' hn_le'
          have hinv := one_div_le_one_div_of_le hln hle
          linarith
        have hcast : ((1 : ℂ) / (Real.log (n : ℝ) : ℂ) - (1 : ℂ) / (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)) =
            ((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hth_bd n hnM hnN.le) hdiff_nn
      have htele_aux : ∀ K : ℕ, M₀ ≤ K →
          ∑ n ∈ Finset.Ico M₀ K, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
            1 / Real.log (M₀ : ℝ) - 1 / Real.log (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Finset.Ico M₀ (m + 1) = insert m (Finset.Ico M₀ m) := by
            ext k'; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih]; ring
      rw [← Finset.mul_sum, htele_aux N₀ hM0_le_N0] at h1
      have hle2 : (δ * X) * (1 / Real.log (M₀ : ℝ) - 1 / Real.log (N₀ : ℝ)) ≤
          (δ * X) * (1 / Real.log (M₀ : ℝ)) := by
        have : 0 ≤ 1 / Real.log (N₀ : ℝ) := by positivity
        nlinarith [mul_pos hδ_pos hX_pos]
      calc _ ≤ (δ * X) * (1 / Real.log (M₀ : ℝ)) := h1.trans hle2
        _ = δ * X / Real.log (M₀ : ℝ) := by ring
    have hsum3 : δ * X / Real.log (M₀ : ℝ) + δ * X / Real.log (M₀ : ℝ) + δ * X / Real.log (M₀ : ℝ) =
        3 * δ * X / Real.log (M₀ : ℝ) := by ring
    linarith
  -- Compare `Real.log (M₀ : ℝ)` with `Real.log X`: `M₀ ≥ Y - 1 ≥ Y / 2`, so `log M₀ ≥ (1/2) * log X`.
  have hlogM0_ge : Real.log X / 2 ≤ Real.log (M₀ : ℝ) := by
    have hM0_ge_half : Y / 2 ≤ (M₀ : ℝ) := by
      have h1 : Y - 1 < (M₀ : ℝ) := Nat.sub_one_lt_floor Y
      linarith
    have hlog_ge : Real.log (Y / 2) ≤ Real.log (M₀ : ℝ) :=
      Real.log_le_log (by positivity) hM0_ge_half
    rw [Real.log_div hY_pos.ne' (by norm_num), hlogY_eq] at hlog_ge
    have hlog2_le : Real.log 2 ≤ Real.log X / 4 := by
      have h1 : (2 : ℝ) ^ 4 ≤ X := by norm_num; linarith
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_pow] at h2
      push_cast at h2; linarith
    nlinarith
  -- Combine Part 1 and Part 2.
  have hpow_bd : X ^ (-δ) * Real.log X < ε / 12 := by
    have h1 := hX₂ X hX_geX2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hX_pos.le _) hlogX_pos.le)] at h1
    exact h1
  have hY_ratio : 6 * Y / (X / Real.log X) < ε / 2 := by
    have heq : 6 * Y / (X / Real.log X) = 6 * (X ^ (-δ) * Real.log X) := by
      dsimp only [Y]
      have hrp : X ^ (1 - δ) = X * X ^ (-δ) := by
        rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      rw [hrp]; field_simp [hX_pos.ne', hlogX_pos.ne']
    rw [heq]; linarith
  have hpart2_ratio : (3 * δ * X / Real.log (M₀ : ℝ)) / (X / Real.log X) ≤ ε / 2 := by
    have h1 : 3 * δ * X / Real.log (M₀ : ℝ) ≤ 6 * δ * X / Real.log X := by
      have hle : (3 * δ * X) / Real.log (M₀ : ℝ) ≤ (3 * δ * X) / (Real.log X / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogM0_ge
      have hrew : (3 * δ * X) / (Real.log X / 2) = 6 * δ * X / Real.log X := by ring
      linarith
    have h2 : (6 * δ * X / Real.log X) / (X / Real.log X) = 6 * δ := by
      field_simp [hX_pos.ne', hlogX_pos.ne']
    have h3 := div_le_div_of_nonneg_right h1 (div_nonneg hX_pos.le hlogX_pos.le)
    rw [h2] at h3
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div,
    Complex.norm_real, Real.norm_of_nonneg (div_nonneg hX_pos.le hlogX_pos.le)]
  have htot : ‖rayPi χ j k X‖ ≤ 6 * Y + 3 * δ * X / Real.log (M₀ : ℝ) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
  have hdiv_tot := div_le_div_of_nonneg_right htot (div_nonneg hX_pos.le hlogX_pos.le)
  rw [add_div] at hdiv_tot
  linarith

end

end HeathBrown2001
