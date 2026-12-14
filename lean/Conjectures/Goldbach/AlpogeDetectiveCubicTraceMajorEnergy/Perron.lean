import Conjectures.Goldbach.AlpogeDetectiveCubicTraceMajorEnergy.Arcs
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229

/-!
Adapted from alexivy, BorelCaratheodoryPerron.lean and Assembly.lean
in lean/Conjectures/Goldbach/AlpogeErhArtinCubicNormTwist229.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74f874a9df17a7f0a7f4c67391967b03e6c8456f
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0

The proof takes nonvanishing of both regularized functions as its analytic input.
It leaves q unrestricted throughout the contour shift and prime-power removal.
The holomorphic logarithm lemma, strip bounds for the individual functions,
Perron kernel estimates and arithmetic coefficient identities are reused directly.
-/

namespace CubicEnergy

open AlpogeCubic229
open scoped BigOperators Classical

noncomputable section

section PerronAnalytic
open scoped Topology
open Complex MeasureTheory Metric Set

theorem perron_twist_differentiable (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (hK : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.FK_hol q chi s ≠ 0)
    (hQ : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.Frat_hol q chi s ≠ 0) :
    DifferentiableOn ℂ (D_twist q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : DifferentiableOn ℂ (fun s => deriv (FK_hol q chi) s / FK_hol q chi s)
      {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    ((differentiableOn_FK_hol q chi).deriv hopen).div (differentiableOn_FK_hol q chi)
      (fun s hs => hK q chi hs)
  have h2 : DifferentiableOn ℂ (fun s => deriv (Frat_hol q chi) s / Frat_hol q chi s)
      {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    ((differentiableOn_Frat_hol q chi).deriv hopen).div (differentiableOn_Frat_hol q chi)
      (fun s hs => hQ q chi hs)
  exact h1.neg.add h2

/-- The log-derivative estimate on the strip is uniform in the conductor. -/
theorem perron_twist_strip_bound
    (hK : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.FK_hol q chi s ≠ 0)
    (hQ : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.Frat_hol q chi s ≠ 0) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
      (s : ℂ), (70 / 100 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖D_twist q chi s‖ ≤ C_D * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨CLK_ext, hCLK_ext_pos, hCLK_ext⟩ := norm_LK_ext_bound
  obtain ⟨CLK_star, hCLK_star_pos, hCLK_star⟩ := norm_LK_star_bound
  obtain ⟨CLr_ext, hCLr_ext_pos, hCLr_ext⟩ := norm_Lrat_ext_bound
  obtain ⟨CLr_star, hCLr_star_pos, hCLr_star⟩ := norm_Lrat_star_bound
  obtain ⟨cLowK, _, hcLowK_pos, _, hcLowK⟩ := norm_LSeries_aK_chi_re_two_bounds
  obtain ⟨cLowR, _, hcLowR_pos, _, hcLowR⟩ := norm_LSeries_aRat_chi_re_two_bounds
  let C0 : ℝ := max 2 (max (max CLK_ext CLK_star) (max CLr_ext CLr_star))
  have hC0_ge2 : 2 ≤ C0 := le_max_left _ _
  let Kbc : ℝ :=
    (200 * (262 * 4 + 263 * (4 + (|Real.log cLowK| + Real.pi) / Real.log 4))) +
    (200 * (262 * 4 + 263 * (4 + (|Real.log cLowR| + Real.pi) / Real.log 4)))
  have hKbc_pos : 0 < Kbc := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ (|Real.log cLowK| + Real.pi) / Real.log 4 := by positivity
    have h2 : 0 ≤ (|Real.log cLowR| + Real.pi) / Real.log 4 := by positivity
    dsimp [Kbc]; linarith
  let C_D : ℝ := Kbc * (Real.log C0 / Real.log 4 + 3)
  have hC_D_pos : 0 < C_D := by
    have : 0 ≤ Real.log C0 / Real.log 4 := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
    dsimp [C_D]; positivity
  refine ⟨C_D, hC_D_pos, fun q hq chi s hs1 hs2 => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  let B : ℝ := C0 * (q : ℝ) ^ 3
  have hB_ge2 : 2 ≤ B := by
    have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq1
    dsimp [B]; nlinarith
  -- Upper bounds on FK_hol and Frat_hol on 0.68 ≤ Re w ≤ 4
  have hFK_up : ∀ w : ℂ, (68 / 100 : ℝ) ≤ w.re → w.re ≤ 4 →
      ‖FK_hol q chi w‖ ≤ B * (|w.im| + 2) ^ 2 := by
    intro w hw1 hw2
    have h1 : 1 ≤ |w.im| + 2 := by linarith [abs_nonneg w.im]
    have hle_sq : |w.im| + 2 ≤ (|w.im| + 2) ^ 2 := by nlinarith
    unfold FK_hol
    split_ifs with h
    · have hbd := hCLK_star q chi w hw1 hw2
      have hC : CLK_star ≤ C0 := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hnn : 0 ≤ (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by positivity
      calc ‖LK_star q chi w‖ ≤ CLK_star * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by nlinarith
    · have hbd := hCLK_ext q chi h w hw1 hw2
      have hC : CLK_ext ≤ C0 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      calc ‖LK_ext q chi w‖ ≤ CLK_ext * (q : ℝ) ^ 3 * (|w.im| + 2) := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by
            nlinarith [mul_nonneg (by positivity : 0 ≤ CLK_ext) (by positivity : 0 ≤ (q : ℝ) ^ 3),
              mul_nonneg (by positivity : 0 ≤ (q : ℝ) ^ 3) (by positivity : 0 ≤ (|w.im| + 2) ^ 2)]
  have hFr_up : ∀ w : ℂ, (68 / 100 : ℝ) ≤ w.re → w.re ≤ 4 →
      ‖Frat_hol q chi w‖ ≤ B * (|w.im| + 2) ^ 2 := by
    intro w hw1 hw2
    have h1 : 1 ≤ |w.im| + 2 := by linarith [abs_nonneg w.im]
    have hle_sq : |w.im| + 2 ≤ (|w.im| + 2) ^ 2 := by nlinarith
    have hq_le : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg ((q : ℝ) - 1)]
    unfold Frat_hol
    split_ifs with h
    · have hbd := hCLr_star q chi w hw1 hw2
      have hC : CLr_star ≤ C0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖Lrat_star q chi w‖ ≤ CLr_star * (q : ℝ) * (|w.im| + 2) ^ 2 := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by
            have : CLr_star * (q : ℝ) ≤ C0 * (q : ℝ) ^ 3 := by nlinarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
    · have hbd := hCLr_ext q chi h w hw1 hw2
      have hC : CLr_ext ≤ C0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖Lrat_ext q chi w‖ ≤ CLr_ext * (q : ℝ) * (|w.im| + 2) := hbd
        _ ≤ C0 * (q : ℝ) ^ 3 * (|w.im| + 2) ^ 2 := by
            have : CLr_ext * (q : ℝ) ≤ C0 * (q : ℝ) ^ 3 := by nlinarith
            exact mul_le_mul this hle_sq (by positivity) (by positivity)
  -- Lower bounds at Re = 2
  have hnorm_1_it : ∀ t : ℝ, 1 ≤ ‖(2 + (t : ℂ) * Complex.I) - 1‖ := fun t => by
    have h1 : (1 : ℝ) ≤ |((2 + (t : ℂ) * Complex.I) - 1).re| := by simp; norm_num
    exact h1.trans (Complex.abs_re_le_norm _)
  have hFK_low : ∀ t : ℝ, cLowK ≤ ‖FK_hol q chi (2 + (t : ℂ) * Complex.I)‖ := fun t => by
    unfold FK_hol
    split_ifs with h
    · rw [LK_star_eq_mul_LSeries q chi (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re), norm_mul]
      calc cLowK = 1 * cLowK := (one_mul _).symm
        _ ≤ ‖(2 + (t : ℂ) * Complex.I) - 1‖ * ‖LSeries (aK_chi q chi) (2 + (t : ℂ) * Complex.I)‖ :=
            mul_le_mul (hnorm_1_it t) (hcLowK q chi t).1 hcLowK_pos.le (norm_nonneg _)
    · rw [LK_ext_eq_LSeries h (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re)]
      exact (hcLowK q chi t).1
  have hFr_low : ∀ t : ℝ, cLowR ≤ ‖Frat_hol q chi (2 + (t : ℂ) * Complex.I)‖ := fun t => by
    unfold Frat_hol
    split_ifs with h
    · rw [Lrat_star_eq_mul_LSeries q chi (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re), norm_mul]
      calc cLowR = 1 * cLowR := (one_mul _).symm
        _ ≤ ‖(2 + (t : ℂ) * Complex.I) - 1‖ * ‖LSeries (aRat_chi q chi) (2 + (t : ℂ) * Complex.I)‖ :=
            mul_le_mul (hnorm_1_it t) (hcLowR q chi t).1 hcLowR_pos.le (norm_nonneg _)
    · rw [Lrat_ext_eq_LSeries h (by simp : (1 : ℝ) < (2 + (t : ℂ) * Complex.I).re)]
      exact (hcLowR q chi t).1
  -- Apply Borel–Carathéodory to FK_hol and Frat_hol
  have hbK := norm_logDeriv_bound_on_strip hB_ge2 hcLowK_pos (differentiableOn_FK_hol q chi)
    (fun w hw => hK q chi hw) hFK_up hFK_low hs1 hs2
  have hbR := norm_logDeriv_bound_on_strip hB_ge2 hcLowR_pos (differentiableOn_Frat_hol q chi)
    (fun w hw => hQ q chi hw) hFr_up hFr_low hs1 hs2
  -- Relate log (B * (|s.im| + 2)) to log (2 * q * (|s.im| + 2))
  have hlog_cmp : Real.log (B * (|s.im| + 2)) ≤
      (Real.log C0 / Real.log 4 + 3) * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
    have h4_le : 4 ≤ 2 * (q : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
    have hlog4_le : Real.log 4 ≤ Real.log (2 * (q : ℝ) * (|s.im| + 2)) :=
      Real.log_le_log (by norm_num) h4_le
    have hlogC0_le : Real.log C0 ≤ (Real.log C0 / Real.log 4) * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog4_pos]
      exact mul_le_mul_of_nonneg_left hlog4_le (Real.log_nonneg (by linarith))
    have hprod_le : (q : ℝ) ^ 3 * (|s.im| + 2) ≤ (2 * (q : ℝ) * (|s.im| + 2)) ^ 3 := by
      have ht : 1 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      have ht3 : |s.im| + 2 ≤ (|s.im| + 2) ^ 3 := by nlinarith [sq_nonneg (|s.im| + 2)]
      have hq3 : 0 ≤ (q : ℝ) ^ 3 := by positivity
      have : (q : ℝ) ^ 3 * (|s.im| + 2) ≤ 8 * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 3 := by nlinarith
      linarith [show (2 * (q : ℝ) * (|s.im| + 2)) ^ 3 = 8 * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 3 by ring]
    have hlog_p : Real.log ((q : ℝ) ^ 3 * (|s.im| + 2)) ≤ 3 * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by
      have h := Real.log_le_log (by positivity) hprod_le
      rwa [Real.log_pow] at h
    have hsplit : Real.log (B * (|s.im| + 2)) = Real.log C0 + Real.log ((q : ℝ) ^ 3 * (|s.im| + 2)) := by
      dsimp [B]
      rw [mul_assoc, Real.log_mul (by linarith) (by positivity)]
    linarith
  calc ‖D_twist q chi s‖
      ≤ ‖-(deriv (FK_hol q chi) s / FK_hol q chi s)‖ + ‖deriv (Frat_hol q chi) s / Frat_hol q chi s‖ :=
        norm_add_le _ _
    _ = ‖deriv (FK_hol q chi) s / FK_hol q chi s‖ + ‖deriv (Frat_hol q chi) s / Frat_hol q chi s‖ := by
        rw [norm_neg]
    _ ≤ Kbc * Real.log (B * (|s.im| + 2)) := by dsimp [Kbc]; linarith
    _ ≤ Kbc * ((Real.log C0 / Real.log 4 + 3) * Real.log (2 * (q : ℝ) * (|s.im| + 2))) :=
        mul_le_mul_of_nonneg_left hlog_cmp hKbc_pos.le
    _ = C_D * Real.log (2 * (q : ℝ) * (|s.im| + 2)) := by dsimp [C_D]; ring

set_option maxHeartbeats 1600000 in
/-- Shift the Perron contour and control the tails at every nonzero modulus. -/
theorem perron_twist_sum_bound
    (hK : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.FK_hol q chi s ≠ 0)
    (hQ : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.Frat_hol q chi s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (X : ℕ),
      2 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 X, dCoeff q chi n‖ ≤
        C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
  obtain ⟨C_D, hC_D_pos, hD_bd⟩ := perron_twist_strip_bound hK hQ
  -- Choose a universal constant from C_D and two convergent series.
  have hS2 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(2 : ℝ)))) :=
    summable_rpow_neg_succ (by norm_num)
  have hS32 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_rpow_neg_succ (by norm_num)
  let Z2 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(2 : ℝ))
  let Z32 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ2_pos : 0 ≤ Z2 := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hZ32_pos : 0 ≤ Z32 := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  -- Constant C sufficiently large for all 4 contributions:
  -- 1. Left vertical at σ1 = 7/10: ≤ 20 * C_D * X^{3/4} * (log(2qX))^2
  -- 2. Top & bottom horizontals at ±T = ±X^{5/4}: ≤ 40 * C_D * X^{3/4} * log(2qX)
  -- 3. Perron tail sum for n ≤ 2X (near & far below): ≤ (200 * Z2 + 400) * X^{3/4} * (log(2qX))^3
  -- 4. Perron tail sum for n > 2X: ≤ 200 * Z32 * X^{3/4}
  let C : ℝ := 100 * C_D + 500 * Z2 + 500 * Z32 + 1000
  refine ⟨C, by dsimp [C]; positivity, fun q hq chi X hX2 => ?_⟩
  let X0 : ℝ := (X : ℝ) + 1 / 2
  let σ0 : ℝ := 2
  let σ1 : ℝ := 7 / 10
  let T : ℝ := Real.rpow (X : ℝ) (5 / 4)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hX0_pos : 0 < X0 := by dsimp [X0]; linarith
  have hX0_le : X0 ≤ 2 * (X : ℝ) := by dsimp [X0]; linarith
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hX_pos _
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by norm_num)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog2qX_ge1 : 1 ≤ Real.log (2 * (q : ℝ) * X) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (X : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (q : ℝ) * X) := Real.log_le_log (Real.exp_pos 1) h4
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * X) := by linarith
  have hX34_nn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg hX_pos.le _
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * X) :=
    Real.log_le_log hX_pos (by nlinarith)
  -- Helper: bound on coefficient |dCoeff q chi n| ≤ 4 * log n (for n ≥ 1)
  have hdCoeff_bd : ∀ n : ℕ, 1 ≤ n → ‖dCoeff q chi n‖ ≤ 4 * Real.log (n : ℝ) := by
    intro n hn
    unfold dCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hchi := norm_dirichletChar_le_one chi (n : ZMod q)
    have h1 : |cK n - ArithmeticFunction.vonMangoldt n| ≤ 4 * ArithmeticFunction.vonMangoldt n := by
      have hc0 := cK_nonneg n
      have hc3 := cK_le_three_vonMangoldt n
      have hv0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      rw [abs_le]; constructor <;> linarith
    have hv_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    calc |cK n - ArithmeticFunction.vonMangoldt n| * ‖chi (n : ZMod q)‖
        ≤ (4 * ArithmeticFunction.vonMangoldt n) * 1 :=
          mul_le_mul h1 hchi (norm_nonneg _) (by positivity)
      _ ≤ 4 * Real.log (n : ℝ) := by linarith
  -- Step 1: Interchange integral and L-series on Re s = 2!
  let I_main : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, D_twist q chi ((σ0 : ℂ) + (t : ℂ) * Complex.I) *
      ((X0 : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) / ((σ0 : ℂ) + (t : ℂ) * Complex.I)
  have hhasSum_I : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else dCoeff q chi n * perronIntegral (X0 / (n : ℝ)) σ0 T) I_main := by
    -- Apply intervalIntegral.hasSum_integral_of_dominated_convergence!
    let F : ℕ → ℝ → ℂ := fun n t =>
      if n = 0 then 0 else dCoeff q chi n * (((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
        ((σ0 : ℂ) + (t : ℂ) * Complex.I)
    let bnd : ℕ → ℝ → ℝ := fun n _ =>
      if n = 0 then 0 else 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / 2
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc (-T) T)) := by
      intro n
      by_cases hn : n = 0
      · subst hn; exact aestronglyMeasurable_const
      · have hpos : (0 : ℝ) < X0 / (n : ℝ) := div_pos hX0_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hcont : Continuous (F n) := by
          simp only [F, hn, ↓reduceIte]
          have h1 : Continuous (fun t : ℝ => ((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) :=
            (Differentiable.continuous (fun w => ((hasDerivAt_id w).const_cpow
              (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt)).comp
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          have h2 : Continuous (fun t : ℝ => (σ0 : ℂ) + (t : ℂ) * Complex.I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          exact (continuous_const.mul h1).div h2 fun t h0 => by
            have := congrArg Complex.re h0; simp [σ0] at this
        exact hcont.aestronglyMeasurable
    have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T → ‖F n t‖ ≤ bnd n t := by
      intro n
      refine ae_of_all _ fun t _ => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, bnd]
      · simp only [F, bnd, hn, ↓reduceIte, norm_div, norm_mul]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hpos : (0 : ℝ) < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
        rw [norm_ofReal_cpow_of_pos hpos]
        have hre : ((σ0 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp [σ0]
        rw [hre, Real.rpow_two]
        have hden : (2 : ℝ) ≤ ‖(σ0 : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((σ0 : ℂ) + (t : ℂ) * Complex.I)
          simpa [σ0] using this
        have hnum := mul_le_mul_of_nonneg_right (hdCoeff_bd n (Nat.pos_of_ne_zero hn)) (sq_nonneg (X0 / (n : ℝ)))
        exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hbnd_sum : Summable (fun n : ℕ => bnd n 0) := by
      have hdom : Summable (fun n : ℕ => (4 * X0 ^ 2) * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        hS32.mul_left _
      have hshift : Summable (fun n : ℕ => bnd (n + 1) 0) := by
        refine Summable.of_nonneg_of_le (fun n => by
          simp only [bnd, Nat.succ_ne_zero, ↓reduceIte]
          have : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
          positivity) (fun n => ?_) hdom
        simp only [bnd, Nat.succ_ne_zero, ↓reduceIte]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        -- log (n + 1) ≤ 2 * (n + 1)^(1/2)
        have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn1 (1 / 2))
          have h2 : Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log ((n : ℝ) + 1) :=
            Real.log_rpow hn1 (1 / 2)
          push_cast; linarith
        have hpow_eq : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hn1]; norm_num
        calc 4 * Real.log ((n + 1 : ℕ) : ℝ) * (X0 / ((n + 1 : ℕ) : ℝ)) ^ 2 / 2
            = 2 * X0 ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ 2) := by
                have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
                rw [hcast]; field_simp [hn1.ne']; ring
          _ ≤ 2 * X0 ^ 2 * ((2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le (by positivity)) (by positivity)
          _ = 4 * X0 ^ 2 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
          _ = (4 * X0 ^ 2) * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hpow_eq]
      exact (summable_nat_add_iff 1).mp hshift
    have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T →
        HasSum (fun n => F n t)
          (D_twist q chi ((σ0 : ℂ) + (t : ℂ) * Complex.I) *
            ((X0 : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) / ((σ0 : ℂ) + (t : ℂ) * Complex.I)) := by
      refine ae_of_all _ fun t _ => ?_
      set s : ℂ := (σ0 : ℂ) + (t : ℂ) * Complex.I
      have hs1 : 1 < s.re := by simp [s, σ0]
      rw [D_twist_eq_LSeries q chi hs1]
      have hhs := (LSeriesSummable_dCoeff q chi hs1).hasSum
      have hmul := (hhs.mul_right ((X0 : ℂ) ^ s)).div_const s
      refine hmul.congr_fun fun n => ?_
      cases n with
      | zero => simp [F, LSeries.term]
      | succ k =>
        simp only [F, LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hcp_div : (((X0 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s) =
            ((X0 : ℂ) ^ s) / (((k + 1 : ℕ) : ℂ) ^ s) := by
          rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hX0_pos.le hk_pos.le,
            Complex.ofReal_natCast]
        rw [hcp_div]; ring
    have hdom_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
      bnd hF_meas hF_bd (ae_of_all _ fun _ _ => hbnd_sum)
      (intervalIntegrable_const (c := ∑' n : ℕ, bnd n 0)) hlim
    have hsc := hdom_sum.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    refine hsc.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte, perronIntegral]
      rw [show (fun t : ℝ => dCoeff q chi n * (((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ0 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => dCoeff q chi n * ((((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ0 : ℂ) + (t : ℂ) * Complex.I)) by ext t; ring,
        intervalIntegral.integral_const_mul]
      ring
  -- Step 2: Bound ‖I_main‖ via rectangle shift from σ0 = 2 to σ1 = 7/10!
  have hI_main_bd : ‖I_main‖ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
    let g : ℂ → ℂ := fun s => D_twist q chi s * ((X0 : ℂ) ^ s) / s
    have hg_diff : DifferentiableOn ℂ g (Set.uIcc σ1 σ0 ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      have hs_re : σ1 ≤ s.re := by
        have := hs.1; rw [Set.uIcc_of_le (by dsimp [σ1, σ0]; norm_num)] at this; exact this.1
      have hs_gt : (2 / 3 : ℝ) < s.re := by dsimp [σ1] at hs_re; linarith
      have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_gt; simp at hs_gt; linarith
      have h1 : DifferentiableAt ℂ (D_twist q chi) s :=
        (perron_twist_differentiable q chi hK hQ).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_gt)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (X0 : ℂ) ^ w) s :=
        ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX0_pos.ne'))).differentiableAt
      exact ((h1.mul h2).div differentiableAt_id hs_ne0).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ0 : ℂ) + (T : ℂ) * Complex.I) (by
        have hz : ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re = σ1 := by simp
        have hw : ((σ0 : ℂ) + (T : ℂ) * Complex.I).re = σ0 := by simp
        have hzi : ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
        have hwi : ((σ0 : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
        rw [hz, hw, hzi, hwi]; exact hg_diff)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, smul_eq_mul] at hrect
    have hI_eq : Complex.I * (∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hrect
    -- Log bound on 2 * q * (T + 2) ≤ (2 * q * X)^4:
    have hlog_T : Real.log (2 * (q : ℝ) * (T + 2)) ≤ 4 * Real.log (2 * (q : ℝ) * X) := by
      have hT_le_X2 : T ≤ (X : ℝ) ^ 2 := by
        calc T = (X : ℝ) ^ (5 / 4 : ℝ) := rfl
          _ ≤ (X : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (X : ℝ) ^ 2 := Real.rpow_two (X : ℝ)
      have hprod_le : 2 * (q : ℝ) * (T + 2) ≤ (2 * (q : ℝ) * (X : ℝ)) ^ 4 := by
        have hT2 : T + 2 ≤ 2 * (X : ℝ) ^ 2 := by nlinarith
        have hq4 : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
          calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (q : ℝ) ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
        have hX4 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 4 := by
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
        have : 2 * (q : ℝ) * (2 * (X : ℝ) ^ 2) ≤ 16 * (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := by
          calc 2 * (q : ℝ) * (2 * (X : ℝ) ^ 2) = 4 * ((q : ℝ) * (X : ℝ) ^ 2) := by ring
            _ ≤ 16 * ((q : ℝ) ^ 4 * (X : ℝ) ^ 4) := by
                have hmul := mul_le_mul hq4 hX4 (by positivity) (by positivity)
                have hnn : 0 ≤ (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := by positivity
                linarith
            _ = 16 * (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := by ring
        calc 2 * (q : ℝ) * (T + 2) ≤ 2 * (q : ℝ) * (2 * (X : ℝ) ^ 2) := by nlinarith
          _ ≤ 16 * (q : ℝ) ^ 4 * (X : ℝ) ^ 4 := this
          _ = (2 * (q : ℝ) * (X : ℝ)) ^ 4 := by ring
      have h := Real.log_le_log (by positivity) hprod_le
      rwa [Real.log_pow] at h
    -- Bound left vertical integral at σ1 = 7/10
    have hX0_70 : X0 ^ σ1 ≤ 2 * Real.rpow (X : ℝ) (3 / 4) := by
      have h1 : X0 ^ (7 / 10 : ℝ) ≤ (2 * (X : ℝ)) ^ (7 / 10 : ℝ) :=
        Real.rpow_le_rpow hX0_pos.le hX0_le (by norm_num)
      have h2 : (2 * (X : ℝ)) ^ (7 / 10 : ℝ) = (2 : ℝ) ^ (7 / 10 : ℝ) * (X : ℝ) ^ (7 / 10 : ℝ) :=
        Real.mul_rpow (by norm_num) hX_pos.le
      have h2_le : (2 : ℝ) ^ (7 / 10 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (7 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hX_le : (X : ℝ) ^ (7 / 10 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      dsimp [σ1]; nlinarith [Real.rpow_nonneg hX_pos.le (7 / 10 : ℝ)]
    have hleft : ‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        120 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      have hbd : ∀ t ∈ Set.Ioc (-T) T,
          ‖g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) * (3 / (1 + |t|)) := by
        intro t ht
        have ht_le : |t| ≤ T := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        dsimp [g]
        rw [norm_div, norm_mul, norm_ofReal_cpow_of_pos hX0_pos]
        have hre : ((σ1 : ℂ) + (t : ℂ) * Complex.I).re = σ1 := by simp
        have him : ((σ1 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [hre]
        have hD := hD_bd q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; dsimp [σ1]; norm_num)
          (by rw [hre]; dsimp [σ1]; norm_num)
        rw [him] at hD
        have hlog_t : Real.log (2 * (q : ℝ) * (|t| + 2)) ≤ 4 * Real.log (2 * (q : ℝ) * X) :=
          (Real.log_le_log (by positivity) (by nlinarith)).trans hlog_T
        have hD' : ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C_D * (4 * Real.log (2 * (q : ℝ) * X)) := hD.trans (mul_le_mul_of_nonneg_left hlog_t hC_D_pos.le)
        have hden : (1 + |t|) / 3 ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
          have h1 : σ1 ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm ((σ1 : ℂ) + (t : ℂ) * Complex.I)
            rw [hre, abs_of_pos (by dsimp [σ1]; norm_num)] at this
            exact this
          have h2 : |t| ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((σ1 : ℂ) + (t : ℂ) * Complex.I)
            simpa using this
          have h3 : 1 + |t| ≤ 3 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
            calc 1 + |t| ≤ 2 * σ1 + |t| := by dsimp [σ1]; linarith
              _ ≤ 2 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ + ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
                  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
              _ = 3 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by ring
          linarith [h3]
        have hnum : ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 ≤
            C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4)) :=
          mul_le_mul hD' hX0_70 (Real.rpow_nonneg hX0_pos.le _) (by positivity)
        have hdiv : ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 / ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ ≤
            (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) / ((1 + |t|) / 3) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        calc ‖D_twist q chi ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 / ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖
            ≤ (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) / ((1 + |t|) / 3) := hdiv
          _ = (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) * (3 / (1 + |t|)) := by
              rw [div_div_eq_mul_div, mul_div_assoc]
      have hint_inv : IntervalIntegrable (fun t : ℝ => (C_D * (4 * Real.log (2 * (q : ℝ) * X)) *
          (2 * Real.rpow (X : ℝ) (3 / 4))) * (3 / (1 + |t|))) volume (-T) T :=
        (continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs)
          fun t => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)))).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T) (ae_of_all _ hbd) hint_inv
      rw [intervalIntegral.integral_const_mul] at h1
      -- Compute ∫_{-T}^T 3 / (1 + |t|) dt = 6 * log (1 + T) ≤ 15 * log (2 * q * X)
      have hint_2 : (∫ t in (-T)..T, 3 / (1 + |t|)) = 6 * Real.log (1 + T) := by
        have hcont : Continuous (fun t : ℝ => 3 / (1 + |t|)) :=
          continuous_const.div (continuous_const.add continuous_abs)
            fun t => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
        have hpos_int : (∫ t in (0 : ℝ)..T, 3 / (1 + |t|)) = 3 * Real.log (1 + T) := by
          have heq : Set.EqOn (fun t : ℝ => 3 / (1 + |t|)) (fun t : ℝ => 3 / (1 + t)) (Set.uIcc 0 T) := by
            intro t ht; rw [Set.uIcc_of_le hT_pos.le] at ht; simp [abs_of_nonneg ht.1]
          rw [intervalIntegral.integral_congr heq]
          have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun u : ℝ => 3 * Real.log (1 + u)) (3 / (1 + t)) t := by
            intro t ht
            rw [Set.uIcc_of_le hT_pos.le] at ht
            have h := (((hasDerivAt_id t).const_add 1).log (by linarith [ht.1] : 1 + t ≠ 0)).const_mul 3
            simpa [div_eq_mul_inv] using h
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
            ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
              fun t ht => by
                rw [Set.uIcc_of_le hT_pos.le] at ht
                change (1 : ℝ) + t ≠ 0
                linarith [ht.1]).intervalIntegrable)
          rw [hftc]; simp
        have hneg_int : (∫ t in (-T)..0, 3 / (1 + |t|)) = 3 * Real.log (1 + T) := by
          have hsym := intervalIntegral.integral_comp_neg (f := fun t : ℝ => 3 / (1 + |t|)) (a := -T) (b := 0)
          simp only [neg_neg, neg_zero, abs_neg] at hsym
          rw [hsym, hpos_int]
        rw [hneg_int, hpos_int]; ring
      rw [hint_2] at h1
      have hlog1T : Real.log (1 + T) ≤ (5 / 2 : ℝ) * Real.log (2 * (q : ℝ) * X) := by
        have h1T : 1 + T ≤ (2 * (q : ℝ) * (X : ℝ)) ^ (5 / 2 : ℝ) := by
          have h1 : 1 + T ≤ 2 * T := by linarith
          have h2 : 2 * T = 2 * (X : ℝ) ^ (5 / 4 : ℝ) := rfl
          have h3 : 2 * (X : ℝ) ^ (5 / 4 : ℝ) ≤ (2 * (X : ℝ)) ^ (5 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hX_pos.le]
            have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                _ ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hXa : (X : ℝ) ^ (5 / 4 : ℝ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            exact mul_le_mul h2a hXa (Real.rpow_nonneg hX_pos.le _) (by positivity)
          have h4 : (2 * (X : ℝ)) ^ (5 / 2 : ℝ) ≤ (2 * (q : ℝ) * (X : ℝ)) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
          linarith
        have h := Real.log_le_log (by positivity) h1T
        rwa [Real.log_rpow (by positivity)] at h
      calc _ ≤ (C_D * (4 * Real.log (2 * (q : ℝ) * X)) * (2 * Real.rpow (X : ℝ) (3 / 4))) *
              (6 * ((5 / 2 : ℝ) * Real.log (2 * (q : ℝ) * X))) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = 120 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by ring
    -- Bound horizontal integrals at ±i T on [σ1, σ0]
    have hhoriz_g : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ x in σ1..σ0, g ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
          30 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
      intro sgn hsgn
      have hbd : ∀ x ∈ Set.uIoc σ1 σ0,
          ‖g ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
            (C_D * (4 * Real.log (2 * (q : ℝ) * X))) * (4 * (X : ℝ) ^ 2) / T := by
        intro x hx
        rw [Set.uIoc_of_le (by dsimp [σ1, σ0]; norm_num)] at hx
        dsimp [g]
        rw [norm_div, norm_mul, norm_ofReal_cpow_of_pos hX0_pos]
        have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
        have him : ((x : ℂ) + (sgn : ℂ) * Complex.I).im = sgn := by simp
        rw [hre]
        have hD := hD_bd q chi ((x : ℂ) + (sgn : ℂ) * Complex.I)
          (by rw [hre]; dsimp [σ1] at hx; linarith [hx.1]) (by rw [hre]; dsimp [σ0] at hx; exact hx.2)
        rw [him, hsgn] at hD
        have hD' : ‖D_twist q chi ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
            C_D * (4 * Real.log (2 * (q : ℝ) * X)) := hD.trans (mul_le_mul_of_nonneg_left hlog_T hC_D_pos.le)
        have hX0x : X0 ^ x ≤ 4 * (X : ℝ) ^ 2 := by
          calc X0 ^ x ≤ X0 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by dsimp [X0]; linarith) hx.2
            _ = X0 ^ 2 := Real.rpow_two X0
            _ ≤ (2 * (X : ℝ)) ^ 2 := by nlinarith
            _ = 4 * (X : ℝ) ^ 2 := by ring
        have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
          simpa [hsgn] using this
        exact div_le_div₀ (by positivity) (mul_le_mul hD' hX0x (Real.rpow_nonneg hX0_pos.le _) (by positivity)) hT_pos hden
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |σ0 - σ1| = 13 / 10 := by dsimp [σ0, σ1]; norm_num
      rw [hlen] at h1
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]
        norm_num
      calc _ ≤ (C_D * (4 * Real.log (2 * (q : ℝ) * X))) * (4 * (X : ℝ) ^ 2) / T * (13 / 10) := h1
        _ = (208 / 10 : ℝ) * C_D * ((X : ℝ) ^ 2 / T) * Real.log (2 * (q : ℝ) * X) := by ring
        _ = (208 / 10 : ℝ) * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by rw [hX2_div_T]
        _ ≤ 30 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
            have hnn : 0 ≤ C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by positivity
            linarith
    -- Combine left + top + bottom and divide by 2π ≥ 3!
    have hnorm_I : ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        180 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      have h1 : ‖Complex.I * (∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I))‖ =
          ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
      rw [← h1, hI_eq]
      have hlog_sq : Real.log (2 * (q : ℝ) * X) ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      have htop := (hhoriz_g T (abs_of_pos hT_pos)).trans
        (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
      have hbot := (hhoriz_g (-T) (by rw [abs_neg, abs_of_pos hT_pos])).trans
        (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
      calc ‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
              (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
              (∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
          ≤ ‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
              (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ (‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I))‖ +
              ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
              exact add_le_add (norm_add_le _ _) le_rfl
        _ = (‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ +
              ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
              rw [norm_mul, norm_I, one_mul]
        _ ≤ _ := by linarith
    dsimp [I_main]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2pi_ge : (3 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (3 : ℝ)⁻¹ * (180 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2) :=
          mul_le_mul (inv_anti₀ (by norm_num) h2pi_ge) hnorm_I (norm_nonneg _) (by positivity)
      _ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
          have hnn : 0 ≤ C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by positivity
          linarith
  -- Step 3: Subtract ∑_{n ∈ Icc 1 X} dCoeff q chi n from I_main and bound the Perron error series!
  let errTerm : ℕ → ℂ := fun n =>
    if n = 0 then 0
    else if n ≤ X then dCoeff q chi n * (perronIntegral (X0 / (n : ℝ)) σ0 T - 1)
    else dCoeff q chi n * perronIntegral (X0 / (n : ℝ)) σ0 T
  have hhasSum_err : HasSum errTerm (I_main - ∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) := by
    have hfin : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0)
        (∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) := by
      have h : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0)
          (∑ n ∈ Finset.Icc 1 X, if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0) :=
        hasSum_sum_of_ne_finset_zero (s := Finset.Icc 1 X) (fun n hn => by simp [hn])
      have hsum_eq : (∑ n ∈ Finset.Icc 1 X, if n ∈ Finset.Icc 1 X then dCoeff q chi n else 0) =
          ∑ n ∈ Finset.Icc 1 X, dCoeff q chi n :=
        Finset.sum_congr rfl fun n hn => by simp [hn]
      rwa [hsum_eq] at h
    refine (hhasSum_I.sub hfin).congr_fun fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [errTerm]
    · by_cases hle : n ≤ X
      · have hmem : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩
        simp only [errTerm, hn0, hle, hmem, ↓reduceIte]; ring
      · have hnot : n ∉ Finset.Icc 1 X := fun h => hle (Finset.mem_Icc.mp h).2
        simp only [errTerm, hn0, hle, hnot, ↓reduceIte, sub_zero]
  -- Pointwise norm bound on errTerm n for every n ≥ 1!
  have herr_pt : ∀ n : ℕ, 1 ≤ n →
      ‖errTerm n‖ ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hy_pos : 0 < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
    by_cases hle : n ≤ X
    · have hy1 : 1 < X0 / (n : ℝ) := by
        rw [one_lt_div hn_pos]; dsimp [X0]
        have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
        linarith
      have hlog_pos : 0 < Real.log (X0 / (n : ℝ)) := Real.log_pos hy1
      simp only [errTerm, hn0, hle, ↓reduceIte, norm_mul]
      have h1 := hdCoeff_bd n hn
      have h2 := norm_perronIntegral_gt_one hy1 (show (0 : ℝ) < σ0 by dsimp [σ0]; norm_num) hT_pos
      have hpow2 : (X0 / (n : ℝ)) ^ σ0 = (X0 / (n : ℝ)) ^ 2 := Real.rpow_two _
      rw [hpow2] at h2
      rw [abs_of_pos hlog_pos]
      calc _ ≤ (4 * Real.log (n : ℝ)) * ((X0 / (n : ℝ)) ^ 2 / (Real.pi * T * Real.log (X0 / (n : ℝ)))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        _ = _ := by ring
    · have hy1 : X0 / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]; dsimp [X0]
        have : (X : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show X + 1 ≤ n by omega)
        linarith
      simp only [errTerm, hn0, hle, ↓reduceIte, norm_mul]
      have h1 := hdCoeff_bd n hn
      have h2 := norm_perronIntegral_lt_one hy_pos hy1 (show (0 : ℝ) < σ0 by dsimp [σ0]; norm_num) hT_pos
      have hpow2 : (X0 / (n : ℝ)) ^ σ0 = (X0 / (n : ℝ)) ^ 2 := Real.rpow_two _
      rw [hpow2] at h2
      calc _ ≤ (4 * Real.log (n : ℝ)) * ((X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        _ = _ := by ring
  -- Split errTerm into: (A) n ∈ [1, 2X] and (B) n > 2X!
  have hpartA : ‖∑ n ∈ Finset.range (2 * X + 1), errTerm n‖ ≤
      (200 * Z2 + 700) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
    -- Split each n ∈ [1, 2X] into n ≤ X/2 (where |log(X0/n)| ≥ log 2 ≥ 1/2)
    -- and X/2 < n ≤ 2X (where (X0/n)^2 ≤ 9 and |log(X0/n)| ≥ |X0 - n| / (2 X0))!
    have hterm_le : ∀ n ∈ Finset.range (2 * X + 1),
        ‖errTerm n‖ ≤
          (if n = 0 then 0 else if 2 * n ≤ X then
            (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))
          else
            (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * (|X0 - (n : ℝ)|⁻¹)) := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [errTerm]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_le : n ≤ 2 * X := by have := Finset.mem_range.mp hn; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlogn : Real.log (n : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) * X) := by
        have h1 : (n : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) := by
          have : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn_le
          nlinarith
        calc Real.log (n : ℝ) ≤ Real.log (2 * (q : ℝ) * X) := Real.log_le_log hn_pos h1
          _ ≤ 2 * Real.log (2 * (q : ℝ) * X) := by linarith
      have hpt := herr_pt n hn1
      simp only [hn0, ↓reduceIte]
      split_ifs with hsmall
      · -- Case 2 * n ≤ X: X0 / n ≥ 2, so |log(X0/n)| ≥ log 2 ≥ 1/2!
        have hratio : 2 ≤ X0 / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; dsimp [X0]
          have : 2 * (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsmall
          linarith
        have hlog_ge : (1 / 2 : ℝ) ≤ |Real.log (X0 / (n : ℝ))| := by
          rw [abs_of_pos (Real.log_pos (by linarith))]
          have h1 : Real.log 2 ≤ Real.log (X0 / (n : ℝ)) := Real.log_le_log (by norm_num) hratio
          linarith [Real.log_two_gt_d9]
        have hden : (3 / 2 : ℝ) * T ≤ Real.pi * T * |Real.log (X0 / (n : ℝ))| := by
          calc (3 / 2 : ℝ) * T = (3 * T) * (1 / 2) := by ring
            _ ≤ (Real.pi * T) * |Real.log (X0 / (n : ℝ))| :=
              mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hT_pos.le)
                hlog_ge (by norm_num) (by positivity)
        have hX02 : X0 ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by nlinarith
        have hpow_eq : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
        rw [hpow_eq]
        calc ‖errTerm n‖
            ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := hpt
          _ ≤ (4 * (2 * Real.log (2 * (q : ℝ) * X)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2)) / ((3 / 2 : ℝ) * T) := by
              have hnum : 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 ≤
                  4 * (2 * Real.log (2 * (q : ℝ) * X)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
                rw [div_pow]
                exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hX02 (by positivity))
                  (by positivity) (by positivity)
              exact div_le_div₀ (by positivity) hnum (by positivity) hden
          _ ≤ (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv (4 * (X : ℝ) ^ 2)]
              have hnn : 0 ≤ (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) * ((n : ℝ) ^ 2)⁻¹ / T := by positivity
              have heq : (4 * (2 * Real.log (2 * (q : ℝ) * X)) * (4 * (X : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹)) /
                  ((3 / 2 : ℝ) * T) =
                  (64 / 3 : ℝ) * ((X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) * ((n : ℝ) ^ 2)⁻¹ / T) := by ring
              have heq2 : (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ 2)⁻¹ =
                  32 * ((X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) * ((n : ℝ) ^ 2)⁻¹ / T) := by ring
              rw [heq, heq2]; linarith
      · -- Case X < 2 * n and n ≤ 2 * X: X0/n ≤ 5 and |log(X0/n)| ≥ |X0 - n| / (2 * X + 1)!
        have hX_lt : (X : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : X < 2 * n)
        have hratio_le : X0 / (n : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hn_pos]; dsimp [X0]; linarith
        have hlog_lb : |X0 - (n : ℝ)| / (2 * (X : ℝ)) ≤ |Real.log (X0 / (n : ℝ))| := by
          have hdiff_ne : X0 ≠ (n : ℝ) := by
            intro heq; dsimp [X0] at heq
            have h2 : (2 * X + 1 : ℕ) = 2 * n := by
              have : (2 * (X : ℝ) + 1) = 2 * (n : ℝ) := by linarith
              exact_mod_cast this
            omega
          by_cases hgt : (n : ℝ) < X0
          · have hy1 : 1 < X0 / (n : ℝ) := (one_lt_div hn_pos).mpr hgt
            rw [abs_of_pos (Real.log_pos hy1), abs_of_pos (by linarith)]
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hX0_pos hn_pos)
            rw [inv_div] at h1
            have h2 : 1 - (n : ℝ) / X0 = (X0 - (n : ℝ)) / X0 := by field_simp [hX0_pos.ne']
            rw [h2] at h1
            exact (div_le_div_of_nonneg_left (by linarith) hX0_pos hX0_le).trans h1
          · have hlt : X0 < (n : ℝ) := lt_of_le_of_ne (not_lt.mp hgt) hdiff_ne
            have hy1 : X0 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
            rw [abs_of_neg (Real.log_neg (div_pos hX0_pos hn_pos) hy1), abs_of_neg (by linarith)]
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hX0_pos)
            rw [Real.log_div hn_pos.ne' hX0_pos.ne', inv_div] at h1
            have hlog_eq : -Real.log (X0 / (n : ℝ)) = Real.log (n : ℝ) - Real.log X0 := by
              rw [Real.log_div hX0_pos.ne' hn_pos.ne']; ring
            rw [hlog_eq]
            have h2 : 1 - X0 / (n : ℝ) = ((n : ℝ) - X0) / (n : ℝ) := by field_simp [hn_pos.ne']
            rw [h2] at h1
            have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn_le
            have hneg_eq : -(X0 - (n : ℝ)) = (n : ℝ) - X0 := by ring
            rw [hneg_eq]
            exact (div_le_div_of_nonneg_left (by linarith) hn_pos hn_le_2X).trans h1
        have hden_pos : 0 < Real.pi * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ))) := by
          have habs_pos : 0 < |X0 - (n : ℝ)| := abs_pos.mpr (by
            intro heq; dsimp [X0] at heq
            have h2 : (2 * X + 1 : ℕ) = 2 * n := by
              have : (2 * (X : ℝ) + 1) = 2 * (n : ℝ) := by linarith
              exact_mod_cast this
            omega)
          positivity
        have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
        have hnum : 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 ≤
            4 * (2 * Real.log (2 * (q : ℝ) * X)) * 9 := by
          have hsq : (X0 / (n : ℝ)) ^ 2 ≤ 9 :=
            (pow_le_pow_left₀ (div_nonneg hX0_pos.le hn_pos.le) hratio_le 2).trans (by norm_num)
          exact mul_le_mul (by linarith) hsq (by positivity) (by positivity)
        have hden : 3 * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ))) ≤
            Real.pi * T * |Real.log (X0 / (n : ℝ))| := by
          calc _ ≤ Real.pi * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi3 hT_pos.le) (by positivity)
            _ ≤ Real.pi * T * |Real.log (X0 / (n : ℝ))| :=
                mul_le_mul_of_nonneg_left hlog_lb (by positivity)
        calc ‖errTerm n‖
            ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := hpt
          _ ≤ (4 * (2 * Real.log (2 * (q : ℝ) * X)) * 9) / (3 * T * (|X0 - (n : ℝ)| / (2 * (X : ℝ)))) :=
              div_le_div₀ (by positivity) hnum (by
                have habs_pos : 0 < |X0 - (n : ℝ)| := abs_pos.mpr (by
                  intro heq; dsimp [X0] at heq
                  have h2 : (2 * X + 1 : ℕ) = 2 * n := by
                    have : (2 * (X : ℝ) + 1) = 2 * (n : ℝ) := by linarith
                    exact_mod_cast this
                  omega)
                positivity) hden
          _ = (48 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ := by
              field_simp [hT_pos.ne', hX_pos.ne']; ring
          _ ≤ (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ := by
              have hnn : 0 ≤ (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T * |X0 - (n : ℝ)|⁻¹ := by positivity
              have heq1 : (48 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ =
                  48 * ((X : ℝ) * Real.log (2 * (q : ℝ) * X) / T * |X0 - (n : ℝ)|⁻¹) := by ring
              have heq2 : (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹ =
                  160 * ((X : ℝ) * Real.log (2 * (q : ℝ) * X) / T * |X0 - (n : ℝ)|⁻¹) := by ring
              rw [heq1, heq2]; linarith
    -- Sum over n ∈ Finset.range (2 * X + 1)
    have hsum_norm := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    -- Bound sum of first branch (2*n ≤ X) by 32 * Z2 * X^{3/4} * log(2qX)
    -- Bound sum of second branch (|X0 - n|⁻¹ for 1 ≤ n ≤ 2X) by 160 * X * log / T * (2 * ∑_{k < 2X} 1/(k + 1/2))
    have hsum_A1 : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
        (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))) ≤
        32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
      rw [← Finset.mul_sum]
      have hsub_le : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
          ((n : ℝ) ^ (-(2 : ℝ)))) ≤ Z2 := by
        let S' := ((Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X)).image (fun n => n - 1)
        have hsum_eq : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
            ((n : ℝ) ^ (-(2 : ℝ)))) = ∑ k ∈ S', ((k + 1 : ℝ) ^ (-(2 : ℝ))) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; exact Finset.mem_image_of_mem _ hn
          · intro a ha b hb hab
            have ha0 := (Finset.mem_filter.mp ha).2.1
            have hb0 := (Finset.mem_filter.mp hb).2.1
            omega
          · intro k hk
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            exact ⟨n, hn, rfl⟩
          · intro n hn
            have hn0 := (Finset.mem_filter.mp hn).2.1
            have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              have : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
              exact_mod_cast this
            rw [this]
        rw [hsum_eq]
        exact hS2.sum_le_tsum S' (fun _ _ => Real.rpow_nonneg (by positivity) _)
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]; rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      calc (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * _
          ≤ (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * Z2 :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 32 * Z2 * ((X : ℝ) ^ 2 / T) * Real.log (2 * (q : ℝ) * X) := by ring
        _ = 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by rw [hX2_div_T]
    have hsum_A2 : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
        (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹) ≤
        700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      rw [← Finset.mul_sum]
      have hterm_2 : ∀ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
          |X0 - (n : ℝ)|⁻¹ ≤ 2 := by
        intro n _
        have hhalf : (1 / 2 : ℝ) ≤ |X0 - (n : ℝ)| := by
          dsimp [X0]
          by_cases hle : n ≤ X
          · have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
            rw [abs_of_pos (by linarith)]; linarith
          · have : (X : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show X + 1 ≤ n by omega)
            rw [abs_of_neg (by linarith)]; linarith
        calc |X0 - (n : ℝ)|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
          _ = 2 := by norm_num
      have hsum_le : (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
          |X0 - (n : ℝ)|⁻¹) ≤ 4 * (X : ℝ) := by
        have hcard : ((Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X)).card ≤ 2 * X := by
          have hsub : (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X) ⊆ Finset.Icc 1 (2 * X) := by
            intro n hn
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
            have h2 := (Finset.mem_filter.mp hn).2.1
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h2, by omega⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        calc _ ≤ ∑ _n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X), (2 : ℝ) :=
              Finset.sum_le_sum hterm_2
          _ = (((Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X)).card : ℝ) * 2 := by simp
          _ ≤ (2 * (X : ℝ)) * 2 := by exact_mod_cast Nat.mul_le_mul_right 2 hcard
          _ = 4 * (X : ℝ) := by ring
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]; rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      have hlog_sq : Real.log (2 * (q : ℝ) * X) ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      calc (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * _
          ≤ (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * (4 * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 640 * ((X : ℝ) ^ 2 / T) * Real.log (2 * (q : ℝ) * X) := by ring
        _ = 640 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by rw [hX2_div_T]
        _ ≤ 700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
            have hnn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg hX_pos.le _
            nlinarith
    -- Combine A1 and A2
    have hsplit_sum : (∑ n ∈ Finset.range (2 * X + 1),
        (if n = 0 then (0 : ℝ) else if 2 * n ≤ X then
          (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))
        else
          (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹)) =
        (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ 2 * n ≤ X),
          (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))) +
        (∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X),
          (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * X + 1)) (fun n => n ≠ 0 ∧ 2 * n ≤ X)]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hn).2
        simp [h1, h2]
      · rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => n = 0)]
        have hz : (∑ n ∈ ((Finset.range (2 * X + 1)).filter (fun n => ¬ (n ≠ 0 ∧ 2 * n ≤ X))).filter (fun n => n = 0),
            (if n = 0 then (0 : ℝ) else if 2 * n ≤ X then
              (32 * (X : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * X) / T) * ((n : ℝ) ^ (-(2 : ℝ)))
            else
              (160 * (X : ℝ) * Real.log (2 * (q : ℝ) * X) / T) * |X0 - (n : ℝ)|⁻¹)) = 0 :=
          Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_filter.mp hn).2]
        rw [hz, zero_add]
        have hfeq : ((Finset.range (2 * X + 1)).filter (fun n => ¬ (n ≠ 0 ∧ 2 * n ≤ X))).filter (fun n => ¬ n = 0) =
            (Finset.range (2 * X + 1)).filter (fun n => n ≠ 0 ∧ ¬ 2 * n ≤ X) := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hfeq]
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hn).2
        simp [h1, h2]
    rw [hsplit_sum] at hsum_norm
    have hlog1 : Real.log (2 * (q : ℝ) * X) ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by
      have : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      nlinarith
    have hlog2 : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by nlinarith
    calc ‖∑ n ∈ Finset.range (2 * X + 1), errTerm n‖
        ≤ 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) +
          700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by linarith
      _ ≤ 200 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
          700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
            have h1 : 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ≤
                200 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
              have hnn : 0 ≤ Z2 * Real.rpow (X : ℝ) (3 / 4) := by positivity
              calc 32 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X)
                  = (32 * (Z2 * Real.rpow (X : ℝ) (3 / 4))) * Real.log (2 * (q : ℝ) * X) := by ring
                _ ≤ (200 * (Z2 * Real.rpow (X : ℝ) (3 / 4))) * Real.log (2 * (q : ℝ) * X) ^ 3 :=
                    mul_le_mul (by linarith) hlog1 hlog_nn (by positivity)
                _ = 200 * Z2 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by ring
            have h2 : 700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 ≤
                700 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
              nlinarith [Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ)]
            linarith
      _ = (200 * Z2 + 700) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by ring
  -- Part B: tail n ≥ 2 * X + 1 (here X0 / n ≤ 1/2, so |log(X0 / n)| ≥ log 2 ≥ 1/2!)
  have hpartB : ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖ ≤
      200 * Z32 * Real.rpow (X : ℝ) (3 / 4) := by
    have hbd_k : ∀ k : ℕ, ‖errTerm (k + (2 * X + 1))‖ ≤
        (32 * Real.rpow (X : ℝ) (3 / 4)) * ((k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro k
      let n := k + (2 * X + 1)
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hratio_le : X0 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]; dsimp [X0, n]
        push_cast; linarith
      have hy_pos : 0 < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
      have hlog_ge : (1 / 2 : ℝ) ≤ |Real.log (X0 / (n : ℝ))| := by
        rw [abs_of_neg (Real.log_neg hy_pos (by linarith))]
        have h1 : Real.log (X0 / (n : ℝ)) ≤ Real.log (1 / 2) := Real.log_le_log hy_pos hratio_le
        rw [one_div, Real.log_inv] at h1
        linarith [Real.log_two_gt_d9]
      have hden : (3 / 2 : ℝ) * T ≤ Real.pi * T * |Real.log (X0 / (n : ℝ))| := by
        calc (3 / 2 : ℝ) * T = (3 * T) * (1 / 2) := by ring
          _ ≤ (Real.pi * T) * |Real.log (X0 / (n : ℝ))| :=
            mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hT_pos.le)
              hlog_ge (by norm_num) (by positivity)
      have hlogn : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 2))
        have h2 : Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log (n : ℝ) := Real.log_rpow hn_pos (1 / 2)
        linarith
      have hX02 : X0 ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by nlinarith
      have hpow_eq : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]; norm_num
      have hn_ge_k1 : (k : ℝ) + 1 ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
      have hrpow_mono : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hn_ge_k1 (by norm_num)
      have hX2_div_T : (X : ℝ) ^ 2 / T = Real.rpow (X : ℝ) (3 / 4) := by
        dsimp [T]; rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      calc ‖errTerm n‖
          ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) :=
            herr_pt n hn1
        _ ≤ (4 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2)) / ((3 / 2 : ℝ) * T) := by
            have hnum : 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 ≤
                4 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (4 * (X : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
              rw [div_pow]
              exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hX02 (by positivity))
                (by positivity) (by positivity)
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (64 / 3 : ℝ) * ((X : ℝ) ^ 2 / T) * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2) := by ring
        _ = (64 / 3 : ℝ) * Real.rpow (X : ℝ) (3 / 4) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hX2_div_T, hpow_eq]
        _ ≤ 32 * Real.rpow (X : ℝ) (3 / 4) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            have h1 : (64 / 3 : ℝ) * Real.rpow (X : ℝ) (3 / 4) ≤ 32 * Real.rpow (X : ℝ) (3 / 4) := by
              nlinarith [Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ)]
            exact mul_le_mul h1 hrpow_mono (Real.rpow_nonneg hn_pos.le _) (by positivity)
    have hsum_dom : Summable (fun k : ℕ => (32 * Real.rpow (X : ℝ) (3 / 4)) * ((k + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      hS32.mul_left _
    have hsum_err_k : Summable (fun k : ℕ => ‖errTerm (k + (2 * X + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_k hsum_dom
    calc ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖
        ≤ ∑' k : ℕ, ‖errTerm (k + (2 * X + 1))‖ := norm_tsum_le_tsum_norm hsum_err_k
      _ ≤ ∑' k : ℕ, (32 * Real.rpow (X : ℝ) (3 / 4)) * ((k + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Summable.tsum_le_tsum hbd_k hsum_err_k hsum_dom
      _ = 32 * Real.rpow (X : ℝ) (3 / 4) * Z32 := tsum_mul_left
      _ ≤ 200 * Z32 * Real.rpow (X : ℝ) (3 / 4) := by
          nlinarith [mul_nonneg hZ32_pos (Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ))]
  -- Step 4: Assemble final triangle inequality!
  have htsum_split : (∑' n : ℕ, errTerm n) =
      (∑ n ∈ Finset.range (2 * X + 1), errTerm n) + ∑' k : ℕ, errTerm (k + (2 * X + 1)) :=
    (hhasSum_err.summable.sum_add_tsum_nat_add (2 * X + 1)).symm
  have hsum_eq : ∑ n ∈ Finset.Icc 1 X, dCoeff q chi n = I_main - ∑' n : ℕ, errTerm n := by
    rw [hhasSum_err.tsum_eq]; ring
  rw [hsum_eq, htsum_split]
  have hlog2_le3 : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by nlinarith
  have h1_le3 : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by
    have : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
    nlinarith
  calc ‖I_main - ((∑ n ∈ Finset.range (2 * X + 1), errTerm n) + ∑' k : ℕ, errTerm (k + (2 * X + 1)))‖
      ≤ ‖I_main‖ + (‖∑ n ∈ Finset.range (2 * X + 1), errTerm n‖ + ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
        ((200 * Z2 + 700) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
         200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3) := by
          have hI' : ‖I_main‖ ≤ 60 * C_D * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 :=
            hI_main_bd.trans (mul_le_mul_of_nonneg_left hlog2_le3 (by positivity))
          have hB' : ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖ ≤
              200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by
            calc ‖∑' k : ℕ, errTerm (k + (2 * X + 1))‖
                ≤ 200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * 1 := by simpa using hpartB
              _ ≤ 200 * Z32 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 :=
                  mul_le_mul_of_nonneg_left h1_le3 (by positivity)
          linarith
    _ = (60 * C_D + 200 * Z2 + 200 * Z32 + 700) *
          (Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3) := by ring
    _ ≤ C * (Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    _ = C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 := by ring

end PerronAnalytic

/-- Remove the ramified prime and higher prime powers. -/
theorem twist_bound
    (hK : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.FK_hol q chi s ≠ 0)
    (hQ : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) {s : ℂ},
      (2 / 3 : ℝ) < s.re → AlpogeCubic229.Frat_hol q chi s ≠ 0) : TwistBound := by
  change ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
      (X : ℕ), 2 ≤ X →
      ‖∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229),
        (↑(((rootCount229 p : ℝ) - 1) * Real.log p) : ℂ) * chi p‖ ≤
          C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4
  obtain ⟨C0, hC0_pos, hmain⟩ := perron_twist_sum_bound hK hQ
  refine ⟨C0 + 100, by linarith, fun q hq chi X hX2 => ?_⟩
  let S_pr := (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229)
  have hS_sub : S_pr ⊆ Finset.Icc 1 X := by
    intro p hp
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
  -- Rewrite the prime sum as ∑ p ∈ S_pr, dCoeff q chi p
  have hpr_eq : (∑ p ∈ S_pr, (↑(((rootCount229 p : ℝ) - 1) * Real.log p) : ℂ) * chi p) =
      ∑ p ∈ S_pr, dCoeff q chi p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    dsimp [dCoeff]
    rw [cK_prime hp_prime, ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    congr 1
    push_cast
    ring
  rw [hpr_eq]
  -- Split ∑_{n ∈ Icc 1 X} dCoeff q chi n = ∑_{p ∈ S_pr} + ∑_{n ∈ Icc 1 X \ S_pr}
  have hsplit : (∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) =
      (∑ p ∈ S_pr, dCoeff q chi p) + ∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n := by
    rw [add_comm, Finset.sum_sdiff hS_sub]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog_ge1 : 1 ≤ Real.log (2 * (q : ℝ) * X) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (X : ℝ) := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (q : ℝ) * X) := Real.log_le_log (Real.exp_pos 1) h4
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (q : ℝ) * X) :=
    Real.log_le_log hX_pos (by nlinarith)
  -- Bound the remainder sum over (Icc 1 X) \ S_pr
  have hrem_bd : ‖∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n‖ ≤
      100 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
    -- Only n = 229 and higher prime powers contribute nonzero terms!
    let S_hp := (Finset.Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hsupp : ∀ n ∈ (Finset.Icc 1 X) \ S_pr,
        dCoeff q chi n ≠ 0 → n ∈ insert 229 S_hp := by
      intro n hn hne0
      obtain ⟨hn_Icc, hn_not_pr⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_Icc
      by_cases h229 : n = 229
      · exact Finset.mem_insert.mpr (Or.inl h229)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hn_Icc, ?_, ?_⟩)
        · by_contra hnot_pp
          apply hne0
          have hv0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp
          have hc0 : cK n = 0 := by
            have hle := cK_le_three_vonMangoldt n
            have hge := cK_nonneg n
            linarith
          simp [dCoeff, hv0, hc0]
        · intro hp
          apply hn_not_pr
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hnX⟩, hp, h229⟩
    have hsum_eq : (∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n) =
        ∑ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, dCoeff q chi n := by
      refine (Finset.sum_subset Finset.inter_subset_left fun n hn hnot => ?_).symm
      by_contra hne0
      exact hnot (Finset.mem_inter.mpr ⟨hn, hsupp n hn hne0⟩)
    rw [hsum_eq]
    have hdCoeff_le : ∀ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp,
        ‖dCoeff q chi n‖ ≤ 4 * Real.log (2 * (q : ℝ) * X) := by
      intro n hn
      have hn_Icc : n ∈ Finset.Icc 1 X := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).1
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_Icc
      unfold dCoeff
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hchi := norm_dirichletChar_le_one chi (n : ZMod q)
      have h1 : |cK n - ArithmeticFunction.vonMangoldt n| ≤ 4 * ArithmeticFunction.vonMangoldt n := by
        have hc0 := cK_nonneg n
        have hc3 := cK_le_three_vonMangoldt n
        have hv0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        rw [abs_le]; constructor <;> linarith
      have hv_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
      calc _ ≤ (4 * ArithmeticFunction.vonMangoldt n) * 1 :=
            mul_le_mul h1 hchi (norm_nonneg _) (by positivity)
        _ ≤ 4 * Real.log (2 * (q : ℝ) * X) := by linarith
    have hcard_le : (((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card ≤
        1 + Nat.sqrt X * (Nat.log 2 X + 1) := by
      calc _ ≤ (insert 229 S_hp).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ S_hp.card + 1 := Finset.card_insert_le _ _
        _ ≤ 1 + Nat.sqrt X * (Nat.log 2 X + 1) := by linarith [card_higher_prime_powers_le X hX2]
    have hsqrt_le : (Nat.sqrt X : ℝ) ≤ Real.rpow (X : ℝ) (3 / 4) := by
      have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      have h2 : Real.sqrt (X : ℝ) = Real.rpow (X : ℝ) (1 / 2) := Real.sqrt_eq_rpow _
      have h3 : Real.rpow (X : ℝ) (1 / 2) ≤ Real.rpow (X : ℝ) (3 / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hlog2_le : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) * X) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
    have hcard_real : ((((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card : ℝ) ≤
        4 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) := by
      have h1 : ((((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card : ℝ) ≤
          1 + (Nat.sqrt X : ℝ) * (((Nat.log 2 X : ℕ) : ℝ) + 1) := by
        exact_mod_cast hcard_le
      have hX34_ge1 : 1 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      have hprod : (Nat.sqrt X : ℝ) * (((Nat.log 2 X : ℕ) : ℝ) + 1) ≤
          Real.rpow (X : ℝ) (3 / 4) * (3 * Real.log (2 * (q : ℝ) * X)) :=
        mul_le_mul hsqrt_le (by linarith) (by positivity) (by positivity)
      nlinarith
    have hlog2_le4 : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ Real.log (2 * (q : ℝ) * X) ^ 4 := by
      have hsq : 1 ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (2 * (q : ℝ) * X))]
    calc ‖∑ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, dCoeff q chi n‖
        ≤ ∑ n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, ‖dCoeff q chi n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ ((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp, (4 * Real.log (2 * (q : ℝ) * X)) :=
          Finset.sum_le_sum hdCoeff_le
      _ = ((((Finset.Icc 1 X) \ S_pr) ∩ insert 229 S_hp).card : ℝ) * (4 * Real.log (2 * (q : ℝ) * X)) := by
          simp
      _ ≤ (4 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X)) * (4 * Real.log (2 * (q : ℝ) * X)) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = 16 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 2 := by ring
      _ ≤ 100 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
          have hnn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg hX_pos.le _
          nlinarith [sq_nonneg (Real.log (2 * (q : ℝ) * X))]
  -- Combine main bound and remainder bound
  have hmain_bd := hmain q chi X hX2
  have hlog3_le4 : Real.log (2 * (q : ℝ) * X) ^ 3 ≤ Real.log (2 * (q : ℝ) * X) ^ 4 := by
    have hnn : 0 ≤ Real.log (2 * (q : ℝ) * X) ^ 3 := by positivity
    nlinarith
  have hpr_sub : (∑ p ∈ S_pr, dCoeff q chi p) =
      (∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) - ∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n := by
    linear_combination -hsplit
  rw [hpr_sub]
  calc ‖(∑ n ∈ Finset.Icc 1 X, dCoeff q chi n) - ∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n‖
      ≤ ‖∑ n ∈ Finset.Icc 1 X, dCoeff q chi n‖ + ‖∑ n ∈ (Finset.Icc 1 X) \ S_pr, dCoeff q chi n‖ :=
        norm_sub_le _ _
    _ ≤ C0 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 3 +
        100 * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
          exact add_le_add hmain_bd hrem_bd
    _ ≤ (C0 + 100) * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4 := by
          have hnn : 0 ≤ C0 * Real.rpow (X : ℝ) (3 / 4) :=
            mul_nonneg hC0_pos.le (Real.rpow_nonneg hX_pos.le _)
          nlinarith

end

end CubicEnergy
