import Mathlib
import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Kloosterman
import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Detection
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.PhysicalBounds
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.RoundingBudget

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

/-
Lean4 version: 4.34.0-rc2 (leanprover/lean4:v4.34.0-rc2).
Mathlib revision: bbcd1968ee6950abe88b85dba6995da346c4b2a8.

Upstream credits

This file includes adapted declarations and local proof fragments from the projects below.
Their credits and Apache 2.0 notices apply to portions derived from those projects. They do not
assert authorship or a license for independently developed material or for this entire file.
Some reuse is limited to subarguments within otherwise independent proofs.

Modified: namespaces and imports consolidated; declarations renamed and reorganized; helpers
inlined; statements, definitions and proofs refactored for this development and its Mathlib API.
The adaptations are not asserted to be verbatim copies of the upstream files.

Attribution: FormalPantheon (frenzymath) contributors.
Adapted areas include the Stepanov and Weil finite-field arguments, Dirichlet L-functions,
large-sieve and Bombieri-Vinogradov estimates, and selected Maynard/Selberg arithmetic,
congruence-counting and tail arguments. These credits include local fragments of the
root-multiplicity, fiber-count, Euler-product, discrepancy and Selberg-moment proofs; they do
not assert that every declaration in these areas is derived from upstream.
Pinned source tree:
https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
Released upstream under the Apache License, Version 2.0:
https://github.com/frenzymath/FormalPantheon/blob/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1/LICENSE

Attribution: PrimeNumberTheoremAnd (PNT+) contributors.
Authors of adapted upstream proof ranges include ajirving, giuseppe.sorge and teorth.
Adapted portions of the Mertens development run from `mangoldtLogError` through
`prime_correction_summable`; intervening arguments may be new or substantially rewritten.
Pinned source tree:
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/47fa48680663df41146704d02a5b092d792bd5b9
Released upstream under the Apache License, Version 2.0:
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/47fa48680663df41146704d02a5b092d792bd5b9/LICENSE

Copyright (c) 2026 Axiom Math. All rights reserved.
Authors: Axiom Math
Adapted portions of PrimeGapsLib occur in `PrimeGap186.finMulAntidiag_filter_coordinate`,
`PrimeGap186.zeta_pow_eq_card_finMulAntidiag`, `PrimeGap186.one_le_zeta_pow` and
`PrimeGap186.product_lcm_fiber_card_le`. The adaptations rename and move the declarations,
expand divisor-function NOTATION, refactor finite-product arguments, and generalize the
product-fiber estimate to independent divisor supports.
Pinned source tree:
https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477
Released under Apache 2.0 license as described in the upstream LICENSE:
https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/LICENSE
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

theorem closed_interval_eq_half_open_of_no_endpoint (x : ℝ) (hx : 0 ≤ x)
    (hend : ∀ n : ℕ, (n : ℝ) ≠ 2 * x) :
    Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊ = Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊ := by
  ext n
  simp [Nat.lt_ceil, Nat.le_floor_iff (mul_nonneg zero_le_two hx), (hend n).le_iff_lt]

theorem exists_large_nonintegral_endpoint_of_eventually
    {P : ℝ → Prop} (hP : ∀ᶠ x : ℝ in Filter.atTop, P x) (N : ℝ) :
    ∃ x : ℝ, N < x ∧ P x ∧ ∀ n : ℕ, (n : ℝ) ≠ 2 * x := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hP
  obtain ⟨k, hk⟩ := exists_nat_gt (max M N)
  rw [max_lt_iff] at hk
  refine ⟨(k : ℝ) + 1 / 4, by linarith, hM _ (by linarith), ?_⟩
  intro n hn
  have : 2 * n = 4 * k + 1 := by
    exact_mod_cast (show (2 : ℝ) * n = 4 * k + 1 by linarith)
  omega

end PrimeGap186

namespace PrimeGap186

noncomputable def fragmentBandMasses {m : ℕ}
    (a : Fin (m + 2) → ℝ) (c : FiniteMeasure ℝ) : Fin (m + 1) → ℝ :=
  fun j => ((c.restrict (Set.Ioc (a j.castSucc) (a j.succ))).mass : ℝ)

noncomputable def primeGapLiminf : EReal :=
  Filter.liminf
    (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) - (Nat.nth Nat.Prime n : EReal))
    Filter.atTop

noncomputable def physicalOuterOwner (L : ℝ≥0) (u : ℝ≥0) : ℝ≥0 :=
  min ((3 / 2 : ℝ≥0) * u) L

noncomputable def physicalInnerOwner (L : ℝ≥0) (u : ℝ≥0) : ℝ≥0 :=
  (3 / 2 : ℝ≥0) * u + ((3 / 2 : ℝ≥0) * u - L)

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

noncomputable def mangoldtLogError : ℝ → ℝ :=
  fun t : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊,
    ArithmeticFunction.vonMangoldt n / (n : ℝ)) - Real.log t

noncomputable def primeLogError : ℝ → ℝ :=
  fun t : ℝ => (∑ p ∈ Nat.primesLE ⌊t⌋₊,
    Real.log p / (p : ℝ)) - Real.log t

noncomputable def mangoldtMertensConstant : ℝ :=
  (∫ t in Set.Ioi (2 : ℝ), mangoldtLogError t /
    (t * (Real.log t) ^ 2) ∂MeasureTheory.volume) + 1 - Real.log (Real.log 2)

noncomputable def primeMertensConstant : ℝ :=
  (∫ t in Set.Ioi (2 : ℝ), primeLogError t /
    (t * (Real.log t) ^ 2) ∂MeasureTheory.volume) + 1 - Real.log (Real.log 2)

noncomputable def mangoldtSecondError : ℝ → ℝ :=
  fun t : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊,
    ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)) -
      Real.log (Real.log t) - mangoldtMertensConstant

noncomputable def primeSecondError : ℝ → ℝ :=
  fun t : ℝ => (∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) -
    Real.log (Real.log t) - primeMertensConstant

theorem measurable_mangoldt_log_error : Measurable mangoldtLogError := by
  unfold mangoldtLogError
  fun_prop

theorem measurable_prime_log_error : Measurable primeLogError := by
  unfold primeLogError
  fun_prop

theorem measurable_mangoldt_second_error : Measurable mangoldtSecondError := by
  unfold mangoldtSecondError
  fun_prop

theorem sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  simpa [← Icc_add_one_left_eq_Ioc 0, ← add_sum_Ioc_eq_sum_Icc hx]

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log x := by
    gcongr with n hn
    · exact_mod_cast (mem_Ioc.mp hn).1
    · exact (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

theorem integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  simpa [mul_comm] using
    intervalIntegral.integral_mono_on hab intervalIntegral.intervalIntegrable_log'
      (intervalIntegrable_const (c := log b))
      (fun t ht => log_le_log (by linarith [ht.1]) ht.2)

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Ico (1 + 1) (⌊x⌋₊ + 1), log n := by
    rw [← sum_Ioc_one_eq_sum_Ioc_zero one_le_floor (by simp)]
    rfl
  _ = ∑ n ∈ Ico 1 ⌊x⌋₊, log ((n + 1 : ℕ)) := by
    rw [← sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact strictMonoOn_log.monotoneOn.mono (by grind)
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := eq_sub_of_add_eq
      (intervalIntegral.integral_add_adjacent_intervals
        intervalIntegral.intervalIntegrable_log' intervalIntegral.intervalIntegrable_log')
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  simpa [← Nat.floor_div_natCast] using
    sum_Ioc_mul_zeta_eq_sum Λ ⌊x⌋₊

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊x⌋₊, (Λ d) / d = log x +
  mangoldtLogError x := eq_add_of_sub_eq' rfl

theorem mangoldt_log_error_ge {x : ℝ} (hx : 1 ≤ x) :
    mangoldtLogError x  ≥ -2 := by
  unfold mangoldtLogError
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    nlinarith
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem mangoldt_log_error_le {x : ℝ} (hx : 1 ≤ x) :
    mangoldtLogError x ≤ log 4 + 4 := by
  unfold mangoldtLogError
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    nlinarith
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊x⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  refine abs_le.mpr ⟨?_, mangoldt_log_error_le hx⟩
  exact le_trans (by linarith [show 0 ≤ log 4 by positivity]) (mangoldt_log_error_ge hx)

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (log p) / p
  = log x + primeLogError x := by
  simp [primeLogError, Nat.primesLE_eq_filter_Ioc_zero]

theorem prime_log_error_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |primeLogError x| ≤ C := by
  let f : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ)
  have hf : Summable f := by
    simpa [f, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
      ZMod.natCast_eq_zero_iff] using
      (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1))
  have hf0 (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    positivity
  have hS : 0 ≤ ∑' n, f n := tsum_nonneg hf0
  refine ⟨log 4 + 4 + ∑' n, f n, by positivity, fun x hx => ?_⟩
  have hsplit : (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p) + ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
    rw [Nat.primesLE_eq_filter_Ioc_zero, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [f]
    split_ifs with hn
    · simp [vonMangoldt_apply_prime hn]
    · simp
  have heq : primeLogError x = mangoldtLogError x - ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
    unfold primeLogError mangoldtLogError
    linarith [hsplit]
  rw [heq]
  calc
    _ ≤ |mangoldtLogError x| + |∑ n ∈ Ioc 0 ⌊x⌋₊, f n| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (sum_nonneg fun n _ => hf0 n)]
      exact add_le_add (sum_mangoldt_div_eq_log hx)
        (hf.sum_le_tsum _ fun n _ => hf0 n)

theorem sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0)
  (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  simp [← add_sum_Ioc_eq_sum_Icc, hf0, sum_Ioc_one_eq_sum_Ioc_zero hx hf1]

theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊x⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊x⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, f n) / (t * log
        t ^ 2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    simp [g, show ¬n ≤ 1 by grind, div_eq_inv_mul]
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp [g, show ¬n ≤ 1 by grind]
    · rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp [g, show ¬n ≤ 1 by grind]
  · intro t ht
    exact differentiableAt_inv_log (by grind) (by grind) (by grind)
  · rw [deriv_inv_log]
    apply ContinuousOn.integrableOn_Icc
    have ht1 (t : ℝ) (ht : t ∈ Set.Icc 2 x) : 1 < t :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht.1
    have ht0 (t : ℝ) (ht : t ∈ Set.Icc 2 x) : t ≠ 0 :=
      (zero_lt_one.trans (ht1 t ht)).ne'
    exact ((continuousOn_id.inv₀ ht0).neg).div
      ((continuousOn_id.log ht0).pow 2)
      (fun t ht => pow_ne_zero 2 (log_pos (ht1 t ht)).ne')

theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    IntegrableOn (fun t => c / (t * log t ^ 2)) (Set.Ioi x) := by
  simpa only [IntegrableOn, div_eq_mul_inv, mul_inv] using
    (integrableOn_inv_div_log_sq_Ioi (by linarith : 1 < x)).const_mul c

theorem integral_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    (∫ t in Set.Ioi x, c / (t * log t ^ 2)) = c / log x := by
  simpa only [← integral_const_mul, div_eq_mul_inv, mul_inv] using
    congrArg (c * ·)
      (integral_inv_div_log_sq_Ioi (by linarith : 1 < x))

theorem integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in 2..x, 1 / (t * log t)) = log (log x) - log (log 2) := by
  simpa [div_mul_eq_div_div] using
    integral_inv_div_log (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < x)

theorem integrable_mangoldt_log_error_kernel {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ mangoldtLogError x / (x * log x ^ 2)) (Set.Ioi x)
      MeasureTheory.volume := by
  apply Integrable.mono' (integrable_const_div_mul_log_sq (log 4 + 4) hx)
  · apply Measurable.aestronglyMeasurable
    exact measurable_mangoldt_log_error.div (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := by grind
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
    gcongr
    exact sum_mangoldt_div_eq_log (by grind)

theorem integrable_prime_log_error_kernel {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ primeLogError x / (x * log x ^ 2)) (Set.Ioi x)
      MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := prime_log_error_bounded
  apply Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · apply Measurable.aestronglyMeasurable
    exact measurable_prime_log_error.div (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

theorem intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  fun_prop (disch := simp_all; grind)

theorem mangoldt_second_error_eq {x : ℝ} (hx : 2 ≤ x) :
    mangoldtSecondError x = mangoldtLogError x / log x - ∫ t in Set.Ioi x, mangoldtLogError
      t / (t * log t ^ 2) := by
  unfold mangoldtSecondError
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv_lhs => simp only [div_mul_eq_div_div]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t *
    log t) + mangoldtLogError t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold mangoldtMertensConstant
    rw [← intervalIntegral.integral_Ioi_sub_Ioi
      (integrable_mangoldt_log_error_kernel (by rfl)) hx]
    ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact integrable_mangoldt_log_error_kernel (x := 2) (by rfl)|>.mono_set Set.Ioc_subset_Ioi_self

theorem mangoldt_second_error_abs_le {x : ℝ} (hx : 2 ≤ x) :
    |mangoldtSecondError x| ≤ (log 4 + 6) / log x := by
  rw [mangoldt_second_error_eq hx, ← integral_const_div_mul_log_sq (mangoldtLogError x) hx,
    ← integral_sub (integrable_const_div_mul_log_sq (mangoldtLogError x) hx)
      (integrable_mangoldt_log_error_kernel hx),
    ← integral_const_div_mul_log_sq (log 4 + 6) hx, ← norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_const_div_mul_log_sq (log 4 + 6) hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := by grind
  rw [← sub_div, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
  gcongr
  have hx1 : 1 ≤ x := by linarith
  have ht1 : 1 ≤ t := by grind
  rw [abs_le]
  constructor <;> linarith [mangoldt_log_error_ge hx1, mangoldt_log_error_le hx1,
    mangoldt_log_error_ge ht1, mangoldt_log_error_le ht1]

theorem mangoldt_second_error_littleO :
    mangoldtSecondError =o[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]
  apply squeeze_zero_norm'
  · filter_upwards [eventually_ge_atTop 2] with x hx
    exact mangoldt_second_error_abs_le hx
  · exact tendsto_const_nhds.div_atTop tendsto_log_atTop

theorem prime_second_error_eq {x : ℝ} (hx : 2 ≤ x) :
    primeSecondError x = primeLogError x / log x - ∫ t in Set.Ioi x, primeLogError t / (t *
      log t ^ 2) := by
  unfold primeSecondError
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  simp only [← one_div]
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp
    [Nat.not_prime_one])]
  have (n : ℕ) : (if n.Prime then (1 : ℝ) / n else 0) = (if n.Prime then log n / n
    else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ←
    sum_filter, sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if n.Prime then log ↑n / ↑n else 0) / (t * log
    t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + primeLogError t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter,
      sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold primeMertensConstant
    rw [← intervalIntegral.integral_Ioi_sub_Ioi
      (integrable_prime_log_error_kernel (by rfl)) hx]
    ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact integrable_prime_log_error_kernel (x := 2) (by rfl)|>.mono_set (by grind)

theorem prime_second_error_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |primeSecondError x| ≤ C / log x := by
  obtain ⟨C, hC, hb⟩ := prime_log_error_bounded
  refine ⟨2 * C, by positivity, fun x hx => ?_⟩
  rw [prime_second_error_eq hx, ← integral_const_div_mul_log_sq (primeLogError x) hx,
    ← integral_sub (integrable_const_div_mul_log_sq (primeLogError x) hx)
      (integrable_prime_log_error_kernel hx),
    ← integral_const_div_mul_log_sq (2 * C) hx, ← norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_const_div_mul_log_sq (2 * C) hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := by grind
  rw [← sub_div, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
  gcongr
  refine (abs_sub _ _).trans ?_
  linarith [hb x (by linarith), hb t (by grind)]

theorem prime_second_error_tendsto :
    Tendsto primeSecondError atTop (nhds 0) := by
  obtain ⟨C, _, hb⟩ := prime_second_error_bounded
  apply squeeze_zero_norm'
  · filter_upwards [eventually_ge_atTop 2] with x hx
    exact hb x hx
  · exact tendsto_const_nhds.div_atTop tendsto_log_atTop

theorem integral_log_mul_exp_neg_eq_deriv_Gamma :
    (∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t)) = deriv Real.Gamma 1 := by
  have h := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  simp only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul,
    gap186IntegralComplexOfReal] at h
  have hΓ := h.congr_of_eventuallyEq (f₁ := Complex.Gamma) (by
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz)
  rw [Real.hasDerivAt_Gamma_one.deriv]
  exact_mod_cast (hΓ.unique Complex.hasDerivAt_Gamma_one)

theorem integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  apply MeasureTheory.Integrable.of_integral_ne_zero
  rw [integral_log_mul_exp_neg_eq_deriv_Gamma, Real.hasDerivAt_Gamma_one.deriv]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem log_log_mellin (s : ℝ) (hs : 1 < s) :
    IntegrableOn (fun x : ℝ => Real.log (Real.log x) * x ^ (-s)) (Set.Ioi 1) ∧
      (s - 1) * (∫ x in Set.Ioi 1, Real.log (Real.log x) * x ^ (-s)) =
        -Real.log (s - 1) + deriv Real.Gamma 1 := by
  let a : ℝ := s - 1
  have ha : 0 < a := sub_pos.mpr hs
  let g : ℝ → ℝ := fun t => (Real.log t - Real.log a) * Real.exp (-t)
  have hg : IntegrableOn g (Set.Ioi 0) := by
    simpa only [IntegrableOn, g, sub_mul] using
      integrableOn_log_mul_exp_neg.sub'
        ((integrableOn_exp_neg_Ioi 0).const_mul (Real.log a))
  have hscale :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 ha).mpr (by simpa using hg)
  have hpull := (MeasureTheory.integrableOn_comp_log_Ioi
    (fun t => g (a * t)) (a := 1) zero_lt_one).mpr (by simpa using hscale)
  have hpt : Set.EqOn (fun x : ℝ => x⁻¹ • g (a * Real.log x))
      (fun x => Real.log (Real.log x) * x ^ (-s)) (Set.Ioi 1) := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    change x⁻¹ * ((Real.log (a * Real.log x) - Real.log a) *
      Real.exp (-(a * Real.log x))) = Real.log (Real.log x) * x ^ (-s)
    rw [Real.log_mul ha.ne' (Real.log_pos hx).ne', add_sub_cancel_left, ← neg_mul,
      mul_comm (-a), ← Real.rpow_def_of_pos hx0,
      show -a = -s + 1 by dsimp [a]; ring, Real.rpow_add_one hx0.ne']
    field_simp
  have hchange : (∫ x in Set.Ioi 1, Real.log (Real.log x) * x ^ (-s)) =
      ∫ t in Set.Ioi 0, g (a * t) := by
    rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
    simpa only [Real.log_one] using MeasureTheory.integral_comp_log_Ioi
      (fun t => g (a * t)) (a := 1) zero_lt_one
  have hvalue : (∫ t in Set.Ioi 0, g t) = -Real.log a + deriv Real.Gamma 1 := by
    simp only [g, sub_mul]
    rw [MeasureTheory.integral_sub integrableOn_log_mul_exp_neg
      ((integrableOn_exp_neg_Ioi 0).const_mul (Real.log a)),
      integral_log_mul_exp_neg_eq_deriv_Gamma, MeasureTheory.integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one]
    ring
  refine ⟨hpull.congr_fun hpt measurableSet_Ioi, ?_⟩
  change a * (∫ x in Set.Ioi 1, Real.log (Real.log x) * x ^ (-s)) =
    -Real.log a + deriv Real.Gamma 1
  rw [hchange, ← hvalue]
  simpa only [smul_eq_mul, mul_zero] using
    MeasureTheory.integral_comp_mul_left_Ioi' g 0 ha

theorem log_zeta_eq_mellin (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s : ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1,
        (Real.log (Real.log x) + mangoldtMertensConstant + mangoldtSecondError x) *
          x ^ (-s) := by
  let c : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)
  let a : ℝ := (s - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hc (n : ℕ) : 0 ≤ c n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have hc_le (n : ℕ) : c n ≤ (n : ℝ)⁻¹ := by
    simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right
        (div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log
          (Real.log_natCast_nonneg n)) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, c k) ≤ (harmonic n : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.Icc 1 n) => hc_le k)
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k) =O[atTop]
      (fun n => (n : ℝ) ^ a) := by
    refine (Asymptotics.IsBigO.of_norm_le (fun n : ℕ => ?_)).trans
      (((Real.isLittleO_const_log_atTop (c := 1)).isBigO.add
        (Asymptotics.isBigO_refl Real.log atTop)).trans
        (isLittleO_log_rpow_atTop ha).isBigO |>.comp_tendsto
          tendsto_natCast_atTop_atTop)
    rw [norm_of_nonneg (Finset.sum_nonneg fun k _ => hc k)]
    exact (hsum n).trans (harmonic_le_one_add_log n)
  have hL := LSeries_eq_mul_integral_of_nonneg c ha.le
    (s := ((s - 1 : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using
      (show a < s - 1 by dsimp [a]; linarith)) hO hc
  have hprefix (x : ℝ) : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k) =
      Real.log (Real.log x) + mangoldtMertensConstant + mangoldtSecondError x := by
    simp only [c, mangoldtSecondError, ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add]
    ring
  have hseries : LSeries (fun n => (c n : ℂ)) ((s - 1 : ℝ) : ℂ) =
      (Real.log (riemannZeta (s : ℂ)).re : ℂ) := by
    rw [LSeries_def₀ (by simp [c]), log_riemannZeta_eq hs, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn, c]
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp : (n : ℂ) ^ ((s - 1 : ℝ) : ℂ) =
        (((n : ℝ) ^ (s - 1) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using
        (Complex.ofReal_cpow (Nat.cast_nonneg n) (s - 1)).symm
    rw [hp, ← Complex.ofReal_div]
    congr 1
    dsimp [c]
    rw [div_div, Real.rpow_sub_one hn0.ne']
    congr 1
    field_simp
  have hexponent : -(((s - 1 : ℝ) : ℂ) + 1) = ((-s : ℝ) : ℂ) := by
    push_cast
    ring
  have hIntegral :
      (∫ x in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (c k : ℂ)) *
          (x : ℂ) ^ (-(((s - 1 : ℝ) : ℂ) + 1))) =
      ((∫ x in Set.Ioi 1,
        (Real.log (Real.log x) + mangoldtMertensConstant + mangoldtSecondError x) *
          x ^ (-s) : ℝ) : ℂ) := by
    rw [← gap186IntegralComplexOfReal]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [hexponent, ← Complex.ofReal_cpow (lt_trans zero_lt_one hx).le (-s),
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, hprefix x]
  rw [hseries, hIntegral] at hL
  simpa only [← Complex.ofReal_mul, Complex.ofReal_inj] using hL

theorem integrable_mangoldt_constant_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => mangoldtMertensConstant * x ^ (-s)) (Set.Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hs) one_pos).const_mul
    mangoldtMertensConstant

theorem integrable_mangoldt_second_error_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => mangoldtSecondError x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1 : ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 1 := Set.Ioo_subset_Ioi_self
    apply (((log_log_mellin s hs).1.mono_set hsub).neg.sub
      ((integrable_mangoldt_constant_rpow s hs).mono_set hsub)).congr_fun _ measurableSet_Ioo
    intro x hx
    have hfloor : ⌊x⌋₊ = 1 := by
      exact Nat.floor_eq_on_Ico 1 x (by norm_num; exact ⟨hx.1.le, hx.2⟩)
    norm_num [mangoldtSecondError, hfloor, sub_mul]
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hs)
      (by norm_num : (0 : ℝ) < 2)).bdd_mul
      (c := (log 4 + 6) / log 2)
      measurable_mangoldt_second_error.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact (mangoldt_second_error_abs_le hx.le).trans
      (div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
        (log_le_log (by norm_num) hx.le))

theorem integrable_mangoldt_second_error_Ioo {X : ℝ} (hX : 2 ≤ X) :
    IntegrableOn mangoldtSecondError (Set.Ioo 1 X) := by
  have hi := (integrable_mangoldt_second_error_rpow 2 (by norm_num)).mono_set
    (Set.Ioo_subset_Ioi_self (a := X))
  have hm := hi.bdd_mul (f := fun x : ℝ => x ^ (2 : ℕ)) (c := X ^ (2 : ℕ))
    (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      nlinarith [hX, hx.1, hx.2])
  apply IntegrableOn.congr_fun hm _ measurableSet_Ioo
  intro x hx
  have hx0 := zero_lt_one.trans hx.1
  change x ^ (2 : ℕ) * (mangoldtSecondError x * x ^ (-(2 : ℝ))) = _
  rw [Real.rpow_neg hx0.le, Real.rpow_two]
  field_simp

theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s : ℂ)).re = - log (s - 1) + deriv Gamma 1 + mangoldtMertensConstant +
      (s - 1) * ∫ x in Set.Ioi 1, mangoldtSecondError x * x ^ (-s) := by
  rcases log_log_mellin s hs with ⟨hi, hv⟩
  have hc := integrable_mangoldt_constant_rpow s hs
  rw [log_zeta_eq_mellin s hs]
  simp_rw [add_mul]
  rw [integral_add (f := fun x => log (log x) * x ^ (-s) +
      mangoldtMertensConstant * x ^ (-s)) (hi.add hc)
      (integrable_mangoldt_second_error_rpow s hs),
    integral_add hi hc, mul_add, mul_add, hv]
  rw [integral_const_mul mangoldtMertensConstant (· ^ (-s)),
    @integral_Ioi_rpow_of_lt (-s), one_rpow] <;> grind

theorem mangoldt_second_error_mellin_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, mangoldtSecondError x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |mangoldtSecondError x| ≤ ε / 2 := by
    have := mangoldt_second_error_littleO.def (by positivity : (0 : ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  let X := max X₀ 2
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |mangoldtSecondError x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans
    (le_max_left _ _) hx)
  set B := ∫ x in Set.Ioo 1 X, |mangoldtSecondError x| with hBdef
  have hB0 : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨ε / 2 / (B + 1), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < ε / 2 / (B + 1) := (abs_lt.mp hdist).2
  have hsm1 : 0 < s - 1 := by linarith
  have hintAbs : IntegrableOn (fun x => |mangoldtSecondError x| * x ^ (-s)) (Set.Ioi 1) volume := by
    refine IntegrableOn.congr_fun (integrable_mangoldt_second_error_rpow s hs).abs ?_
      measurableSet_Ioi
    intro x hx
    simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)]
  have hintAbsIoiX : IntegrableOn (fun x => |mangoldtSecondError x| * x ^ (-s)) (Set.Ioi X)
    volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1, |mangoldtSecondError x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |mangoldtSecondError x| * x ^ (-s)) + ∫ x in Set.Ioi X,
        |mangoldtSecondError x| * x ^ (-s) := by
    simpa only [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ X)] using
      (intervalIntegral.integral_interval_add_Ioi hintAbs hintAbsIoiX).symm
  have hp1 : ∫ x in Set.Ioc 1 X, |mangoldtSecondError x| * x ^ (-s) ≤ B := by
    rw [hBdef, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on (hintAbs.mono_set (Set.Ioo_subset_Ioi_self (a := X)))
      (integrable_mangoldt_second_error_Ioo hX2).abs measurableSet_Ioo
    intro x hx
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx.1.le (by linarith))
  have hp2 : (s - 1) * ∫ x in Set.Ioi X, |mangoldtSecondError x| * x ^ (-s) ≤ ε / 2 := by
    have hi : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (neg_lt_neg hs) one_pos
    have hsub : Set.Ioi X ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi (by linarith)
    calc
      _ ≤ (s - 1) * ((ε / 2) * ∫ x in Set.Ioi X, x ^ (-s)) := by
        apply mul_le_mul_of_nonneg_left _ hsm1.le
        rw [← integral_const_mul]
        apply setIntegral_mono_on hintAbsIoiX ((hi.mono_set hsub).const_mul (ε / 2))
          measurableSet_Ioi
        intro x hx
        exact mul_le_mul_of_nonneg_right (hXge x hx.le)
          (Real.rpow_nonneg ((zero_lt_two.trans_le hX2).trans hx).le _)
      _ ≤ (s - 1) * ((ε / 2) * ∫ x in Set.Ioi 1, x ^ (-s)) := by
        apply mul_le_mul_of_nonneg_left _ hsm1.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_mono_set hi
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
            Real.rpow_nonneg (zero_lt_one.trans hx).le _) (Eventually.of_forall hsub)
      _ = ε / 2 := by
        rw [integral_Ioi_rpow_of_lt (neg_lt_neg hs) one_pos, one_rpow]
        field [show -s + 1 ≠ 0 by linarith]
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |mangoldtSecondError x| * x ^ (-s) ≤ (s - 1) * B
    + ε / 2 := by
    rw [hsplit, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hp1 hsm1.le) hp2
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, mangoldtSecondError x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |mangoldtSecondError x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    refine abs_integral_le_integral_abs.trans_eq ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)]
  rw [Real.dist_eq, sub_zero]
  apply (habs_le.trans hbound).trans_lt
  have h := (lt_div_iff₀ (by linarith : 0 < B + 1)).mp hs1
  nlinarith

theorem mangoldt_constant_eq_eulerMascheroni :
    mangoldtMertensConstant = eulerMascheroniConstant := by
  have h := ((isLittleO_one_iff ℝ).mp
    log_riemannZeta_add_log_sub_isLittleO_ofReal).sub
    mangoldt_second_error_mellin_tendsto
  have hc : Tendsto (fun _ : ℝ => deriv Gamma 1 + mangoldtMertensConstant)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (0 - 0)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    linarith [log_zeta_eq s hs]
  linarith [tendsto_nhds_unique hc tendsto_const_nhds,
    Real.eulerMascheroniConstant_eq_neg_deriv]

theorem hasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / ((n + 1) * p ^ (n + 1)))
      (log (1 - 1 / p)) := by
  simpa [div_eq_mul_inv, mul_comm] using
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := (p : ℝ)⁻¹)
      (by simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))).neg

theorem prime_constant_eq_correction :
    primeMertensConstant = mangoldtMertensConstant +
      ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  let f (n : ℕ) : ℝ := if ¬n.Prime then Λ n / (n * log n) else 0
  have heq (x : ℝ) :
      mangoldtSecondError x - primeSecondError x =
        ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - (mangoldtMertensConstant - primeMertensConstant) := by
    calc
      _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) -
          ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p -
          (mangoldtMertensConstant - primeMertensConstant) := by
        unfold mangoldtSecondError primeSecondError
        rw [Nat.primesLE_eq_filter_Ioc_zero]
        simp only [one_div]
        ring
      _ = _ := by
        rw [sum_filter, ← sum_sub_distrib]
        congr 1
        apply sum_congr rfl
        intro n _
        dsimp [f]
        split_ifs with hn
        · rw [vonMangoldt_apply_prime hn]
          have : log n ≠ 0 := by simp; grind [hn.two_le]
          field
        · ring
  have hlim : Tendsto (fun x : ℝ => ∑ n ∈ Ioc 0 ⌊x⌋₊, f n) atTop
      (nhds (mangoldtMertensConstant - primeMertensConstant)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    have h := ((isLittleO_one_iff ℝ).mp mangoldt_second_error_littleO).sub
      prime_second_error_tendsto
    simpa only [sub_zero, heq] using h
  have hnat : Tendsto (fun N : ℕ => ∑ n ∈ range N, f n) atTop
      (nhds (mangoldtMertensConstant - primeMertensConstant)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    convert hlim.comp tendsto_natCast_atTop_atTop using 1
    funext N
    simp [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), f]
  have hf : HasSum f (mangoldtMertensConstant - primeMertensConstant) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr hnat
    dsimp [f]
    split_ifs <;> positivity
  have hprime : ∑' p : Nat.Primes, f p = 0 := by
    refine (tsum_congr (fun p => ?_)).trans tsum_zero
    simp [f, p.prop]
  have hsub (g : ℕ → ℝ) :
      ∑' p : Nat.Primes, g p = ∑' n : ℕ, if n.Prime then g n else 0 := by
    classical
    convert! gap186TsumSubtype {n : ℕ | n.Prime} g using 2
    ext
    simp [Set.indicator]
  have hcorr : -∑' n : ℕ, f n =
      ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
    rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers hf.summable
      (fun n hn => (by simp_all [f, vonMangoldt_ne_zero_iff])), hprime, zero_add,
      hsub (fun p => ∑' k : ℕ, f (p ^ (k + 2))), ← tsum_neg]
    apply tsum_congr
    intro n
    split_ifs with hn
    · rw [← (hasSum_log_one_sub_one_div_prime hn).tsum_eq,
        (hasSum_log_one_sub_one_div_prime hn).summable.tsum_eq_zero_add]
      simp only [Nat.cast_add,
        CharP.cast_eq_zero, zero_add, pow_one, one_mul, Nat.cast_one, one_div]
      trans -∑' k : ℕ, (1 : ℝ) / ((k + 2) * n ^ (k + 2))
      · apply congrArg Neg.neg
        apply tsum_congr
        intro k
        have hnp : ¬Nat.Prime (n ^ (k + 2)) := Nat.Prime.not_prime_pow (by grind)
        simp only [f, hnp, not_false_eq_true, ↓reduceIte, one_div, mul_inv_rev]
        rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
        have : log n ≠ 0 := by simp; grind [hn.two_le]
        push_cast
        rw [log_pow]
        field_simp
        push_cast
        rfl
      · norm_num [← tsum_neg, add_assoc, neg_div]
    · ring
  rw [← hcorr, hf.tsum_eq]
  ring

theorem prime_correction_summable :
    Summable (fun p : ℕ => if p.Prime then log (1 - 1 / p) + 1 / p else (0 : ℝ)) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ) / n ^ 2)
    (Summable.const_div (by simp) _)
  intro n
  rw [Real.norm_eq_abs]
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

end PrimeGap186

section
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

theorem PrimeGap186.exists_prime_log_harmonic_bounded_error :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |(∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / (p : ℝ)) -
          Real.log t| ≤ C :=
  PrimeGap186.prime_log_error_bounded

theorem PrimeGap186.prime_mertens_product_tendsto :
    Filter.Tendsto
      (fun t : ℝ => Real.log t *
        ∏ p ∈ Nat.primesLE ⌊t⌋₊, (1 - (p : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  let f : ℕ → ℝ := fun p => if p.Prime then log (1 - 1 / p) + 1 / p else 0
  have hf : Summable f := PrimeGap186.prime_correction_summable
  have htsum : ∑' n : ℕ, f n =
      PrimeGap186.primeMertensConstant - PrimeGap186.mangoldtMertensConstant := by
    have h := PrimeGap186.prime_constant_eq_correction
    dsimp [f]
    linarith
  have hfinite : Tendsto
      (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, (log (1 - 1 / p) + 1 / p))
      atTop (nhds (PrimeGap186.primeMertensConstant - PrimeGap186.mangoldtMertensConstant)) := by
    have h := hf.hasSum.tendsto_sum_nat.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
    rw [htsum] at h
    simpa [Function.comp_def, Nat.primesLE_eq_filter_range, sum_filter, f] using h
  have hlog : Tendsto
      (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, log (1 - 1 / p)) + log (log x))
      atTop (nhds (-eulerMascheroniConstant)) := by
    have h := (hfinite.sub PrimeGap186.prime_second_error_tendsto).sub_const
      PrimeGap186.primeMertensConstant
    convert h using 1
    · funext x
      dsimp [PrimeGap186.primeSecondError]
      rw [sum_add_distrib]
      simp only [one_div]
      ring
    · rw [PrimeGap186.mangoldt_constant_eq_eulerMascheroni]
      congr 1
      ring
  apply hlog.rexp.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [exp_add, exp_sum, exp_log (log_pos hx),
    prod_congr rfl fun p hp => exp_log (by
      rw [sub_pos, one_div]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))]
  simp only [one_div]
  ring

theorem PrimeGap186.exists_prime_reciprocal_loglog_constant :
    ∃ M C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) -
          Real.log (Real.log t) - M| ≤ C / Real.log t :=
  ⟨PrimeGap186.primeMertensConstant, PrimeGap186.prime_second_error_bounded⟩

end

namespace PrimeGap186

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

noncomputable def presievingModulus (H : Finset ℕ) (x : ℝ) : ℕ :=
  ∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ ∪
      H.biUnion (fun h => H.biUnion (fun k => (Nat.dist h k).primeFactors)), p

noncomputable def fragmentPrimes (W : ℕ) (R ζ : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊R ^ ζ⌋₊).filter (fun p => ¬ p ∣ W)

noncomputable def harmonicFragmentMass (W : ℕ) (R ζ : ℝ) : ℝ :=
  ∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors,
    (Nat.totient r : ℝ)⁻¹

noncomputable def fragmentNormalization (W : ℕ) (R : ℝ) : ℝ :=
  ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log R

theorem squarefree_prime_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · intro p hp
    exact (hS p hp).squarefree

theorem reciprocal_totient_product (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ r ∈ (∏ p ∈ S, p).divisors, (Nat.totient r : ℝ)⁻¹) =
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 1)) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (Nat.totient n : ℝ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m n} hmn => ?_⟩
    simp [f, Nat.totient_mul hmn, mul_comm]
  have h := hf.prodPrimeFactors_one_add_of_squarefree
    (squarefree_prime_prod S hS)
  rw [Nat.primeFactors_prod hS] at h
  change (∑ r ∈ (∏ p ∈ S, p).divisors, f r) = _
  rw [← h]
  apply prod_congr rfl
  intro p hp
  change 1 + (Nat.totient p : ℝ)⁻¹ = _
  rw [Nat.totient_prime (hS p hp), Nat.cast_sub (hS p hp).one_le, Nat.cast_one, one_div]

theorem marked_reciprocal_totient_sum (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) {p : ℕ} (hpS : p ∈ S) :
    (∑ r ∈ (∏ q ∈ S, q).divisors.filter (fun r => p ∣ r),
      (Nat.totient r : ℝ)⁻¹) =
      (∑ r ∈ (∏ q ∈ S, q).divisors, (Nat.totient r : ℝ)⁻¹) / (p : ℝ) := by
  let N := ∏ q ∈ S.erase p, q
  have hp := hS p hpS
  have hc : p.Coprime N := by
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes hp (hS q (mem_erase.mp hq).2)).mpr
      (mem_erase.mp hq).1.symm
  have hsplit (f : ℕ → ℝ) :
      (∑ r ∈ (p * N).divisors, f r) =
        (∑ d ∈ N.divisors, f d) + ∑ d ∈ N.divisors, f (p * d) := by
    rw [hc.divisors_mul, sum_map]
    change (∑ q ∈ (p.divisors ×ˢ N.divisors).attach, f (q.val.1 * q.val.2)) = _
    rw [sum_attach (p.divisors ×ˢ N.divisors) (fun q : ℕ × ℕ => f (q.1 * q.2)),
      sum_product, hp.divisors]
    simp [hp.ne_one.symm]
  have hQ : p * N = ∏ q ∈ S, q := mul_prod_erase S (fun q => q) hpS
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  rw [← hQ, sum_filter, hsplit, hsplit, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro d hd
  have hnd : ¬ p ∣ d := hp.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1)
  simp only [ite_eq_right hnd, ite_eq_left (dvd_mul_right p d), zero_add,
    Nat.totient_mul_of_prime_of_not_dvd hp hnd, Nat.cast_mul,
    Nat.cast_sub hp.one_le, Nat.cast_one, mul_inv]
  generalize (Nat.totient d : ℝ)⁻¹ = z
  field

theorem weighted_prime_factor_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    (∑ r ∈ (∏ p ∈ S, p).divisors, (Nat.totient r : ℝ)⁻¹ *
      ∑ p ∈ r.primeFactors.filter P, g p) =
      (∑ r ∈ (∏ p ∈ S, p).divisors, (Nat.totient r : ℝ)⁻¹) *
        ∑ p ∈ S.filter P, g p / (p : ℝ) := by
  have hQ : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hf (r : ℕ) (hr : r ∈ (∏ p ∈ S, p).divisors) :
      r.primeFactors.filter P = (S.filter P).filter (fun p => p ∣ r) := by
    rw [filter_comm, ← Nat.primeFactors_prod hS,
      Nat.primeFactors_filter_dvd_of_dvd hQ (Nat.mem_divisors.mp hr).1]
  calc
    _ = ∑ r ∈ (∏ p ∈ S, p).divisors, ∑ p ∈ S.filter P,
        if p ∣ r then (Nat.totient r : ℝ)⁻¹ * g p else 0 := by
      refine sum_congr rfl fun r hr => ?_
      simp only [hf r hr, sum_filter, mul_sum, mul_ite, mul_zero]
    _ = ∑ p ∈ S.filter P, g p *
        ∑ r ∈ (∏ p ∈ S, p).divisors.filter (fun r => p ∣ r),
          (Nat.totient r : ℝ)⁻¹ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp only [sum_filter, mul_sum, mul_ite, mul_zero, mul_comm]
    _ = _ := by
      conv_rhs => rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [marked_reciprocal_totient_sum S hS (mem_filter.mp hp).1, mul_div_left_comm]

theorem presieve_factor_prime (H : Finset ℕ) (x : ℝ) {p : ℕ}
    (hp : p ∈ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ ∪
      H.biUnion (fun h => H.biUnion (fun k => (Nat.dist h k).primeFactors))) :
    Nat.Prime p := by
  simp only [mem_union, mem_biUnion] at hp
  rcases hp with hp | ⟨h, _, k, _, hp⟩
  · exact Nat.prime_of_mem_primesLE hp
  · exact Nat.prime_of_mem_primeFactors hp

theorem presieving_pos (H : Finset ℕ) (x : ℝ) :
    0 < presievingModulus H x := prod_pos fun _ hp => (presieve_factor_prime H x hp).pos

theorem eventually_prime_dvd_presieving (H : Finset ℕ) {p : ℕ}
    (hp : Nat.Prime p) :
    ∀ᶠ x : ℝ in atTop, p ∣ presievingModulus H x := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_ge_atTop (p : ℝ)]
    with x hx
  unfold presievingModulus
  apply dvd_prod_of_mem (fun q : ℕ => q)
  exact mem_union_left _
    (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hp.ne_zero).mpr hx, hp⟩)

theorem presievingModulus_eventually_eq_primorial (H : Finset ℕ) :
    ∀ᶠ x : ℝ in atTop, presievingModulus H x =
      ∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊, p := by
  let D := H.biUnion (fun h => H.biUnion (fun k => (Nat.dist h k).primeFactors))
  have hD : ∀ᶠ x : ℝ in atTop,
      D ⊆ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ := by
    apply (Filter.eventually_all_finset D).mpr
    intro p hp
    simp only [D, Finset.mem_biUnion] at hp
    rcases hp with ⟨h, _, k, _, hp⟩
    have hp' := Nat.prime_of_mem_primeFactors hp
    filter_upwards [(Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_ge_atTop (p : ℝ)]
      with x hx
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hp'.ne_zero).mpr hx, hp'⟩
  filter_upwards [hD] with x hx
  unfold presievingModulus
  rw [Finset.union_eq_left.mpr hx]

theorem eventually_presieving_factor_lt_rpow (H : Finset ℕ)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop,
      ∀ p ∈ (presievingModulus H x).primeFactors, (p : ℝ) < x ^ a := by
  have hpow := tendsto_rpow_atTop ha
  have hnorm : ∀ᶠ x : ℝ in atTop, 0 < ‖x ^ a‖ :=
    (hpow.eventually_gt_atTop 0).mono fun x hx => hx.trans_le (Real.le_norm_self _)
  have hsmall := (isLittleO_log_rpow_atTop ha).eventuallyLT_norm_of_eventually_pos hnorm
  filter_upwards [hsmall, hpow.eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
    presievingModulus_eventually_eq_primorial H] with x hsmall hpow0 hlog hloglog hW
  intro p hp
  rw [hW, Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primesLE hp)] at hp
  have hple : (p : ℝ) ≤ log (log (log x)) :=
    (Nat.le_floor_iff' (Nat.prime_of_mem_primesLE hp).ne_zero).mp
      (Nat.mem_primesLE.mp hp).1
  have hll : log (log (log x)) ≤ log x :=
    (Real.log_le_self hloglog).trans (Real.log_le_self hlog)
  have hlt : log x < x ^ a :=
    (Real.le_norm_self _).trans_lt (by
      simpa only [Real.norm_of_nonneg hpow0] using hsmall)
  exact hple.trans_lt (hll.trans_lt hlt)

theorem fragment_mass_mul_euler_product (W : ℕ) (R ζ : ℝ) (hW : W ≠ 0)
    (hsub : W.primeFactors ⊆ Nat.primesLE ⌊R ^ ζ⌋₊) :
    harmonicFragmentMass W R ζ *
        (∏ p ∈ Nat.primesLE ⌊R ^ ζ⌋₊, (1 - (p : ℝ)⁻¹)) =
      (Nat.totient W : ℝ) / (W : ℝ) := by
  have hS : ∀ p ∈ fragmentPrimes W R ζ, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hsplit :
      (Nat.primesLE ⌊R ^ ζ⌋₊).filter (fun p => p ∣ W) = W.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hW]
    exact ⟨fun hp => ⟨Nat.prime_of_mem_primesLE hp.1, hp.2⟩,
      fun hp => ⟨hsub (Nat.mem_primeFactors_of_ne_zero hW |>.mpr hp), hp.2⟩⟩
  have htot : (Nat.totient W : ℝ) / (W : ℝ) =
      ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    exact (div_eq_iff (by exact_mod_cast hW)).mpr (by simpa [mul_comm] using h)
  unfold harmonicFragmentMass
  rw [reciprocal_totient_product _ hS,
    ← prod_filter_mul_prod_filter_not (Nat.primesLE ⌊R ^ ζ⌋₊) (fun p => p ∣ W),
    hsplit, htot]
  change (∏ p ∈ fragmentPrimes W R ζ, (1 + 1 / ((p : ℝ) - 1))) *
      ((∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹)) *
        ∏ p ∈ fragmentPrimes W R ζ, (1 - (p : ℝ)⁻¹)) = _
  have hcancel :
      (∏ p ∈ fragmentPrimes W R ζ, (1 + 1 / ((p : ℝ) - 1))) *
        (∏ p ∈ fragmentPrimes W R ζ, (1 - (p : ℝ)⁻¹)) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (hS p hp).one_lt))
    field
  rw [mul_left_comm, hcancel, mul_one]

end PrimeGap186

section
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

theorem PrimeGap186.mem_fragment_divisors_iff
    (W : ℕ) (R ζ : ℝ) (hcap : 1 ≤ R ^ ζ) (r : ℕ) :
    r ∈ (∏ p ∈ PrimeGap186.fragmentPrimes W R ζ, p).divisors ↔
      Squarefree r ∧ Nat.Coprime r W ∧
        (((max 1 (r.primeFactors.sup id) : ℕ) : ℝ) ≤ R ^ ζ) := by
  have hS : ∀ p ∈ PrimeGap186.fragmentPrimes W R ζ, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hQ : (∏ p ∈ PrimeGap186.fragmentPrimes W R ζ, p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  constructor
  · intro hr
    have hsq := (PrimeGap186.squarefree_prime_prod _ hS).squarefree_of_dvd
      (Nat.mem_divisors.mp hr).1
    have hsub : r.primeFactors ⊆ PrimeGap186.fragmentPrimes W R ζ := by
      rw [← Nat.primeFactors_prod hS]
      exact Nat.primeFactors_mono (Nat.mem_divisors.mp hr).1 hQ
    refine ⟨hsq, ?_, ?_⟩
    · apply Nat.coprime_of_dvd
      intro p hp hpr hpW
      exact (mem_filter.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpr, hsq.ne_zero⟩))).2 hpW
    · rw [Nat.cast_max, Nat.cast_one]
      apply max_le hcap
      have hsup : r.primeFactors.sup id ≤ ⌊R ^ ζ⌋₊ :=
        Finset.sup_le fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp (hsub hp)).1).1
      exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (zero_le_one.trans hcap))
  · rintro ⟨hsq, hcop, hmax⟩
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hQ⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply (Nat.prod_primeFactors_dvd_iff hQ).mpr
    rw [Nat.primeFactors_prod hS]
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hple : (p : ℝ) ≤ R ^ ζ :=
      (Nat.cast_le.mpr ((Finset.le_sup (f := id) hp).trans (le_max_right 1 _))).trans hmax
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hprime.ne_zero).mpr hple, hprime⟩,
        hprime.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))⟩

theorem PrimeGap186.harmonic_fragment_mass_eq_product
    (W : ℕ) (R ζ : ℝ) :
    PrimeGap186.harmonicFragmentMass W R ζ =
      ∏ p ∈ PrimeGap186.fragmentPrimes W R ζ, (1 + 1 / ((p : ℝ) - 1)) :=
  PrimeGap186.reciprocal_totient_product _ fun _ hp =>
    Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

theorem PrimeGap186.harmonic_fragment_normalizer_tendsto
    (H : Finset ℕ) (ρ ζ : ℝ) (hρ : 0 < ρ) (hζ : 0 < ζ) :
    Filter.Tendsto
      (fun x : ℝ =>
        PrimeGap186.harmonicFragmentMass (PrimeGap186.presievingModulus H x) (x ^ ρ) ζ /
          PrimeGap186.fragmentNormalization (PrimeGap186.presievingModulus H x) (x ^ ρ))
      Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant * ζ)) := by
  have hR := tendsto_rpow_atTop hρ
  have hT := (tendsto_rpow_atTop hζ).comp hR
  have hlim := ((PrimeGap186.prime_mertens_product_tendsto.comp hT).inv₀
    (Real.exp_ne_zero _)).mul_const ζ
  simp only [Real.exp_neg, inv_inv, Function.comp_def] at hlim
  apply hlim.congr'
  filter_upwards [hR.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℝ),
    PrimeGap186.eventually_presieving_factor_lt_rpow H (ρ * ζ) (mul_pos hρ hζ)] with x hR1 hx hsmall
  have hsub : (PrimeGap186.presievingModulus H x).primeFactors ⊆
      Nat.primesLE ⌊(x ^ ρ) ^ ζ⌋₊ := by
    intro p hp
    have hlt := hsmall p hp
    rw [Real.rpow_mul hx.le] at hlt
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff' (Nat.prime_of_mem_primeFactors hp).ne_zero).mpr hlt.le,
        Nat.prime_of_mem_primeFactors hp⟩
  have hW := PrimeGap186.presieving_pos H x
  have hphi : 0 < (Nat.totient (PrimeGap186.presievingModulus H x) : ℝ) /
      (PrimeGap186.presievingModulus H x : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  have hP : 0 < ∏ p ∈ Nat.primesLE ⌊(x ^ ρ) ^ ζ⌋₊, (1 - (p : ℝ)⁻¹) := by
    apply prod_pos
    intro p hp
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))
  have hm := PrimeGap186.fragment_mass_mul_euler_product
    (PrimeGap186.presievingModulus H x) (x ^ ρ) ζ hW.ne' hsub
  have hm' := (eq_div_iff hP.ne').mpr hm
  rw [hm', PrimeGap186.fragmentNormalization, Real.log_rpow (zero_lt_one.trans hR1)]
  have hlog : 0 < Real.log (x ^ ρ) := Real.log_pos hR1
  field_simp

theorem PrimeGap186.harmonic_small_seed_first_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℕ) (R ζ ε : ℝ),
      1 < R → 0 ≤ ε →
      let Q : ℕ := ∏ p ∈ PrimeGap186.fragmentPrimes W R ζ, p
      let E : ℝ :=
        (∑ r ∈ Q.divisors, (Nat.totient r : ℝ)⁻¹ *
          ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
            Real.log p / Real.log R) /
          PrimeGap186.harmonicFragmentMass W R ζ
      0 ≤ E ∧ E ≤ ε + C / Real.log R := by
  obtain ⟨C, hC, hbound⟩ := PrimeGap186.exists_prime_log_harmonic_bounded_error
  refine ⟨C, hC, ?_⟩
  intro W R ζ ε hR hε
  dsimp only
  let S := PrimeGap186.fragmentPrimes W R ζ
  have hS : ∀ p ∈ S, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hmass : 0 < PrimeGap186.harmonicFragmentMass W R ζ := by
    rw [PrimeGap186.harmonic_fragment_mass_eq_product]
    apply prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
    positivity
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hcap : 1 ≤ R ^ ε := Real.one_le_rpow hR.le hε
  have hE :
      (∑ r ∈ (∏ p ∈ S, p).divisors, (Nat.totient r : ℝ)⁻¹ *
        ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
          Real.log p / Real.log R) / PrimeGap186.harmonicFragmentMass W R ζ =
      (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
        Real.log p / (p : ℝ)) / Real.log R := by
    rw [PrimeGap186.weighted_prime_factor_sum S hS]
    change PrimeGap186.harmonicFragmentMass W R ζ *
      (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
        (Real.log p / Real.log R) / (p : ℝ)) / PrimeGap186.harmonicFragmentMass W R ζ = _
    rw [mul_div_cancel_left₀ _ hmass.ne', sum_div]
    simp_rw [div_right_comm]
  rw [hE]
  have hnonneg (p : ℕ) : 0 ≤ Real.log p / (p : ℝ) :=
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  refine ⟨div_nonneg (sum_nonneg fun p _ => hnonneg p) hlog.le, ?_⟩
  have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε) ⊆ Nat.primesLE ⌊R ^ ε⌋₊ := by
    intro p hp
    have hprime := hS p (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff' hprime.ne_zero).mpr (mem_filter.mp hp).2, hprime⟩
  have hsum :
      (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε), Real.log p / (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE ⌊R ^ ε⌋₊, Real.log p / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hnonneg p
  have htop : (∑ p ∈ Nat.primesLE ⌊R ^ ε⌋₊, Real.log p / (p : ℝ)) ≤
      Real.log (R ^ ε) + C := by
    have hb := (abs_le.mp (hbound (R ^ ε) hcap)).2
    linarith
  calc
    _ ≤ ((Real.log (R ^ ε) + C) / Real.log R) :=
      div_le_div_of_nonneg_right (hsum.trans htop) hlog.le
    _ = _ := by
      rw [Real.log_rpow (zero_lt_one.trans hR)]
      field_simp

theorem PrimeGap186.presieved_prime_square_tail_tendsto
    (H : Finset ℕ) :
    Filter.Tendsto
      (fun x : ℝ => ∑' p : ℕ,
        if Nat.Prime p ∧ ¬ p ∣ PrimeGap186.presievingModulus H x
        then 1 / (p : ℝ) ^ 2 else 0)
      Filter.atTop (nhds 0) := by
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hpoint (p : ℕ) :
      Tendsto (fun x : ℝ =>
        if Nat.Prime p ∧ ¬ p ∣ PrimeGap186.presievingModulus H x then 1 / (p : ℝ) ^ 2 else 0)
        atTop (nhds (0 : ℝ)) := by
    by_cases hp : Nat.Prime p
    · apply tendsto_const_nhds.congr'
      filter_upwards [PrimeGap186.eventually_prime_dvd_presieving H hp] with x hd
      simp [hd]
    · simp [hp]
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ p : ℕ,
      ‖if Nat.Prime p ∧ ¬ p ∣ PrimeGap186.presievingModulus H x then 1 / (p : ℝ) ^ 2 else 0‖ ≤
        1 / (p : ℝ) ^ 2 :=
    Eventually.of_forall fun x p => by
      split_ifs <;> simp
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum hpoint hbound

theorem PrimeGap186.presieved_prime_band_tendsto
    (H : Finset ℕ) (ρ α β : ℝ)
    (hρ : 0 < ρ) (hα : 0 < α) (hαβ : α ≤ β) :
    Filter.Tendsto
      (fun x : ℝ =>
        ∑ p ∈ (PrimeGap186.fragmentPrimes (PrimeGap186.presievingModulus H x) (x ^ ρ) β).filter
          (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)), (p : ℝ)⁻¹)
      Filter.atTop (nhds (Real.log (β / α))) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hR := tendsto_rpow_atTop hρ
  have hA := (tendsto_rpow_atTop hα).comp hR
  have hB := (tendsto_rpow_atTop hβ).comp hR
  have hlim := ((PrimeGap186.prime_second_error_tendsto.comp hB).sub
    (PrimeGap186.prime_second_error_tendsto.comp hA)).add_const (Real.log (β / α))
  simp only [sub_self, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [hR.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℝ),
    PrimeGap186.eventually_presieving_factor_lt_rpow H (ρ * α) (mul_pos hρ hα)] with x hR1 hx hsmall
  have hpow : (x ^ ρ) ^ α ≤ (x ^ ρ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hR1.le hαβ
  have hsmall' : ∀ p ∈ (PrimeGap186.presievingModulus H x).primeFactors,
      (p : ℝ) < (x ^ ρ) ^ α := by
    intro p hp
    simpa only [Real.rpow_mul hx.le] using hsmall p hp
  have hfilter :
      (PrimeGap186.fragmentPrimes (PrimeGap186.presievingModulus H x) (x ^ ρ) β).filter
        (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)) =
      (Nat.primesLE ⌊(x ^ ρ) ^ β⌋₊).filter (fun p => ¬ p ≤ ⌊(x ^ ρ) ^ α⌋₊) := by
    ext p
    simp only [PrimeGap186.fragmentPrimes, mem_filter, not_le,
      Nat.floor_lt (by positivity : 0 ≤ (x ^ ρ) ^ α)]
    constructor
    · rintro ⟨⟨hp, _⟩, hlow⟩
      exact ⟨hp, hlow⟩
    · rintro ⟨hp, hlow⟩
      refine ⟨⟨hp, ?_⟩, hlow⟩
      intro hd
      have hm := (Nat.prime_of_mem_primesLE hp).mem_primeFactors hd
        (PrimeGap186.presieving_pos H x).ne'
      exact (hsmall' p hm).not_ge hlow.le
  have hlowset :
      (Nat.primesLE ⌊(x ^ ρ) ^ β⌋₊).filter
        (fun p => p ≤ ⌊(x ^ ρ) ^ α⌋₊) = Nat.primesLE ⌊(x ^ ρ) ^ α⌋₊ := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    have hfloor := Nat.floor_mono hpow
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hfloor, h.2⟩, h.1⟩⟩
  have hsum := sum_filter_add_sum_filter_not (Nat.primesLE ⌊(x ^ ρ) ^ β⌋₊)
    (fun p => p ≤ ⌊(x ^ ρ) ^ α⌋₊) (fun p => (p : ℝ)⁻¹)
  rw [hlowset] at hsum
  have hlogR : 0 < Real.log (x ^ ρ) := Real.log_pos hR1
  have hlogs :
      Real.log (Real.log ((x ^ ρ) ^ β)) -
        Real.log (Real.log ((x ^ ρ) ^ α)) = Real.log (β / α) := by
    rw [Real.log_rpow (zero_lt_one.trans hR1), Real.log_rpow (zero_lt_one.trans hR1),
      Real.log_mul hβ.ne' hlogR.ne', Real.log_mul hα.ne' hlogR.ne',
      Real.log_div hβ.ne' hα.ne']
    ring
  rw [hfilter]
  dsimp only [Function.comp_def, PrimeGap186.primeSecondError]
  linarith

end

namespace PrimeGap186

section
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

noncomputable def primeLogConfiguration (R : ℝ) (r : ℕ) : FiniteMeasure ℝ :=
  ∑ p ∈ r.primeFactors,
    let u : ℝ := Real.log p / Real.log R
    let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
    u.toNNReal • atom

noncomputable def harmonicConfigurationMass (W : ℕ) (R ζ : ℝ) :
    FiniteMeasure (FiniteMeasure ℝ) :=
  ∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors,
    let atom : FiniteMeasure (FiniteMeasure ℝ) :=
      ⟨Measure.dirac (primeLogConfiguration R r), inferInstance⟩
    ((Nat.totient r : ℝ)⁻¹).toNNReal • atom

theorem integral_prime_log_configuration (R : ℝ) (r : ℕ)
    (hR : 1 < R) (h : ℝ → ℝ) :
    (∫ u, h u ∂(primeLogConfiguration R r : Measure ℝ)) =
      ∑ p ∈ r.primeFactors, (Real.log p / Real.log R) *
        h (Real.log p / Real.log R) := by
  unfold primeLogConfiguration
  rw [FiniteMeasure.toMeasure_sum]
  change (∫ u, h u ∂∑ p ∈ r.primeFactors,
    (Real.log p / Real.log R).toNNReal • Measure.dirac (Real.log p / Real.log R)) = _
  rw [integral_finsetSum_measure
    (fun _ _ => (integrable_dirac (by finiteness)).smul_measure_nnreal)]
  apply sum_congr rfl
  intro p _
  change (∫ u, h u ∂((Real.log p / Real.log R).toNNReal •
    Measure.dirac (Real.log p / Real.log R))) = _
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg hR.le))]

theorem reciprocal_totient_prime_factor_product (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (g : ℕ → ℝ) :
    (∑ r ∈ (∏ p ∈ S, p).divisors,
      (Nat.totient r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, g p) =
        ∏ p ∈ S, (1 + g p / ((p : ℝ) - 1)) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (Nat.totient n : ℝ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m n} hmn => ?_⟩
    simp [f, Nat.totient_mul hmn, mul_comm]
  have hprod :=
    (hf.pmul (IsMultiplicative.prodPrimeFactors g)).prodPrimeFactors_one_add_of_squarefree
      (squarefree_prime_prod S hS)
  rw [Nat.primeFactors_prod hS] at hprod
  calc
    _ = ∑ r ∈ (∏ p ∈ S, p).divisors,
        f.pmul (ArithmeticFunction.prodPrimeFactors g) r := by
      apply sum_congr rfl
      intro r hr
      rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply
        (Nat.pos_of_mem_divisors hr).ne']
      rfl
    _ = ∏ p ∈ S, (1 + f.pmul (ArithmeticFunction.prodPrimeFactors g) p) :=
      hprod.symm
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply
        (hS p hp).ne_zero, (hS p hp).primeFactors, prod_singleton]
      change 1 + (Nat.totient p : ℝ)⁻¹ * g p = _
      rw [Nat.totient_prime (hS p hp), Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
      ring

theorem harmonic_fragment_mass_pos (W : ℕ) (R ζ : ℝ) :
    0 < harmonicFragmentMass W R ζ := by
  rw [harmonic_fragment_mass_eq_product]
  apply prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt
  positivity

theorem sum_prime_divisors_eq_sum_bool {A : Type*} [AddCommMonoid A]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (f : ℕ → A) :
    (∑ r ∈ (∏ p ∈ S, p).divisors, f r) =
      ∑ b : S → Bool, f (∏ p : S, if b p then p.val else 1) := by
  classical
  let q (b : S → Bool) : ℕ := ∏ p : S, if b p then p.val else 1
  have hQ := (squarefree_prime_prod S hS).ne_zero
  have hq (b : S → Bool) : q b ∣ ∏ p ∈ S, p := by
    rw [← prod_coe_sort S (fun p : ℕ => p)]
    exact prod_dvd_prod_of_dvd _ _ fun p _ => by split_ifs <;> simp
  have hprime (b : S → Bool) (p : S) : p.val ∣ q b ↔ b p = true := by
    rw [(hS p.val p.property).prime.dvd_finsetProd_iff]
    simp [apply_ite (fun n => p.val ∣ n), (hS p.val p.property).not_dvd_one,
      fun a : S => (hS a.val a.property).dvd_iff_eq (hS p.val p.property).ne_one]
  have hrecover (r : ℕ) (hr : r ∈ (∏ p ∈ S, p).divisors) :
      q (fun p => decide (p.val ∣ r)) = r := by
    calc
      _ = ∏ p ∈ S.filter (fun p => p ∣ r), p := by
        simp only [q, prod_filter, decide_eq_true_eq]
        exact prod_coe_sort S (fun p : ℕ => if p ∣ r then p else 1)
      _ = ∏ p ∈ r.primeFactors, p := by
        rw [← Nat.primeFactors_prod hS,
          Nat.primeFactors_filter_dvd_of_dvd hQ (Nat.mem_divisors.mp hr).1]
      _ = r := Nat.prod_primeFactors_of_squarefree
        ((squarefree_prime_prod S hS).squarefree_of_dvd
          (Nat.mem_divisors.mp hr).1)
  refine sum_bij' (fun r _ p => decide (p.val ∣ r)) (fun b _ => q b)
    (fun _ _ => mem_univ _) (fun b _ => Nat.mem_divisors.mpr ⟨hq b, hQ⟩)
    hrecover ?_ ?_
  · intro b _
    funext p
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hprime b p
  · intro r hr
    exact congrArg f (hrecover r hr).symm

theorem harmonic_configuration_mass_eq_bernoulli
    (W : ℕ) (R ζ : ℝ) :
    let S := fragmentPrimes W R ζ
    (harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ)) =
      ENNReal.ofReal (harmonicFragmentMass W R ζ) •
        Measure.map
          (fun b : S → Bool =>
            primeLogConfiguration R (∏ p : S, if b p then p.val else 1))
          (Measure.pi (fun p : S =>
            ProbabilityTheory.bernoulliMeasure true false
              (Set.projIcc 0 1 zero_le_one ((p.val : ℝ)⁻¹)))) := by
  classical
  let S := fragmentPrimes W R ζ
  let q (b : S → Bool) : ℕ := ∏ p : S, if b p then p.val else 1
  let μ : Measure (S → Bool) := Measure.pi (fun p : S =>
    ProbabilityTheory.bernoulliMeasure true false
      (Set.projIcc 0 1 zero_le_one ((p.val : ℝ)⁻¹)))
  let F (b : S → Bool) := primeLogConfiguration R (q b)
  have hS : ∀ p ∈ S, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hp01 (p : S) : (p.val : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    have hp1 : 1 ≤ (p.val : ℝ) := by exact_mod_cast (hS p.val p.property).one_le
    exact ⟨by positivity, inv_le_one_of_one_le₀ hp1⟩
  let f : ArithmeticFunction ℝ := ⟨fun n => (Nat.totient n : ℝ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m n} hmn => ?_⟩
    simp [f, Nat.totient_mul hmn, mul_comm]
  have htot (b : S → Bool) :
      (Nat.totient (q b) : ℝ)⁻¹ =
        ∏ p : S, if b p then ((p.val : ℝ) - 1)⁻¹ else 1 := by
    change f (∏ p : S, if b p then p.val else 1) = _
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ hf univ]
    · apply prod_congr rfl
      intro p _
      cases b p <;> simp [f, Nat.totient_prime (hS p.val p.property),
        Nat.cast_sub (hS p.val p.property).one_le]
    · intro p _ a _ hpa
      change Nat.Coprime (if b p then p.val else 1) (if b a then a.val else 1)
      split_ifs
      · exact (Nat.coprime_primes (hS p.val p.property) (hS a.val a.property)).mpr
          (fun h => hpa (Subtype.ext h))
      all_goals simp
  have hreal (b : S → Bool) :
      harmonicFragmentMass W R ζ *
          (∏ p : S, if b p then (p.val : ℝ)⁻¹ else 1 - (p.val : ℝ)⁻¹) =
        (Nat.totient (q b) : ℝ)⁻¹ := by
    rw [htot, harmonic_fragment_mass_eq_product,
      ← prod_coe_sort S (fun p : ℕ => 1 + 1 / ((p : ℝ) - 1)), ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast (hS p.val p.property).ne_zero
    have hp1 : (p.val : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by
      exact_mod_cast (hS p.val p.property).one_lt))
    split_ifs <;> field
  have hprob (p : S) (v : Bool) :
      ProbabilityTheory.bernoulliMeasure true false
          (Set.projIcc 0 1 zero_le_one ((p.val : ℝ)⁻¹)) {v} =
        ENNReal.ofReal (if v then (p.val : ℝ)⁻¹ else 1 - (p.val : ℝ)⁻¹) := by
    rw [Set.projIcc_of_mem zero_le_one (hp01 p),
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
    cases v <;> simp [ENNReal.coe_nnreal_eq]
  have hweight (b : S → Bool) :
      ENNReal.ofReal (harmonicFragmentMass W R ζ) * μ {b} =
        ENNReal.ofReal (Nat.totient (q b) : ℝ)⁻¹ := by
    change ENNReal.ofReal (harmonicFragmentMass W R ζ) *
      (Measure.pi _ {b}) = _
    rw [Measure.pi_singleton]
    simp_rw [hprob]
    rw [← ENNReal.ofReal_prod_of_nonneg]
    · rw [← ENNReal.ofReal_mul (harmonic_fragment_mass_pos W R ζ).le, hreal]
    · intro p _
      cases b p
      · exact sub_nonneg.mpr (hp01 p).2
      · exact (hp01 p).1
  have hF : Measurable F := measurable_of_countable F
  have hmap : Measure.map F μ = ∑ b : S → Bool, μ {b} • Measure.dirac (F b) := by
    conv_lhs => rw [← Measure.sum_smul_dirac μ, Measure.sum_fintype]
    simp only [Measure.map_finset_sum' hF.aemeasurable, Measure.map_smul _ hF.aemeasurable,
      Measure.map_dirac' hF]
  change (harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ)) =
    ENNReal.ofReal (harmonicFragmentMass W R ζ) • Measure.map F μ
  rw [hmap, smul_sum]
  unfold harmonicConfigurationMass
  rw [FiniteMeasure.toMeasure_sum, sum_prime_divisors_eq_sum_bool S hS]
  apply sum_congr rfl
  intro b _
  change ENNReal.ofReal (Nat.totient (q b) : ℝ)⁻¹ • Measure.dirac (F b) =
    ENNReal.ofReal (harmonicFragmentMass W R ζ) • (μ {b} • Measure.dirac (F b))
  rw [smul_smul, hweight]

theorem harmonic_fragment_laplace_eq_product
    (W : ℕ) (R ζ : ℝ) (hR : 1 < R) (h : ℝ → ℝ) :
    (∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors,
        (Nat.totient r : ℝ)⁻¹ *
          Real.exp (-(∫ u, h u ∂(primeLogConfiguration R r : Measure ℝ)))) /
        harmonicFragmentMass W R ζ =
      ∏ p ∈ fragmentPrimes W R ζ,
        (1 + (Real.exp (-(Real.log p / Real.log R) *
          h (Real.log p / Real.log R)) - 1) / (p : ℝ)) := by
  have hS : ∀ p ∈ fragmentPrimes W R ζ, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  simp_rw [integral_prime_log_configuration R _ hR h,
    ← sum_neg_distrib, Real.exp_sum, neg_mul]
  rw [reciprocal_totient_prime_factor_product _ hS _,
    harmonic_fragment_mass_eq_product, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (hS p hp).one_lt)
  have hpden : 1 + 1 / ((p : ℝ) - 1) ≠ 0 := ne_of_gt (by positivity)
  field

theorem integral_harmonic_configuration_mass (W : ℕ) (R ζ : ℝ)
    (f : FiniteMeasure ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ c, f c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) =
      ∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors,
        (Nat.totient r : ℝ)⁻¹ * f (primeLogConfiguration R r) := by
  unfold harmonicConfigurationMass
  rw [FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · apply sum_congr rfl
    intro r _
    change (∫ c, f c ∂(((Nat.totient r : ℝ)⁻¹).toNNReal •
      Measure.dirac (primeLogConfiguration R r))) = _
    rw [integral_smul_nnreal_measure, integral_dirac' _ _ hf, NNReal.smul_def,
      smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg _))]
  · intro r _
    exact (integrable_dirac' hf (by finiteness)).smul_measure_nnreal

theorem integral_logarithmic_band_substitution (R α β s : ℝ)
    (hR : 1 < R) (hα : 0 < α) (hαβ : α ≤ β) :
    (∫ t in R ^ α..R ^ β,
      (Real.exp (-s * (Real.log t / Real.log R)) - 1) / (t * Real.log t)) =
        ∫ u in α..β, (Real.exp (-s * u) - 1) / u := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hAB : R ^ α ≤ R ^ β := Real.rpow_le_rpow_of_exponent_le hR.le hαβ
  let f : ℝ → ℝ := fun t => Real.log t / Real.log R
  let fp : ℝ → ℝ := fun t => t⁻¹ / Real.log R
  let g : ℝ → ℝ := fun u => (Real.exp (-s * u) - 1) / u
  have ht_one {t : ℝ} (ht : t ∈ Set.uIcc (R ^ α) (R ^ β)) : 1 < t := by
    rw [Set.uIcc_of_le hAB] at ht
    exact (Real.one_lt_rpow hR hα).trans_le ht.1
  have hf : ∀ t ∈ Set.uIcc (R ^ α) (R ^ β), HasDerivAt f (fp t) t := by
    intro t ht
    exact (Real.hasDerivAt_log (zero_lt_one.trans (ht_one ht)).ne').div_const _
  have hfp : ContinuousOn fp (Set.uIcc (R ^ α) (R ^ β)) :=
    (continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans (ht_one ht)).ne')).div_const _
  have hg : ContinuousOn g (f '' Set.uIcc (R ^ α) (R ^ β)) := by
    refine ((continuousOn_id.const_mul (-s)).rexp.sub continuousOn_const).div
      continuousOn_id ?_
    rintro u ⟨t, ht, rfl⟩
    exact (div_pos (Real.log_pos (ht_one ht)) hlogR).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := R ^ α) (b := R ^ β) (f := f) (f' := fp) (g := g) hf hfp hg
  have hleft :
      (∫ t in R ^ α..R ^ β,
        (Real.exp (-s * (Real.log t / Real.log R)) - 1) / (t * Real.log t)) =
      ∫ t in R ^ α..R ^ β, (g ∘ f) t * fp t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (ht_one ht)
    have hlogt : 0 < Real.log t := Real.log_pos (ht_one ht)
    dsimp only [Function.comp_def, f, fp, g]
    field_simp [ht0.ne', hlogt.ne', hlogR.ne']
  exact hleft.trans (by
    simpa only [f, g, Real.log_rpow hR0, mul_div_cancel_right₀ _ hlogR.ne'] using hsub)

theorem harmonic_band_laplace_eq_product (W : ℕ) (R ζ α β s : ℝ)
    (hR : 1 < R) (hβζ : β ≤ ζ) :
    (∫ c : FiniteMeasure ℝ,
        Real.exp (-s * ((c.restrict (Set.Ioc α β)).mass : ℝ))
        ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
      harmonicFragmentMass W R ζ =
        ∏ p ∈ (fragmentPrimes W R β).filter (fun p : ℕ => R ^ α < (p : ℝ)),
          (1 + (Real.exp (-s * (Real.log p / Real.log R)) - 1) / (p : ℝ)) := by
  classical
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  let h : ℝ → ℝ := (Set.Ioc α β).indicator (fun _ => s)
  have hI (c : FiniteMeasure ℝ) :
      (∫ u, h u ∂(c : Measure ℝ)) = s * ((c.restrict (Set.Ioc α β)).mass : ℝ) := by
    simp [h, integral_indicator_const s measurableSet_Ioc,
      FiniteMeasure.restrict_mass, mul_comm]
  have hfilter :
      (fragmentPrimes W R ζ).filter (fun p : ℕ =>
        α < Real.log p / Real.log R ∧ Real.log p / Real.log R ≤ β) =
      (fragmentPrimes W R β).filter (fun p : ℕ => R ^ α < (p : ℝ)) := by
    ext p
    by_cases hp : p.Prime
    · have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      simp only [fragmentPrimes, mem_filter, Nat.mem_primesLE, hp, and_true,
        Nat.le_floor_iff' hp.ne_zero, Real.le_rpow_iff_log_le hp0 hR0,
        Real.rpow_lt_iff_lt_log hR0 hp0, lt_div_iff₀ hlogR, div_le_iff₀ hlogR]
      constructor
      · rintro ⟨⟨_, hW⟩, hl, hu⟩
        exact ⟨⟨hu, hW⟩, hl⟩
      · rintro ⟨⟨hu, hW⟩, hl⟩
        exact ⟨⟨hu.trans (mul_le_mul_of_nonneg_right hβζ hlogR.le), hW⟩, hl, hu⟩
    · simp [fragmentPrimes, Nat.mem_primesLE, hp]
  calc
    _ = (∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors,
        (Nat.totient r : ℝ)⁻¹ *
          Real.exp (-(∫ u, h u ∂(primeLogConfiguration R r : Measure ℝ)))) /
        harmonicFragmentMass W R ζ := by
      rw [integral_harmonic_configuration_mass _ _ _ _
        (by
          have hm : Measurable (fun c : FiniteMeasure ℝ =>
              ((c : Measure ℝ) (Set.Ioc α β)).toReal) :=
            ((Measure.measurable_coe measurableSet_Ioc).comp
              measurable_subtype_coe).ennreal_toReal
          simpa only [FiniteMeasure.restrict_mass, FiniteMeasure.coeFn_def,
            ENNReal.coe_toNNReal_eq_toReal] using
              (hm.const_mul (-s)).exp.stronglyMeasurable)]
      simp only [hI, neg_mul]
    _ = ∏ p ∈ fragmentPrimes W R ζ,
        (1 + (Real.exp (-(Real.log p / Real.log R) *
          h (Real.log p / Real.log R)) - 1) / (p : ℝ)) :=
      harmonic_fragment_laplace_eq_product W R ζ hR h
    _ = ∏ p ∈ (fragmentPrimes W R ζ).filter (fun p : ℕ =>
        α < Real.log p / Real.log R ∧ Real.log p / Real.log R ≤ β),
        (1 + (Real.exp (-s * (Real.log p / Real.log R)) - 1) / (p : ℝ)) := by
      rw [prod_filter]
      apply prod_congr rfl
      intro p _
      by_cases hp : α < Real.log p / Real.log R ∧ Real.log p / Real.log R ≤ β
      · simp [h, hp, mul_comm]
      · simp [h, hp]
    _ = _ := by rw [hfilter]

theorem prime_band_abel_identity (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (f fp : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (fp t) t)
    (hfp : ContinuousOn fp (Set.Icc a b)) :
    (∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)),
      f p / (p : ℝ)) - (∫ t in a..b, f t / (t * Real.log t)) =
      f b * primeSecondError b - f a * primeSecondError a -
        ∫ t in a..b, fp t * primeSecondError t := by
  classical
  let c : ℕ → ℝ := fun n => if n.Prime then (n : ℝ)⁻¹ else 0
  let g : ℝ → ℝ := fun t => Real.log (Real.log t) + primeMertensConstant
  let gp : ℝ → ℝ := fun t => t⁻¹ / Real.log t
  have ha0 : 0 ≤ a := by linarith
  have ht1 {t : ℝ} (ht : t ∈ Set.Icc a b) : 1 < t := by
    have := ht.1
    linarith
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    continuousOn_id.log (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')
  have hg : ContinuousOn g (Set.Icc a b) :=
    (hlog.log (fun _ ht => (Real.log_pos (ht1 ht)).ne')).add_const _
  have hgp : ContinuousOn gp (Set.Icc a b) :=
    (continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')).div
      hlog (fun _ ht => (Real.log_pos (ht1 ht)).ne')
  have hgderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (gp t) t := by
    intro t ht
    exact ((Real.hasDerivAt_log (zero_lt_one.trans (ht1 ht)).ne').log
      (Real.log_pos (ht1 ht)).ne').add_const _
  have hderiv : IntegrableOn (deriv f) (Set.Icc a b) :=
    hfp.integrableOn_Icc.congr_fun (fun t ht => (hf t ht).deriv.symm) measurableSet_Icc
  have hc (t : ℝ) :
      (∑ n ∈ Icc 0 ⌊t⌋₊, c n) =
        ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹ := by
    simp only [Nat.primesLE_eq_filter_Icc_zero, sum_filter, c]
  have hset :
      (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)) =
        (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, Nat.floor_lt ha0]
    tauto
  have hsum :
      (∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)),
        f p / (p : ℝ)) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n := by
    rw [hset, sum_filter]
    simp only [c, mul_ite, mul_zero, div_eq_mul_inv]
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha0 hab
    (fun t ht => (hf t ht).differentiableAt) hderiv
  rw [← hsum, ← intervalIntegral.integral_of_le hab] at hAbel
  simp only [hc] at hAbel
  have hAbel' :
      (∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)),
        f p / (p : ℝ)) =
      f b * (∑ p ∈ Nat.primesLE ⌊b⌋₊, (p : ℝ)⁻¹) -
        f a * (∑ p ∈ Nat.primesLE ⌊a⌋₊, (p : ℝ)⁻¹) -
        ∫ t in a..b, fp t * ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹ := by
    rw [hAbel]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only
    rw [(hf t ht).deriv]
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hf t (by rwa [Set.uIcc_of_le hab] at ht))
    (fun t ht => hgderiv t (by rwa [Set.uIcc_of_le hab] at ht))
    (hfp.intervalIntegrable_of_Icc hab) (hgp.intervalIntegrable_of_Icc hab)
  have hbase : (∫ t in a..b, f t / (t * Real.log t)) =
      ∫ t in a..b, f t * gp t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [gp]
    ring
  have hS : IntervalIntegrable
      (fun t => fp t * ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [hc] using integrableOn_mul_sum_Icc c (m := 0) ha0 hfp.integrableOn_Icc
  have hG : IntervalIntegrable (fun t => fp t * g t) volume a b :=
    (hfp.mul hg).intervalIntegrable_of_Icc hab
  have hE :
      (∫ t in a..b, fp t * primeSecondError t) =
      (∫ t in a..b, fp t * ∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) -
        ∫ t in a..b, fp t * g t := by
    rw [← intervalIntegral.integral_sub hS hG]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [primeSecondError, g]
    ring
  rw [hAbel', hbase, hIBP, hE]
  dsimp only [primeSecondError, g]
  ring

theorem prime_band_exponential_error (α β s : ℝ)
    (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 < R → 2 ≤ R ^ α →
      |(∑ p ∈ (Nat.primesLE ⌊R ^ β⌋₊).filter
          (fun p : ℕ => R ^ α < (p : ℝ)),
          (Real.exp (-s * (Real.log p / Real.log R)) - 1) / (p : ℝ)) -
        ∫ u in α..β, (Real.exp (-s * u) - 1) / u| ≤ C / Real.log R := by
  obtain ⟨C, hC, herror⟩ := prime_second_error_bounded
  let K : ℝ := Real.exp (|s| * β) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hβ : 0 < β := hα.trans_le hαβ
  have hlogβα : 0 ≤ Real.log (β / α) :=
    Real.log_nonneg ((one_le_div hα).mpr hαβ)
  refine ⟨2 * K * C / α + |s| * K * C * Real.log (β / α), by positivity,
    fun R hR hA => ?_⟩
  let A : ℝ := R ^ α
  let B : ℝ := R ^ β
  let f : ℝ → ℝ := fun t => Real.exp (-s * (Real.log t / Real.log R)) - 1
  let fp : ℝ → ℝ := fun t =>
    Real.exp (-s * (Real.log t / Real.log R)) * (-s * (t⁻¹ / Real.log R))
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hR.le hαβ
  have ht1 {t : ℝ} (ht : t ∈ Set.Icc A B) : 1 < t := by
    have := ht.1
    change R ^ α ≤ t at this
    linarith
  have hlogc : ContinuousOn Real.log (Set.Icc A B) :=
    continuousOn_id.log (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')
  have hf : ∀ t ∈ Set.Icc A B, HasDerivAt f (fp t) t := by
    intro t ht
    exact ((((Real.hasDerivAt_log (zero_lt_one.trans (ht1 ht)).ne').div_const
      (Real.log R)).const_mul (-s)).exp).sub_const 1
  have hfp : ContinuousOn fp (Set.Icc A B) :=
    ((hlogc.div_const _).const_mul (-s)).rexp.mul
      (((continuousOn_id.inv₀
        (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')).div_const _).const_mul (-s))
  have hkernel : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc A B) :=
    (continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')).div
      hlogc (fun _ ht => (Real.log_pos (ht1 ht)).ne')
  have hexp {t : ℝ} (ht : t ∈ Set.Icc A B) :
      Real.exp (-s * (Real.log t / Real.log R)) ≤ Real.exp (|s| * β) := by
    have hu0 : 0 ≤ Real.log t / Real.log R :=
      (div_pos (Real.log_pos (ht1 ht)) hlogR).le
    have huβ : Real.log t / Real.log R ≤ β := by
      apply (div_le_iff₀ hlogR).mpr
      have hl := Real.log_le_log (zero_lt_one.trans (ht1 ht)) ht.2
      simpa only [B, Real.log_rpow hR0] using hl
    exact Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (neg_le_abs s) hu0).trans
        (mul_le_mul_of_nonneg_left huβ (abs_nonneg s)))
  have hfbound {t : ℝ} (ht : t ∈ Set.Icc A B) : |f t| ≤ K := by
    calc
      |f t| ≤ |Real.exp (-s * (Real.log t / Real.log R))| + |(1 : ℝ)| := abs_sub _ _
      _ = Real.exp (-s * (Real.log t / Real.log R)) + 1 := by
        rw [Real.abs_exp, abs_one]
      _ ≤ K := add_le_add (hexp ht) le_rfl
  have he {t : ℝ} (ht : t ∈ Set.Icc A B) :
      |primeSecondError t| ≤ C / (α * Real.log R) := by
    have hAt : 2 ≤ t := hA.trans ht.1
    apply (herror t hAt).trans
    apply div_le_div_of_nonneg_left hC.le (mul_pos hα hlogR)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hR0 α) ht.1
    simpa only [A, Real.log_rpow hR0] using hl
  have hkerIntegral :
      (∫ t in A..B, t⁻¹ / Real.log t) = Real.log (β / α) := by
    rw [integral_inv_div_log (ht1 ⟨le_rfl, hAB⟩)
      (ht1 ⟨hAB, le_rfl⟩)]
    dsimp only [A, B]
    rw [Real.log_rpow hR0, Real.log_rpow hR0,
      Real.log_mul hβ.ne' hlogR.ne', Real.log_mul hα.ne' hlogR.ne',
      Real.log_div hβ.ne' hα.ne']
    ring
  have hint :
      |∫ t in A..B, fp t * primeSecondError t| ≤
        (|s| * K * C / Real.log R) * Real.log (β / α) := by
    calc
      _ ≤ ∫ t in A..B, (|s| * K * C / Real.log R) * (t⁻¹ / Real.log t) := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hAB
          (Filter.Eventually.of_forall ?_)
          ((hkernel.intervalIntegrable_of_Icc hAB).const_mul _)
        intro t ht
        have hti : t ∈ Set.Icc A B := ⟨ht.1.le, ht.2⟩
        have ht0 : 0 < t := zero_lt_one.trans (ht1 hti)
        have hlogt : 0 < Real.log t := Real.log_pos (ht1 hti)
        have hfpabs :
            |fp t| = Real.exp (-s * (Real.log t / Real.log R)) *
              (|s| * (t⁻¹ / Real.log R)) := by
          dsimp only [fp]
          rw [abs_mul, Real.abs_exp, abs_mul, abs_neg,
            abs_div, abs_inv, abs_of_pos ht0, abs_of_pos hlogR]
        rw [Real.norm_eq_abs, abs_mul, hfpabs]
        calc
          _ ≤ (K * (|s| * (t⁻¹ / Real.log R))) * (C / Real.log t) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                ((hexp hti).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
              (herror t (hA.trans hti.1)) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, hkerIntegral]
  have hsub :
      (∫ t in A..B, f t / (t * Real.log t)) =
        ∫ u in α..β, (Real.exp (-s * u) - 1) / u :=
    integral_logarithmic_band_substitution R α β s hR hα hαβ
  have hid := prime_band_abel_identity A B hA hAB f fp hf hfp
  rw [hsub] at hid
  change |(∑ p ∈ (Nat.primesLE ⌊B⌋₊).filter (fun p : ℕ => A < (p : ℝ)),
    f p / (p : ℝ)) - ∫ u in α..β, (Real.exp (-s * u) - 1) / u| ≤ _
  rw [hid]
  calc
    _ ≤ |f B * primeSecondError B| + |f A * primeSecondError A| +
        |∫ t in A..B, fp t * primeSecondError t| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ K * (C / (α * Real.log R)) + K * (C / (α * Real.log R)) +
        (|s| * K * C / Real.log R) * Real.log (β / α) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (add_le_add
          (mul_le_mul (hfbound ⟨hAB, le_rfl⟩) (he ⟨hAB, le_rfl⟩)
            (abs_nonneg _) hK.le)
          (mul_le_mul (hfbound ⟨le_rfl, hAB⟩) (he ⟨le_rfl, hAB⟩)
            (abs_nonneg _) hK.le)) hint
    _ = _ := by ring

theorem presieved_prime_exponential_band_tendsto
    (H : Finset ℕ) (ρ α β s : ℝ)
    (hρ : 0 < ρ) (hα : 0 < α) (hαβ : α ≤ β) :
    Tendsto
      (fun x : ℝ =>
        ∑ p ∈ (fragmentPrimes (presievingModulus H x) (x ^ ρ) β).filter
          (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)),
          (Real.exp (-s * (Real.log p / Real.log (x ^ ρ))) - 1) / (p : ℝ))
      atTop (nhds (∫ u in α..β, (Real.exp (-s * u) - 1) / u)) := by
  obtain ⟨C, _, hbound⟩ := prime_band_exponential_error α β s hα hαβ
  have hR := tendsto_rpow_atTop hρ
  have hA := (tendsto_rpow_atTop hα).comp hR
  let I : ℝ := ∫ u in α..β, (Real.exp (-s * u) - 1) / u
  have he :
      Tendsto
        (fun x : ℝ =>
          (∑ p ∈ (Nat.primesLE ⌊(x ^ ρ) ^ β⌋₊).filter
            (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)),
            (Real.exp (-s * (Real.log p / Real.log (x ^ ρ))) - 1) / (p : ℝ)) - I)
        atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [hR.eventually_gt_atTop 1, hA.eventually_ge_atTop 2] with x hx hAx
      exact hbound (x ^ ρ) hx hAx
    · simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_def, mul_zero] using
        (tendsto_log_atTop.comp hR).inv_tendsto_atTop.const_mul C
  have hlim := he.add_const I
  simp only [zero_add, sub_add_cancel] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_presieving_factor_lt_rpow H (ρ * α) (mul_pos hρ hα)] with x hx hsmall
  have hsmall' : ∀ p ∈ (presievingModulus H x).primeFactors,
      (p : ℝ) < (x ^ ρ) ^ α := by
    intro p hp
    simpa only [Real.rpow_mul hx.le] using hsmall p hp
  have hset :
      (fragmentPrimes (presievingModulus H x) (x ^ ρ) β).filter
        (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)) =
      (Nat.primesLE ⌊(x ^ ρ) ^ β⌋₊).filter
        (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)) := by
    ext p
    simp only [fragmentPrimes, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hlow⟩
      exact ⟨hp, hlow⟩
    · rintro ⟨hp, hlow⟩
      refine ⟨⟨hp, ?_⟩, hlow⟩
      intro hd
      have hm := (Nat.prime_of_mem_primesLE hp).mem_primeFactors hd (presieving_pos H x).ne'
      exact (hsmall' p hm).not_ge hlow.le
  rw [hset]

theorem presieved_prime_band_product_tendsto
    (H : Finset ℕ) (ρ α β s : ℝ)
    (hρ : 0 < ρ) (hα : 0 < α) (hαβ : α ≤ β) :
    Tendsto
      (fun x : ℝ =>
        ∏ p ∈ (fragmentPrimes (presievingModulus H x) (x ^ ρ) β).filter
          (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ)),
          (1 + (Real.exp (-s * (Real.log p / Real.log (x ^ ρ))) - 1) / (p : ℝ)))
      atTop (nhds (Real.exp (∫ u in α..β, (Real.exp (-s * u) - 1) / u))) := by
  classical
  let S (x : ℝ) :=
    (fragmentPrimes (presievingModulus H x) (x ^ ρ) β).filter
      (fun p : ℕ => (x ^ ρ) ^ α < (p : ℝ))
  let z (x : ℝ) (p : ℕ) :=
    (Real.exp (-s * (Real.log p / Real.log (x ^ ρ))) - 1) / (p : ℝ)
  let T (x : ℝ) (p : ℕ) :=
    if Nat.Prime p ∧ ¬p ∣ presievingModulus H x then 1 / (p : ℝ) ^ 2 else 0
  let K : ℝ := Real.exp (|s| * β) + 1
  let C : ℝ := 2 * K ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hTnonneg (x : ℝ) (p : ℕ) : 0 ≤ T x p := by
    dsimp only [T]
    positivity
  have hTsummable (x : ℝ) : Summable (T x) := by
    exact (Real.summable_one_div_nat_pow.mpr
      (by norm_num : 1 < (2 : ℕ))).summable_of_eq_zero_or_self
      (fun p => by dsimp only [T]; split_ifs <;> simp)
  have hrem (a : ℝ) (ha : |a| ≤ (1 : ℝ) / 2) :
      |Real.log (1 + a) - a| ≤ 2 * a ^ 2 := by
    have hseries :=
      Real.abs_log_sub_add_sum_range_le (x := -a) (by rw [abs_neg]; linarith) 1
    calc
      _ ≤ a ^ 2 / (1 - |a|) := by
        simpa [sub_eq_add_neg, add_comm] using hseries
      _ ≤ a ^ 2 / ((1 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by norm_num) (by linarith)
      _ = _ := by ring
  have hR := tendsto_rpow_atTop hρ
  have hA := (tendsto_rpow_atTop hα).comp hR
  have hbound :
      ∀ᶠ x : ℝ in atTop,
        |(∑ p ∈ S x, Real.log (1 + z x p)) - ∑ p ∈ S x, z x p| ≤
          C * ∑' p : ℕ, T x p := by
    filter_upwards [hR.eventually_gt_atTop 1, hA.eventually_gt_atTop (2 * K)]
      with x hx hsmall
    have hlogR : 0 < Real.log (x ^ ρ) := Real.log_pos hx
    have hpoint (p : ℕ) (hp : p ∈ S x) :
        |Real.log (1 + z x p) - z x p| ≤ C * T x p := by
      rcases mem_filter.mp hp with ⟨hfrag, hlow⟩
      rcases mem_filter.mp hfrag with ⟨hpB, hndvd⟩
      have hprime := Nat.prime_of_mem_primesLE hpB
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
      have hpupper : (p : ℝ) ≤ (x ^ ρ) ^ β :=
        (Nat.le_floor_iff' hprime.ne_zero).mp (Nat.mem_primesLE.mp hpB).1
      have hu0 : 0 ≤ Real.log p / Real.log (x ^ ρ) :=
        (div_pos (Real.log_pos hp1) hlogR).le
      have huβ : Real.log p / Real.log (x ^ ρ) ≤ β := by
        apply (div_le_iff₀ hlogR).mpr
        have hl := Real.log_le_log hp0 hpupper
        simpa only [Real.log_rpow (zero_lt_one.trans hx)] using hl
      have hnumerator :
          |Real.exp (-s * (Real.log p / Real.log (x ^ ρ))) - 1| ≤ K := by
        calc
          _ ≤ |Real.exp (-s * (Real.log p / Real.log (x ^ ρ)))| + |(1 : ℝ)| :=
            abs_sub _ _
          _ = Real.exp (-s * (Real.log p / Real.log (x ^ ρ))) + 1 := by
            rw [Real.abs_exp, abs_one]
          _ ≤ K := add_le_add
            (Real.exp_le_exp.mpr
              ((mul_le_mul_of_nonneg_right (neg_le_abs s) hu0).trans
                (mul_le_mul_of_nonneg_left huβ (abs_nonneg s)))) le_rfl
      have hz : |z x p| ≤ K / (p : ℝ) := by
        dsimp only [z]
        rw [abs_div, abs_of_pos hp0]
        exact div_le_div_of_nonneg_right hnumerator hp0.le
      have hzhalf : |z x p| ≤ (1 : ℝ) / 2 :=
        hz.trans ((div_le_iff₀ hp0).mpr (by linarith [hsmall.trans hlow]))
      have hzsq : (z x p) ^ 2 ≤ (K / (p : ℝ)) ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (z x p)) (div_nonneg hK.le hp0.le)).mpr hz
      calc
        _ ≤ 2 * (z x p) ^ 2 := hrem _ hzhalf
        _ ≤ 2 * (K / (p : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hzsq (by norm_num)
        _ = C * T x p := by
          dsimp only [C, T]
          rw [ite_eq_left (And.intro hprime hndvd)]
          ring
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ S x, |Real.log (1 + z x p) - z x p| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S x, C * T x p := sum_le_sum hpoint
      _ = C * ∑ p ∈ S x, T x p := by rw [mul_sum]
      _ ≤ C * ∑' p : ℕ, T x p :=
        mul_le_mul_of_nonneg_left
          ((hTsummable x).sum_le_tsum (S x) (fun p _ => hTnonneg x p)) hC
  have he :
      Tendsto
        (fun x : ℝ => (∑ p ∈ S x, Real.log (1 + z x p)) - ∑ p ∈ S x, z x p)
        atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hbound
    simpa only [T, mul_zero] using (presieved_prime_square_tail_tendsto H).const_mul C
  have hweighted :
      Tendsto (fun x : ℝ => ∑ p ∈ S x, z x p) atTop
        (nhds (∫ u in α..β, (Real.exp (-s * u) - 1) / u)) :=
    presieved_prime_exponential_band_tendsto H ρ α β s hρ hα hαβ
  have hlogs := he.add hweighted
  simp only [sub_add_cancel, zero_add] at hlogs
  apply hlogs.rexp.congr
  intro x
  change Real.exp (∑ p ∈ S x, Real.log (1 + z x p)) = ∏ p ∈ S x, (1 + z x p)
  rw [Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  apply Real.exp_log
  have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hfactor :
      1 + z x p =
        ((p : ℝ) - 1 + Real.exp (-s * (Real.log p / Real.log (x ^ ρ)))) / (p : ℝ) := by
    dsimp only [z]
    field
  rw [hfactor]
  exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hp1) (Real.exp_pos _).le) hp0

theorem harmonic_fragment_band_laplace_tendsto
    (H : Finset ℕ) (ρ ζ α β s : ℝ)
    (hρ : 0 < ρ) (hζ : 0 < ζ) (hα : 0 < α)
    (hαβ : α ≤ β) (hβζ : β ≤ ζ) :
    Filter.Tendsto
      (fun x : ℝ =>
        let W := presievingModulus H x
        let R := x ^ ρ
        let L : ℝ :=
          ∫ c : FiniteMeasure ℝ,
            Real.exp (-s * ((c.restrict (Set.Ioc α β)).mass : ℝ))
            ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))
        (L / harmonicFragmentMass W R ζ, L / fragmentNormalization W R))
      Filter.atTop
      (nhds
        (Real.exp (∫ u in α..β, (Real.exp (-s * u) - 1) / u),
          (Real.exp Real.eulerMascheroniConstant * ζ) *
            Real.exp (∫ u in α..β, (Real.exp (-s * u) - 1) / u))) := by
  let L (x : ℝ) : ℝ :=
    ∫ c : FiniteMeasure ℝ,
      Real.exp (-s * ((c.restrict (Set.Ioc α β)).mass : ℝ))
      ∂(harmonicConfigurationMass (presievingModulus H x) (x ^ ρ) ζ :
        Measure (FiniteMeasure ℝ))
  have hL :
      Tendsto
        (fun x : ℝ => L x / harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ)
        atTop (nhds (Real.exp (∫ u in α..β, (Real.exp (-s * u) - 1) / u))) := by
    apply (presieved_prime_band_product_tendsto H ρ α β s hρ hα hαβ).congr'
    filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
    exact (harmonic_band_laplace_eq_product (presievingModulus H x)
      (x ^ ρ) ζ α β s hx hβζ).symm
  have hpair := hL.prodMk_nhds ((harmonic_fragment_normalizer_tendsto H ρ ζ hρ hζ).mul hL)
  apply hpair.congr
  intro x
  exact Prod.ext rfl (div_mul_div_cancel₀'
    (harmonic_fragment_mass_pos (presievingModulus H x) (x ^ ρ) ζ).ne' _ _)

end

theorem coe_weightedEmpirical (n : ℕ) (x : Fin n → ℝ) :
    (weightedEmpirical n x : Measure ℝ) =
      ∑ i : Fin n, ENNReal.ofReal (x i) • Measure.dirac (x i) := by
  unfold weightedEmpirical
  rw [FiniteMeasure.toMeasure_sum]
  rfl

theorem measurable_weightedEmpirical (n : ℕ) : Measurable (weightedEmpirical n) := by
  have hm : Measurable (fun x : Fin n → ℝ => (weightedEmpirical n x : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [coe_weightedEmpirical, gap186SumApply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hs]
    fun_prop
  exact hm.subtype_mk

theorem measurable_weightedEmpirical_sample :
    Measurable (fun p : ℕ × (ℕ → ℝ) =>
      weightedEmpirical p.1 (fun i : Fin p.1 => p.2 i.val)) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact (measurable_weightedEmpirical n).comp (by fun_prop)

theorem coe_eq_mass_smul_normalize (μ : FiniteMeasure ℝ) :
    (μ : Measure ℝ) = (μ.mass : ℝ≥0∞) • (μ.normalize : Measure ℝ) :=
  congrArg (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) μ.self_eq_mass_smul_normalize

theorem lintegral_finitePoissonLaw_normalized
    (μ : FiniteMeasure ℝ) (F : FiniteMeasure ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ c, F c ∂(finitePoissonLaw μ) =
      ∫⁻ n, ∫⁻ x : Fin n → ℝ, F (weightedEmpirical n x)
        ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))
        ∂(ProbabilityTheory.poissonMeasure μ.mass) := by
  unfold finitePoissonLaw
  rw [lintegral_map hF measurable_weightedEmpirical_sample,
    lintegral_prod (fun p : ℕ × (ℕ → ℝ) =>
      F (weightedEmpirical p.1 (fun i => p.2 i)))
      (hF.comp measurable_weightedEmpirical_sample).aemeasurable]
  apply lintegral_congr
  intro n
  rw [← Measure.infinitePi_eq_pi,
    ← Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => (μ.normalize : Measure ℝ)) (f := fun i : Fin n => i.val)
      Fin.val_injective,
    lintegral_map (f := fun x => F (weightedEmpirical n x))
      (hF.comp (measurable_weightedEmpirical n)) (by fun_prop)]

theorem lintegral_weightedEmpirical_pi (μ : FiniteMeasure ℝ) (n : ℕ)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ x : Fin n → ℝ, ∫⁻ u, h u ∂(weightedEmpirical n x : Measure ℝ)
      ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))) =
      (n : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal u * h u ∂(μ.normalize : Measure ℝ) := by
  simp_rw [coe_weightedEmpirical, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  rw [lintegral_finsetSum Finset.univ (by fun_prop)]
  simpa using Finset.sum_eq_card_nsmul (s := Finset.univ) (fun i _ =>
    (measurePreserving_eval (fun _ : Fin n => (μ.normalize : Measure ℝ)) i).lintegral_comp
      (measurable_id.ennreal_ofReal.mul hh))

theorem poisson_singleton_succ (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * ProbabilityTheory.poissonMeasure r {n + 1} =
      (r : ℝ≥0∞) * ProbabilityTheory.poissonMeasure r {n} := by
  have hreal : ((n + 1 : ℕ) : ℝ) *
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / (n + 1).factorial) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)),
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal,
    ProbabilityTheory.poissonMeasure_singleton] using congrArg ENNReal.ofReal hreal

theorem lintegral_poisson_id (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(ProbabilityTheory.poissonMeasure r) = (r : ℝ≥0∞) := by
  have hsum : ∑' n : ℕ, ProbabilityTheory.poissonMeasure r {n} = 1 := by
    simpa using (lintegral_countable' (μ := ProbabilityTheory.poissonMeasure r)
      (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  rw [lintegral_countable', tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add, poisson_singleton_succ]
  rw [ENNReal.tsum_mul_left, hsum, mul_one]

theorem lintegral_weighted_finitePoissonLaw
    (μ : FiniteMeasure ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ c, ∫⁻ u, h u ∂(c : Measure ℝ) ∂(finitePoissonLaw μ)) =
      ∫⁻ u, ENNReal.ofReal u * h u ∂(μ : Measure ℝ) := by
  rw [lintegral_finitePoissonLaw_normalized μ
    (fun c => ∫⁻ u, h u ∂(c : Measure ℝ))
    ((Measure.measurable_lintegral hh).comp measurable_subtype_coe)]
  simp_rw [lintegral_weightedEmpirical_pi μ _ h hh]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_poisson_id,
    coe_eq_mass_smul_normalize μ, lintegral_smul_measure, smul_eq_mul]

theorem finitePoissonLaw_isProbabilityMeasure (μ : FiniteMeasure ℝ) :
    IsProbabilityMeasure (finitePoissonLaw μ) := by
  unfold finitePoissonLaw
  infer_instance

theorem measurable_fragment_sum :
    Measurable (fun ω : ℤ → FiniteMeasure ℝ =>
      Measure.sum (fun k : ℤ => (ω k : Measure ℝ))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum fun k => (Measure.measurable_coe hs).comp
    (measurable_subtype_coe.comp (measurable_pi_apply k))

theorem measurable_finiteFragments : Measurable finiteFragments := by
  classical
  have hg : Measurable (fun ω : {ω : ℤ → FiniteMeasure ℝ |
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))} =>
      (⟨Measure.sum (fun k : ℤ => (ω.val k : Measure ℝ)), ω.property⟩ : FiniteMeasure ℝ)) :=
    (measurable_fragment_sum.comp measurable_subtype_coe).subtype_mk
  unfold finiteFragments
  exact hg.dite (g := fun _ => (0 : FiniteMeasure ℝ)) measurable_const
    (FiniteMeasure.measurableSet_isFiniteMeasure.preimage measurable_fragment_sum)

theorem dyadic_bands_disjoint :
    Pairwise (fun i j : ℤ => Disjoint
      (Set.Ioc ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)))
      (Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)))) :=
  (zpow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)).pairwise_disjoint_on_Ioc_succ

theorem iUnion_dyadic_bands :
    (⋃ k : ℤ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = Set.Ioi 0 := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_Ioi]
  constructor
  · rintro ⟨k, hk⟩
    exact (zpow_pos (by norm_num) k).trans hk.1
  · exact fun hu => exists_mem_Ioc_zpow hu (by norm_num : (1 : ℝ) < 2)

theorem sum_cappedDyadicIntensity (ζ : ℝ) :
    Measure.sum (fun k : ℤ => (cappedDyadicIntensity ζ k : Measure ℝ)) =
      (volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u)) := by
  change Measure.sum (fun k : ℤ =>
    ((volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity
      (fun u : ℝ => ENNReal.ofReal (1 / u))).restrict
      (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))) = _
  rw [← Measure.restrict_iUnion dyadic_bands_disjoint (fun _ => measurableSet_Ioc),
    iUnion_dyadic_bands, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 ζ = Set.Ioc 0 ζ :=
    Set.inter_eq_right.mpr fun _ hu => hu.1
  rw [hinter]

theorem lintegral_fragment_sum (ζ : ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ ω, ∫⁻ u, h u ∂(Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))
      ∂(Measure.infinitePi (fun k : ℤ =>
        finitePoissonLaw (cappedDyadicIntensity ζ k)))) =
      ∫⁻ u in Set.Ioc (0 : ℝ) ζ, h u ∂volume := by
  let : ∀ k : ℤ, IsProbabilityMeasure (finitePoissonLaw (cappedDyadicIntensity ζ k)) :=
    fun k => finitePoissonLaw_isProbabilityMeasure _
  have hm : Measurable (fun c : FiniteMeasure ℝ => ∫⁻ u, h u ∂(c : Measure ℝ)) :=
    (Measure.measurable_lintegral hh).comp measurable_subtype_coe
  simp_rw [lintegral_sum_measure]
  rw [lintegral_tsum (f := fun k : ℤ => fun ω : ℤ → FiniteMeasure ℝ =>
    ∫⁻ u, h u ∂(ω k : Measure ℝ))
    (fun k => (hm.comp (measurable_pi_apply k)).aemeasurable)]
  have he (k : ℤ) := (measurePreserving_eval_infinitePi
      (fun j : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ j)) k).lintegral_comp hm
  simp_rw [he, lintegral_weighted_finitePoissonLaw _ h hh]
  rw [← lintegral_sum_measure, sum_cappedDyadicIntensity,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun u : ℝ => ENNReal.ofReal (1 / u))
      (g := fun u : ℝ => ENNReal.ofReal u * h u) (by fun_prop) (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := hu.1
  change ENNReal.ofReal (1 / u) * (ENNReal.ofReal u * h u) = h u
  rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (one_div_pos.mpr hu0)),
    one_div_mul_cancel hu0.ne', ENNReal.ofReal_one, one_mul]

theorem ae_isFiniteMeasure_fragment_sum (ζ : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun k : ℤ =>
      finitePoissonLaw (cappedDyadicIntensity ζ k))),
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ))) := by
  have hm : Measurable (fun ω : ℤ → FiniteMeasure ℝ =>
      (Measure.sum (fun k : ℤ => (ω k : Measure ℝ))) Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_fragment_sum
  have he := lintegral_fragment_sum ζ (fun _ => 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at he
  filter_upwards [ae_lt_top hm (by rw [he]; exact ENNReal.ofReal_ne_top)] with ω hω
  exact ⟨hω⟩

theorem fragmentLaw_isProbabilityMeasure (ζ : ℝ) : IsProbabilityMeasure (fragmentLaw ζ) := by
  let : ∀ k : ℤ, IsProbabilityMeasure (finitePoissonLaw (cappedDyadicIntensity ζ k)) :=
    fun k => finitePoissonLaw_isProbabilityMeasure _
  unfold fragmentLaw
  infer_instance

theorem exp_neg_ennreal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    EReal.exp (-((∑ i ∈ s, f i : ℝ≥0∞) : EReal)) =
      ∏ i ∈ s, EReal.exp (-((f i : ℝ≥0∞) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, EReal.coe_ennreal_add,
      EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _))
        (.inr (EReal.coe_ennreal_ne_bot _)),
      sub_eq_add_neg, EReal.exp_add, ih, Finset.prod_insert hi]

theorem lintegral_exp_neg_finitePoissonLaw
    (μ : FiniteMeasure ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ c, EReal.exp (-((∫⁻ u, h u ∂(c : Measure ℝ)) : EReal))
      ∂(finitePoissonLaw μ)) =
      EReal.exp (-((∫⁻ u,
        1 - EReal.exp (-((ENNReal.ofReal u * h u : ℝ≥0∞) : EReal))
        ∂(μ : Measure ℝ)) : EReal)) := by
  let g : ℝ → ℝ≥0∞ := fun u =>
    EReal.exp (-((ENNReal.ofReal u * h u : ℝ≥0∞) : EReal))
  have hg : Measurable g :=
    (measurable_id.ennreal_ofReal.mul hh).coe_ereal_ennreal.neg.ereal_exp
  have hg_one (u : ℝ) : g u ≤ 1 :=
    EReal.exp_le_one_iff.2
      (EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _))
  let q : ℝ≥0∞ := ∫⁻ u, g u ∂(μ.normalize : Measure ℝ)
  have hq_one : q ≤ 1 :=
    lintegral_le_const (Filter.Eventually.of_forall hg_one)
  have hq : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_one
  have hF : Measurable (fun c : FiniteMeasure ℝ =>
      EReal.exp (-((∫⁻ u, h u ∂(c : Measure ℝ)) : EReal))) :=
    ((Measure.measurable_lintegral hh).comp
      measurable_subtype_coe).coe_ereal_ennreal.neg.ereal_exp
  have hpoint (n : ℕ) (x : Fin n → ℝ) :
      EReal.exp (-((∫⁻ u, h u ∂(weightedEmpirical n x : Measure ℝ)) : EReal)) =
        ∏ i : Fin n, g (x i) := by
    simp_rw [coe_weightedEmpirical, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    exact exp_neg_ennreal_sum Finset.univ _
  have htuple (n : ℕ) :
      (∫⁻ x : Fin n → ℝ,
        EReal.exp (-((∫⁻ u, h u ∂(weightedEmpirical n x : Measure ℝ)) : EReal))
        ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))) = q ^ n := by
    simp_rw [hpoint]
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
      Finset.univ (fun i (x : Fin n → ℝ) => g (x i))
      (ProbabilityTheory.iIndepFun_pi (fun _ => hg.aemeasurable))
      (fun i => hg.comp (measurable_pi_apply i))]
    simpa using Finset.prod_eq_pow_card (s := Finset.univ) (fun i _ =>
      (measurePreserving_eval
        (fun _ : Fin n => (μ.normalize : Measure ℝ)) i).lintegral_comp hg)
  have hseries :
      HasSum (fun n : ℕ =>
        Real.exp (-(μ.mass : ℝ)) * ((μ.mass : ℝ) * q.toReal) ^ n / n.factorial)
        (Real.exp (-(μ.mass : ℝ)) * Real.exp ((μ.mass : ℝ) * q.toReal)) := by
    simpa only [← Real.exp_eq_exp_ℝ, mul_div_assoc] using
      (NormedSpace.expSeries_div_hasSum_exp
        ((μ.mass : ℝ) * q.toReal)).mul_left (Real.exp (-(μ.mass : ℝ)))
  have hpoisson :
      (∫⁻ n : ℕ, q ^ n ∂(ProbabilityTheory.poissonMeasure μ.mass)) =
        ENNReal.ofReal
          (Real.exp (-(μ.mass : ℝ)) * Real.exp ((μ.mass : ℝ) * q.toReal)) := by
    calc
      _ = ∑' n : ℕ, ENNReal.ofReal
          (Real.exp (-(μ.mass : ℝ)) * ((μ.mass : ℝ) * q.toReal) ^ n / n.factorial) := by
        rw [lintegral_countable']
        apply tsum_congr
        intro n
        have hpow : q ^ n = ENNReal.ofReal (q.toReal ^ n) := by
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hq]
        rw [ProbabilityTheory.poissonMeasure_singleton, hpow,
          ← ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg n)]
        congr 1
        rw [mul_pow]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          hseries.summable, hseries.tsum_eq]
  have hI : (∫⁻ u, 1 - g u ∂(μ : Measure ℝ)) =
      (μ.mass : ℝ≥0∞) * (1 - q) := by
    rw [coe_eq_mass_smul_normalize μ, lintegral_smul_measure,
      lintegral_sub hg hq (Filter.Eventually.of_forall hg_one)]
    simp [q, smul_eq_mul]
  have hfinite : (μ.mass : ℝ≥0∞) * (1 - q) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  rw [lintegral_finitePoissonLaw_normalized μ _ hF]
  simp_rw [htuple]
  rw [hpoisson]
  change ENNReal.ofReal
      (Real.exp (-(μ.mass : ℝ)) * Real.exp ((μ.mass : ℝ) * q.toReal)) =
    EReal.exp (-((∫⁻ u, 1 - g u ∂(μ : Measure ℝ)) : EReal))
  rw [hI, ← EReal.coe_ennreal_toReal hfinite, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_sub_of_le hq_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [← Real.exp_add]
  congr 2
  ring

theorem lintegral_exp_neg_fragmentLaw
    (ζ : ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ c, EReal.exp (-((∫⁻ u, h u ∂(c : Measure ℝ)) : EReal))
      ∂(fragmentLaw ζ)) =
      EReal.exp (-((∫⁻ u,
        1 - EReal.exp (-((ENNReal.ofReal u * h u : ℝ≥0∞) : EReal))
        ∂((volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity
          (fun u : ℝ => ENNReal.ofReal (1 / u)))) : EReal)) := by
  classical
  let : ∀ k : ℤ, IsProbabilityMeasure (finitePoissonLaw (cappedDyadicIntensity ζ k)) :=
    fun k => finitePoissonLaw_isProbabilityMeasure _
  let P : Measure (ℤ → FiniteMeasure ℝ) :=
    Measure.infinitePi (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ k))
  have hm : Measurable (fun c : FiniteMeasure ℝ => ∫⁻ u, h u ∂(c : Measure ℝ)) :=
    (Measure.measurable_lintegral hh).comp measurable_subtype_coe
  have hF : Measurable (fun c : FiniteMeasure ℝ =>
      EReal.exp (-((∫⁻ u, h u ∂(c : Measure ℝ)) : EReal))) :=
    hm.coe_ereal_ennreal.neg.ereal_exp
  have hc : Continuous (fun a : ℝ≥0∞ => EReal.exp (-(a : EReal))) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal.neg
  have he (s : Finset ℤ) :
      (∫⁻ ω : ℤ → FiniteMeasure ℝ,
        EReal.exp (-((∑ k ∈ s, ∫⁻ u, h u ∂(ω k : Measure ℝ) : ℝ≥0∞) : EReal))
        ∂P) =
      EReal.exp (-((∑ k ∈ s, ∫⁻ u,
        1 - EReal.exp (-((ENNReal.ofReal u * h u : ℝ≥0∞) : EReal))
        ∂(cappedDyadicIntensity ζ k : Measure ℝ) : ℝ≥0∞) : EReal)) := by
    simp_rw [exp_neg_ennreal_sum]
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun s _
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ k)) (fun _ => hF))
      (fun k => hF.comp (measurable_pi_apply k))]
    apply Finset.prod_congr rfl
    intro k _
    rw [(measurePreserving_eval_infinitePi
      (fun j : ℤ => finitePoissonLaw (cappedDyadicIntensity ζ j)) k).lintegral_comp hF,
      lintegral_exp_neg_finitePoissonLaw _ h hh]
  have hlim : Filter.Tendsto
      (fun s : Finset ℤ => ∫⁻ ω : ℤ → FiniteMeasure ℝ,
        EReal.exp (-((∑ k ∈ s, ∫⁻ u, h u ∂(ω k : Measure ℝ) : ℝ≥0∞) : EReal))
        ∂P)
      Filter.atTop
      (nhds (∫⁻ ω : ℤ → FiniteMeasure ℝ,
        EReal.exp (-((∫⁻ u, h u ∂(Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))) : EReal))
        ∂P)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    · exact Filter.Eventually.of_forall fun s =>
        (s.measurable_fun_sum fun k _ =>
          hm.comp (measurable_pi_apply k)).coe_ereal_ennreal.neg.ereal_exp
    · simp [EReal.coe_ennreal_nonneg]
    · simp
    · exact Filter.Eventually.of_forall fun ω =>
        (hc.tendsto _).comp
          (hasSum_lintegral_measure h (fun k : ℤ => (ω k : Measure ℝ)))
  have hi := (hc.tendsto _).comp (hasSum_lintegral_measure
    (fun u : ℝ => 1 - EReal.exp (-((ENNReal.ofReal u * h u : ℝ≥0∞) : EReal)))
    (fun k : ℤ => (cappedDyadicIntensity ζ k : Measure ℝ)))
  rw [sum_cappedDyadicIntensity] at hi
  simp only [Function.comp_def, SummationFilter.unconditional_filter] at hi
  unfold fragmentLaw
  rw [lintegral_map hF measurable_finiteFragments]
  calc
    _ = (∫⁻ ω : ℤ → FiniteMeasure ℝ,
        EReal.exp (-((∫⁻ u, h u ∂(Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))) : EReal))
        ∂P) := by
      apply lintegral_congr_ae
      filter_upwards [ae_isFiniteMeasure_fragment_sum ζ] with ω hω
      simp [finiteFragments, hω]
    _ = _ := tendsto_nhds_unique (by simpa only [he] using hlim) hi

theorem pi_eq_mass_smul_normalize (μ : FiniteMeasure ℝ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => (μ : Measure ℝ)) =
      (μ.mass : ℝ≥0∞) ^ n •
        Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)) := by
  apply Measure.pi_eq
  intro s _
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [coe_eq_mass_smul_normalize μ, smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  simp

theorem lintegral_finitePoissonLaw
    (μ : FiniteMeasure ℝ) (F : FiniteMeasure ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ c, F c ∂(finitePoissonLaw μ) =
      ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) *
        ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ x : Fin n → ℝ, F (weightedEmpirical n x)
            ∂(Measure.pi (fun _ : Fin n => (μ : Measure ℝ))) := by
  rw [lintegral_finitePoissonLaw_normalized μ F hF, lintegral_countable',
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [ProbabilityTheory.poissonMeasure_singleton,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), pi_eq_mass_smul_normalize, lintegral_smul_measure]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem weightedEmpirical_zero (x : Fin 0 → ℝ) : weightedEmpirical 0 x = 0 := by
  simp [weightedEmpirical]

theorem measurableSet_zero_configuration :
    MeasurableSet ({0} : Set (FiniteMeasure ℝ)) := by
  have hm : Measurable (fun c : FiniteMeasure ℝ => (c : Measure ℝ) Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
  convert hm (measurableSet_singleton (0 : ℝ≥0∞)) using 1
  ext c
  simp [← FiniteMeasure.ennreal_mass, FiniteMeasure.mass_zero_iff]

theorem weightedEmpirical_eq_zero_iff (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) : weightedEmpirical n x = 0 ↔ n = 0 := by
  constructor
  · intro hzero
    by_contra hn
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hsum : (∑ j : Fin n, ENNReal.ofReal (x j)) = 0 := by
      have hm := congrArg (fun c : FiniteMeasure ℝ => (c : Measure ℝ) Set.univ) hzero
      simpa [coe_weightedEmpirical] using hm
    have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (hx i))) hi
  · rintro rfl
    exact weightedEmpirical_zero x

theorem finitePoissonLaw_zero : finitePoissonLaw 0 = Measure.dirac 0 := by
  have hp : ProbabilityTheory.poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [ProbabilityTheory.poissonMeasure_singleton]
  rw [finitePoissonLaw, FiniteMeasure.zero_mass, hp, Measure.dirac_prod,
    Measure.map_map measurable_weightedEmpirical_sample (by fun_prop)]
  simp [Function.comp_def, weightedEmpirical_zero]

theorem finitePoissonLaw_singleton_zero
    (μ : FiniteMeasure ℝ)
    (hμ : (μ : Measure ℝ) (Set.Iic (0 : ℝ)) = 0) :
    finitePoissonLaw μ ({0} : Set (FiniteMeasure ℝ)) =
      ENNReal.ofReal (Real.exp (-(μ.mass : ℝ))) := by
  obtain rfl | hne := eq_or_ne μ 0
  · simp [finitePoissonLaw_zero]
  have hν : (μ.normalize : Measure ℝ) (Set.Iic (0 : ℝ)) = 0 := by
    rw [μ.toMeasure_normalize_eq_of_ne_zero hne, smul_apply, hμ, smul_zero]
  have hpos : ∀ᵐ u ∂(μ.normalize : Measure ℝ), 0 < u := by
    simpa only [ae_iff, not_lt, Set.Iic] using hν
  have hpi (n : ℕ) : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ))),
      ∀ i, 0 < x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => (μ.normalize : Measure ℝ))
      i).quasiMeasurePreserving.ae hpos
  have hm : Measurable (({0} : Set (FiniteMeasure ℝ)).indicator (1 : FiniteMeasure ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_zero_configuration
  rw [← lintegral_indicator_one measurableSet_zero_configuration,
    lintegral_finitePoissonLaw_normalized μ _ hm]
  have hi (n : ℕ) :
      (∫⁻ x : Fin n → ℝ, ({0} : Set (FiniteMeasure ℝ)).indicator 1 (weightedEmpirical n x)
        ∂(Measure.pi (fun _ : Fin n => (μ.normalize : Measure ℝ)))) =
      if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst n
      simp [weightedEmpirical_zero]
    · rw [ite_eq_right hn]
      apply (lintegral_eq_zero_iff (hm.comp (measurable_weightedEmpirical n))).mpr
      filter_upwards [hpi n] with x hx
      simp [Set.indicator, weightedEmpirical_eq_zero_iff n x hx, hn]
  simp_rw [hi]
  rw [lintegral_countable']
  simp [ProbabilityTheory.poissonMeasure_singleton]

theorem integral_exp_neg_mass_fragmentLaw
    (ζ s : ℝ) (hζ : 0 < ζ) (hs : 0 ≤ s) :
    (∫ c, Real.exp (-s * (c.mass : ℝ)) ∂(fragmentLaw ζ)) =
      Real.exp (∫ u in (0 : ℝ)..ζ, (Real.exp (-s * u) - 1) / u) := by
  let : IsProbabilityMeasure (fragmentLaw ζ) := fragmentLaw_isProbabilityMeasure ζ
  have hmassm : Measurable (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal
  have hleftInt : Integrable
      (fun c : FiniteMeasure ℝ => Real.exp (-s * (c.mass : ℝ)))
      (fragmentLaw ζ) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_const.mul hmassm).exp.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) c.mass.coe_nonneg)
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) ζ,
      0 ≤ (1 - Real.exp (-s * u)) / u ∧
      (1 - Real.exp (-s * u)) / u ≤ s := by
    intro u hu
    constructor
    · exact div_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.1.le))) hu.1.le
    · apply (div_le_iff₀ hu.1).2
      linarith [Real.add_one_le_exp (-s * u)]
  have hkernelInt : Integrable
      (fun u : ℝ => (1 - Real.exp (-s * u)) / u)
      (volume.restrict (Set.Ioc (0 : ℝ) ζ)) := by
    refine (integrable_const s).mono'
      ((measurable_const.sub (measurable_const.mul measurable_id).exp).div
        measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound u hu).1]
    exact (hbound u hu).2
  have hkernelNonneg : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) ζ),
      0 ≤ (1 - Real.exp (-s * u)) / u :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => (hbound u hu).1
  have hinner (u : ℝ) (hu : 0 ≤ u) :
      EReal.exp (-((ENNReal.ofReal u * ENNReal.ofReal s : ℝ≥0∞) : EReal)) =
        ENNReal.ofReal (Real.exp (-s * u)) := by
    rw [mul_comm (ENNReal.ofReal u) (ENNReal.ofReal s),
      ← ENNReal.ofReal_mul hs, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hs hu),
      ← EReal.coe_neg, EReal.exp_coe]
    simp only [neg_mul]
  have hintensity :
      (∫⁻ u, 1 - EReal.exp
        (-((ENNReal.ofReal u * ENNReal.ofReal s : ℝ≥0∞) : EReal))
        ∂((volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity
          (fun u : ℝ => ENNReal.ofReal (1 / u)))) =
      ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) ζ,
        (1 - Real.exp (-s * u)) / u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hkernelInt hkernelNonneg,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change ENNReal.ofReal (1 / u) *
        (1 - EReal.exp
          (-((ENNReal.ofReal u * ENNReal.ofReal s : ℝ≥0∞) : EReal))) =
      ENNReal.ofReal ((1 - Real.exp (-s * u)) / u)
    rw [hinner u hu.1.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hu.1.le)]
    congr 1
    ring
  have hpoint (c : FiniteMeasure ℝ) :
      EReal.exp (-((∫⁻ _u, ENNReal.ofReal s ∂(c : Measure ℝ)) : EReal)) =
        ENNReal.ofReal (Real.exp (-s * (c.mass : ℝ))) := by
    simpa only [lintegral_const, ← FiniteMeasure.ennreal_mass,
      ENNReal.ofReal_coe_nnreal, mul_comm] using hinner (c.mass : ℝ) c.mass.coe_nonneg
  have horientation :
      (∫ u in (0 : ℝ)..ζ, (Real.exp (-s * u) - 1) / u) =
        -(∫ u in Set.Ioc (0 : ℝ) ζ, (1 - Real.exp (-s * u)) / u) := by
    rw [intervalIntegral.integral_of_le hζ.le, ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by ring
  have hmain := lintegral_exp_neg_fragmentLaw ζ
    (fun _ => ENNReal.ofReal s) measurable_const
  simp_rw [hpoint] at hmain
  rw [← ofReal_integral_eq_lintegral_ofReal hleftInt
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
    hintensity, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hkernelNonneg),
    ← EReal.coe_neg, EReal.exp_coe] at hmain
  rw [horientation]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => Real.exp_nonneg _) (Real.exp_nonneg _)).1 hmain

theorem lintegral_fragmentLaw (ζ : ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ c, ∫⁻ u, h u ∂(c : Measure ℝ) ∂(fragmentLaw ζ)) =
      ∫⁻ u in Set.Ioc (0 : ℝ) ζ, h u ∂volume := by
  have hm : Measurable (fun c : FiniteMeasure ℝ => ∫⁻ u, h u ∂(c : Measure ℝ)) :=
    (Measure.measurable_lintegral hh).comp measurable_subtype_coe
  rw [fragmentLaw, lintegral_map hm measurable_finiteFragments, ← lintegral_fragment_sum ζ h hh]
  apply lintegral_congr_ae
  filter_upwards [ae_isFiniteMeasure_fragment_sum ζ] with ω hω
  simp [finiteFragments, hω]

theorem fragmentLaw_small_seed_tail
    (ζ ε δ : ℝ) (hζ : 0 < ζ) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    fragmentLaw ζ {c : FiniteMeasure ℝ |
      ENNReal.ofReal δ ≤ (c : Measure ℝ) (Set.Ioc (0 : ℝ) ε)} ≤
      ENNReal.ofReal (min ε ζ) / ENNReal.ofReal δ := by
  have hmin : 0 ≤ min ε ζ := le_min hε hζ.le
  have hm : Measurable (fun c : FiniteMeasure ℝ => (c : Measure ℝ) (Set.Ioc (0 : ℝ) ε)) :=
    (Measure.measurable_coe measurableSet_Ioc).comp measurable_subtype_coe
  have he : (∫⁻ c, (c : Measure ℝ) (Set.Ioc (0 : ℝ) ε) ∂(fragmentLaw ζ)) =
      (NNReal.mk (min ε ζ) hmin : ℝ≥0∞) := by
    have hi := lintegral_fragmentLaw ζ ((Set.Ioc (0 : ℝ) ε).indicator (fun _ => 1))
      (measurable_const.indicator measurableSet_Ioc)
    simpa only [lintegral_indicator_fun_one measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_coe_nnreal hmin] using hi
  simpa only [he, ENNReal.ofReal_eq_coe_nnreal hmin] using
    (meas_ge_le_lintegral_div (μ := fragmentLaw ζ) hm.aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)) ENNReal.ofReal_ne_top)

theorem cappedDyadicIntensity_measure (ζ : ℝ) (k : ℤ) :
    (cappedDyadicIntensity ζ k : Measure ℝ) =
      (volume.restrict (Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))))).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u)) ∧
      (cappedDyadicIntensity ζ k : Measure ℝ)
        (Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))))ᶜ = 0 := by
  have hm : (cappedDyadicIntensity ζ k : Measure ℝ) =
      (volume.restrict (Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))))).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u)) := by
    change ((volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity _).restrict _ = _
    rw [restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.Ioc_inter_Ioc, sup_eq_left.mpr (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k), inf_comm]
  refine ⟨hm, ?_⟩
  rw [hm, withDensity_apply _ measurableSet_Ioc.compl,
    Measure.restrict_restrict measurableSet_Ioc.compl]
  simp

theorem cappedDyadicIntensity_mass (ζ : ℝ) (k : ℤ) :
    ((cappedDyadicIntensity ζ k).mass : ℝ) =
      if ζ ≤ (2 : ℝ) ^ k then 0
      else Real.log (min ζ ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k) := by
  change ((cappedDyadicIntensity ζ k).mass : ℝ≥0∞).toReal = _
  rw [FiniteMeasure.ennreal_mass, (cappedDyadicIntensity_measure ζ k).1,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  by_cases hζ : ζ ≤ (2 : ℝ) ^ k
  · simp [hζ]
  · have ha : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hab : (2 : ℝ) ^ k ≤ min ζ ((2 : ℝ) ^ (k + 1)) :=
      le_min (lt_of_not_ge hζ).le (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hb : 0 < min ζ ((2 : ℝ) ^ (k + 1)) := ha.trans_le hab
    have hi : IntervalIntegrable (fun u : ℝ => 1 / u) volume
        ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))) := by
      simpa only [one_div] using
        (intervalIntegrable_inv_iff.mpr (Or.inr (Set.notMem_uIcc_of_lt ha hb)))
    have hn : 0 ≤ᵐ[volume.restrict
        (Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))))] (fun u : ℝ => 1 / u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact one_div_nonneg.mpr (ha.trans hu.1).le
    rw [← integral_eq_lintegral_of_nonneg_ae hn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi).aestronglyMeasurable,
      ← intervalIntegral.integral_of_le hab, integral_one_div_of_pos ha hb]
    simp [hζ]

theorem lintegral_weighted_cappedDyadicIntensity
    (ζ : ℝ) (k : ℤ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ u, ENNReal.ofReal u * h u ∂(cappedDyadicIntensity ζ k : Measure ℝ)) =
      ∫⁻ u in Set.Ioc ((2 : ℝ) ^ k) (min ζ ((2 : ℝ) ^ (k + 1))), h u ∂volume := by
  rw [(cappedDyadicIntensity_measure ζ k).1,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop : Measurable (fun u : ℝ => ENNReal.ofReal u * h u))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := (zpow_pos (by norm_num : (0 : ℝ) < 2) k).trans hu.1
  change ENNReal.ofReal (1 / u) * (ENNReal.ofReal u * h u) = h u
  rw [← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hu0.le),
    one_div_mul_cancel hu0.ne', ENNReal.ofReal_one, one_mul]

theorem cappedDyadicIntensity_firstMoment (ζ : ℝ) (k : ℤ) :
    (∫⁻ u, ENNReal.ofReal u ∂(cappedDyadicIntensity ζ k : Measure ℝ)) =
      ENNReal.ofReal (max 0 (min ζ ((2 : ℝ) ^ (k + 1)) - (2 : ℝ) ^ k)) := by
  simpa using lintegral_weighted_cappedDyadicIntensity ζ k (fun _ => 1) measurable_const

theorem sum_measureReal_adjacent_Ioc {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : Monotone a) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∑ j : Fin n, μ.real (Set.Ioc (a j.castSucc) (a j.succ))) =
      μ.real (Set.Ioc (a 0) (a (Fin.last n))) := by
  let f := fun j => μ.real (Set.Iic (a j))
  have h (i j : Fin (n + 1)) (hij : i ≤ j) :
      μ.real (Set.Ioc (a i) (a j)) = f j - f i := by
    rw [← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.mpr (ha hij)) measurableSet_Iic]
  simp_rw [h _ _ (Fin.castSucc_le_succ _)]
  rw [h _ _ (Fin.zero_le _), Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

theorem pairwise_disjoint_adjacent_Ioc {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : Monotone a) :
    Pairwise (fun i j : Fin n =>
      Disjoint (Set.Ioc (a i.castSucc) (a i.succ))
        (Set.Ioc (a j.castSucc) (a j.succ))) := by
  intro i j hij
  simpa using ha.pairwise_disjoint_on_Ioc_succ ((Fin.castSucc_injective n).ne hij)

theorem exp_neg_add_sub_bound (A T : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    0 ≤ Real.exp (-A) - Real.exp (-(A + T)) ∧
      Real.exp (-A) - Real.exp (-(A + T)) ≤ T := by
  rw [neg_add, Real.exp_add]
  constructor <;> nlinarith [Real.exp_pos (-A), Real.one_sub_le_exp_neg T,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)]

theorem disjoint_indicator_euler_factor {n : ℕ} (B : Fin n → Set ℝ)
    (hB : Pairwise (fun i j => Disjoint (B i) (B j)))
    (s : Fin n → ℝ) (u q : ℝ) :
    1 + (Real.exp (-u * (∑ j, (B j).indicator (fun _ => s j) u)) - 1) / q =
      ∏ j, (1 + (Real.exp (-u * (B j).indicator (fun _ => s j) u) - 1) / q) := by
  classical
  by_cases h : ∃ j, u ∈ B j
  · obtain ⟨j, hj⟩ := h
    have ho : ∀ k : Fin n, k ≠ j → u ∉ B k := by
      intro k hkj hk
      exact Set.disjoint_left.mp (hB hkj) hk hj
    rw [Finset.sum_eq_single j
      (fun k _ hkj => Set.indicator_of_notMem (ho k hkj) _) (by simp),
      Finset.prod_eq_single j
        (fun k _ hkj => by simp [Set.indicator_of_notMem (ho k hkj)]) (by simp)]
  · simp [Set.indicator_of_notMem, not_exists.mp h]

theorem measurable_restricted_mass (A : Set ℝ) (hA : MeasurableSet A) :
    Measurable (fun c : FiniteMeasure ℝ => ((c.restrict A).mass : ℝ)) := by
  simp only [FiniteMeasure.restrict_mass]
  exact ((Measure.measurable_coe hA).comp measurable_subtype_coe).ennreal_toReal

theorem measurable_fragmentBandMasses {m : ℕ} (a : Fin (m + 2) → ℝ) :
    Measurable (fragmentBandMasses a) := by
  apply Measurable.of_eval
  intro j
  exact measurable_restricted_mass _ measurableSet_Ioc

theorem sum_fragmentBandMasses {m : ℕ} (a : Fin (m + 2) → ℝ)
    (ha : Monotone a) (c : FiniteMeasure ℝ) :
    (∑ j, fragmentBandMasses a c j) =
      ((c.restrict (Set.Ioc (a 0) (a (Fin.last (m + 1))))).mass : ℝ) := by
  simp only [fragmentBandMasses, FiniteMeasure.restrict_mass]
  exact sum_measureReal_adjacent_Ioc a ha (c : Measure ℝ)

theorem integrable_harmonicConfigurationMass (W : ℕ) (R ζ : ℝ)
    (f : FiniteMeasure ℝ → ℝ) (hf : StronglyMeasurable f) :
    Integrable f (harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ)) := by
  unfold harmonicConfigurationMass
  rw [FiniteMeasure.toMeasure_sum]
  exact integrable_finsetSum_measure.mpr fun r _ =>
    (integrable_dirac' hf (by finiteness)).smul_measure_nnreal

theorem harmonicConfigurationMass_mass (W : ℕ) (R ζ : ℝ) :
    ((harmonicConfigurationMass W R ζ).mass : ℝ) = harmonicFragmentMass W R ζ := by
  simpa only [integral_const, smul_eq_mul, mul_one,
    FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass, harmonicFragmentMass] using
      integral_harmonic_configuration_mass W R ζ (fun _ => (1 : ℝ)) stronglyMeasurable_const

theorem harmonicConfigurationMass_ne_zero (W : ℕ) (R ζ : ℝ) :
    harmonicConfigurationMass W R ζ ≠ 0 := by
  rw [← FiniteMeasure.mass_ne_zero_iff, ← NNReal.coe_ne_zero, harmonicConfigurationMass_mass]
  exact (harmonic_fragment_mass_pos W R ζ).ne'

theorem integral_normalize_harmonicConfigurationMass (W : ℕ) (R ζ : ℝ)
    (f : FiniteMeasure ℝ → ℝ) :
    (∫ c, f c ∂((harmonicConfigurationMass W R ζ).normalize :
      Measure (FiniteMeasure ℝ))) =
      (∫ c, f c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
        harmonicFragmentMass W R ζ := by
  rw [← FiniteMeasure.average_eq_integral_normalize _
    (harmonicConfigurationMass_ne_zero W R ζ), average_eq, smul_eq_mul,
    FiniteMeasure.measureReal_eq_coe_coeFn]
  change (harmonicConfigurationMass W R ζ).mass.toReal⁻¹ * _ = _
  rw [harmonicConfigurationMass_mass]
  ring

open Classical in
theorem restricted_configuration_mass (R : ℝ) (r : ℕ) (hR : 1 < R)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ((primeLogConfiguration R r).restrict A).mass.toReal =
      ∑ p ∈ r.primeFactors,
        if Real.log p / Real.log R ∈ A then Real.log p / Real.log R else 0 := by
  calc
    _ = ∫ u, A.indicator (fun _ => (1 : ℝ)) u
        ∂(primeLogConfiguration R r : Measure ℝ) := by
      simp [integral_indicator_const (1 : ℝ) hA, smul_eq_mul]
    _ = ∑ p ∈ r.primeFactors, (Real.log p / Real.log R) *
        A.indicator (fun _ => (1 : ℝ)) (Real.log p / Real.log R) :=
      integral_prime_log_configuration R r hR _
    _ = _ := by simp [Set.indicator, mul_ite]

theorem seed_configuration_identity (R : ℝ) (r : ℕ) (ε : ℝ) (hR : 1 < R) :
    (((primeLogConfiguration R r).restrict (Set.Ioc (0 : ℝ) ε)).mass : ℝ) =
      ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
        Real.log p / Real.log R := by
  classical
  rw [restricted_configuration_mass R r hR _ measurableSet_Ioc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hmark : 0 < Real.log p / Real.log R :=
    div_pos (Real.log_pos (by exact_mod_cast hprime.one_lt)) (Real.log_pos hR)
  have hle : Real.log p / Real.log R ≤ ε ↔ (p : ℝ) ≤ R ^ ε := by
    rw [div_le_iff₀ (Real.log_pos hR)]
    exact (Real.le_rpow_iff_log_le
      (by exact_mod_cast hprime.pos) (zero_lt_one.trans hR)).symm
  simp only [Set.mem_Ioc, hmark, true_and, hle]

theorem seed_expectation_identity (W : ℕ) (R ζ ε : ℝ) (hR : 1 < R) :
    (∫ c : FiniteMeasure ℝ, ((c.restrict (Set.Ioc (0 : ℝ) ε)).mass : ℝ)
      ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) =
      ∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors,
        (Nat.totient r : ℝ)⁻¹ *
          ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
            Real.log p / Real.log R := by
  rw [integral_harmonic_configuration_mass W R ζ _
    (measurable_restricted_mass _ measurableSet_Ioc).stronglyMeasurable]
  simp_rw [seed_configuration_identity R _ ε hR]

theorem seed_global_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℕ) (R ζ ε : ℝ), 1 < R → 0 ≤ ε →
      let E : ℝ :=
        (∫ c : FiniteMeasure ℝ, ((c.restrict (Set.Ioc (0 : ℝ) ε)).mass : ℝ)
          ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass W R ζ
      0 ≤ E ∧ E ≤ ε + C / Real.log R := by
  obtain ⟨C, hC, hbound⟩ := harmonic_small_seed_first_moment_bound
  refine ⟨C, hC, fun W R ζ ε hR hε => ?_⟩
  dsimp only
  rw [seed_expectation_identity W R ζ ε hR]
  exact hbound W R ζ ε hR hε

theorem logarithmic_error_vanishes (ρ C : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun x : ℝ => C / Real.log (x ^ ρ)) atTop (nhds 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_def] using
    ((Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hρ)).inv_tendsto_atTop).const_mul C

theorem harmonic_step_laplace_eq_product {n : ℕ}
    (W : ℕ) (R ζ : ℝ) (hR : 1 < R) (B : Fin n → Set ℝ)
    (hB : ∀ j, MeasurableSet (B j)) (s : Fin n → ℝ) :
    (∫ c : FiniteMeasure ℝ,
        Real.exp (-(∑ j, s j * ((c.restrict (B j)).mass : ℝ)))
        ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
      harmonicFragmentMass W R ζ =
        ∏ p ∈ fragmentPrimes W R ζ,
          (1 + (Real.exp (-(Real.log p / Real.log R) *
            (∑ j, (B j).indicator (fun _ => s j) (Real.log p / Real.log R))) - 1) /
              (p : ℝ)) := by
  classical
  let h : ℝ → ℝ := fun u => ∑ j, (B j).indicator (fun _ => s j) u
  have hI (c : FiniteMeasure ℝ) :
      (∫ u, h u ∂(c : Measure ℝ)) = ∑ j, s j * ((c.restrict (B j)).mass : ℝ) := by
    dsimp only [h]
    rw [integral_finsetSum Finset.univ
      (fun j _ => (integrable_const (s j)).indicator (hB j))]
    simp only [integral_indicator_const, hB, smul_eq_mul,
      FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.restrict_mass, mul_comm]
  have hL : StronglyMeasurable (fun c : FiniteMeasure ℝ =>
      Real.exp (-(∑ j, s j * ((c.restrict (B j)).mass : ℝ)))) :=
    (Finset.measurable_fun_sum Finset.univ fun j _ =>
      (measurable_restricted_mass _ (hB j)).const_mul (s j)).neg.exp.stronglyMeasurable
  rw [integral_harmonic_configuration_mass W R ζ _ hL]
  simpa only [hI] using harmonic_fragment_laplace_eq_product W R ζ hR h

theorem harmonic_disjoint_laplace_factorization {n : ℕ}
    (W : ℕ) (R ζ : ℝ) (hR : 1 < R) (B : Fin n → Set ℝ)
    (hB : ∀ j, MeasurableSet (B j))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) (s : Fin n → ℝ) :
    (∫ c : FiniteMeasure ℝ,
        Real.exp (-(∑ j, s j * ((c.restrict (B j)).mass : ℝ)))
        ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
      harmonicFragmentMass W R ζ =
        ∏ j, (∫ c : FiniteMeasure ℝ,
          Real.exp (-s j * ((c.restrict (B j)).mass : ℝ))
          ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
            harmonicFragmentMass W R ζ := by
  rw [harmonic_step_laplace_eq_product W R ζ hR B hB s]
  simp_rw [disjoint_indicator_euler_factor B hdis s]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  symm
  simpa only [Fin.sum_univ_one, neg_mul] using
    harmonic_step_laplace_eq_product W R ζ hR (fun _ : Fin 1 => B j)
      (fun _ => hB j) (fun _ => s j)

theorem restricted_mass_Ioc_add (c : FiniteMeasure ℝ)
    (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) :
    ((c.restrict (Set.Ioc a b)).mass : ℝ) +
        ((c.restrict (Set.Ioc b d)).mass : ℝ) =
      ((c.restrict (Set.Ioc a d)).mass : ℝ) := by
  simp only [FiniteMeasure.restrict_mass]
  change (c : Measure ℝ).real (Set.Ioc a b) +
      (c : Measure ℝ).real (Set.Ioc b d) = (c : Measure ℝ).real (Set.Ioc a d)
  rw [← measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Set.Ioc_union_Ioc_eq_Ioc hab hbd]

open Classical in
theorem band_seed_split {m : ℕ} (a : Fin (m + 2) → ℝ)
    (ha0 : a 0 = 0) (s : Fin (m + 1) → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδa : δ ≤ a (0 : Fin (m + 1)).succ) (c : FiniteMeasure ℝ) :
    (∑ j, s j * fragmentBandMasses a c j) =
      (∑ j, s j * ((c.restrict
        (Set.Ioc (if j = 0 then δ else a j.castSucc) (a j.succ))).mass : ℝ)) +
          s 0 * ((c.restrict (Set.Ioc (0 : ℝ) δ)).mass : ℝ) := by
  simp only [fragmentBandMasses]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, ha0, ite_true, Fin.succ_ne_zero, ite_false]
  rw [← restricted_mass_Ioc_add c 0 δ _ hδ hδa]
  ring

theorem harmonic_disjoint_positive_band_laplace_tendsto {n : ℕ}
    (H : Finset ℕ) (ρ ζ : ℝ) (α β s : Fin n → ℝ)
    (hρ : 0 < ρ) (hζ : 0 < ζ) (hα : ∀ j, 0 < α j)
    (hαβ : ∀ j, α j ≤ β j) (hβζ : ∀ j, β j ≤ ζ)
    (hdis : Pairwise (fun i j => Disjoint (Set.Ioc (α i) (β i))
      (Set.Ioc (α j) (β j)))) :
    Tendsto (fun x : ℝ =>
      (∫ c : FiniteMeasure ℝ,
          Real.exp (-(∑ j, s j * ((c.restrict (Set.Ioc (α j) (β j))).mass : ℝ)))
          ∂(harmonicConfigurationMass (presievingModulus H x) (x ^ ρ) ζ :
            Measure (FiniteMeasure ℝ))) /
        harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ)
      atTop (nhds (Real.exp (∑ j, ∫ u in (α j)..(β j),
        (Real.exp (-s j * u) - 1) / u))) := by
  have hp := tendsto_finsetProd Finset.univ (fun j _ =>
    (harmonic_fragment_band_laplace_tendsto H ρ ζ (α j) (β j) (s j)
      hρ hζ (hα j) (hαβ j) (hβζ j)).fst_nhds)
  rw [Real.exp_sum]
  apply hp.congr'
  filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
  exact (harmonic_disjoint_laplace_factorization (presievingModulus H x)
    (x ^ ρ) ζ hx (fun j => Set.Ioc (α j) (β j))
      (fun _ => measurableSet_Ioc) hdis s).symm

theorem laplace_kernel_point_bounds (s u : ℝ) (hs : 0 ≤ s) (hu : 0 < u) :
    (Real.exp (-s * u) - 1) / u ≤ 0 ∧
      ‖(Real.exp (-s * u) - 1) / u‖ ≤ s := by
  have hf : (Real.exp (-s * u) - 1) / u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le))) hu.le
  refine ⟨hf, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonpos hf, ← neg_div]
  apply (div_le_iff₀ hu).2
  linarith [Real.add_one_le_exp (-s * u)]

theorem laplace_kernel_intervalIntegrable (s a b : ℝ)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => (Real.exp (-s * u) - 1) / u) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  refine (integrable_const s).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (laplace_kernel_point_bounds s u hs (ha.trans_lt hu.1)).2

theorem laplace_kernel_interval_bounds (s a b : ℝ)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, (Real.exp (-s * u) - 1) / u) ≤ 0 ∧
      |∫ u in a..b, (Real.exp (-s * u) - 1) / u| ≤ s * (b - a) := by
  constructor
  · rw [intervalIntegral.integral_of_le hab]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (laplace_kernel_point_bounds s u hs (ha.trans_lt hu.1)).1
  · rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    exact (laplace_kernel_point_bounds s u hs (ha.trans_lt hu.1)).2

open Classical in
theorem laplace_kernel_seed_split {m : ℕ} (a : Fin (m + 2) → ℝ)
    (ha0 : a 0 = 0) (s : Fin (m + 1) → ℝ≥0) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδa : δ ≤ a (0 : Fin (m + 1)).succ) :
    (∑ j, ∫ u in (a j.castSucc)..(a j.succ),
      (Real.exp (-(s j : ℝ) * u) - 1) / u) =
      (∑ j, ∫ u in (if j = 0 then δ else a j.castSucc)..(a j.succ),
        (Real.exp (-(s j : ℝ) * u) - 1) / u) +
          ∫ u in (0 : ℝ)..δ, (Real.exp (-(s 0 : ℝ) * u) - 1) / u := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, ha0, ite_true, Fin.succ_ne_zero, ite_false]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (laplace_kernel_intervalIntegrable (s 0) 0 δ (s 0).coe_nonneg le_rfl hδ)
    (laplace_kernel_intervalIntegrable (s 0) δ _ (s 0).coe_nonneg hδ hδa)]
  ring

open Classical in
theorem joint_laplace_kernel_cutoff_bound {m : ℕ} (a : Fin (m + 2) → ℝ)
    (ha : Monotone a) (ha0 : a 0 = 0) (s : Fin (m + 1) → ℝ≥0) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδa : δ ≤ a (0 : Fin (m + 1)).succ) :
    |Real.exp (∑ j, ∫ u in (a j.castSucc)..(a j.succ),
        (Real.exp (-(s j : ℝ) * u) - 1) / u) -
      Real.exp (∑ j, ∫ u in (if j = 0 then δ else a j.castSucc)..(a j.succ),
        (Real.exp (-(s j : ℝ) * u) - 1) / u)| ≤ (s 0 : ℝ) * δ := by
  let α (j : Fin (m + 1)) : ℝ := if j = 0 then δ else a j.castSucc
  have hα (j : Fin (m + 1)) : 0 ≤ α j := by
    by_cases hj : j = 0
    · simpa [α, hj] using hδ
    · simpa [α, hj, ha0] using ha (Fin.zero_le j.castSucc)
  have hαβ (j : Fin (m + 1)) : α j ≤ a j.succ := by
    by_cases hj : j = 0
    · simpa [α, hj] using hδa
    · simpa [α, hj] using ha j.castSucc_le_succ
  have hJ : (∑ j, ∫ u in (α j)..(a j.succ),
      (Real.exp (-(s j : ℝ) * u) - 1) / u) ≤ 0 :=
    Finset.sum_nonpos fun j _ =>
      (laplace_kernel_interval_bounds (s j) (α j) (a j.succ)
        (s j).coe_nonneg (hα j) (hαβ j)).1
  have hI := laplace_kernel_interval_bounds (s 0) 0 δ (s 0).coe_nonneg le_rfl hδ
  have he := exp_neg_add_sub_bound
    (-(∑ j, ∫ u in (α j)..(a j.succ), (Real.exp (-(s j : ℝ) * u) - 1) / u))
    (-(∫ u in (0 : ℝ)..δ, (Real.exp (-(s 0 : ℝ) * u) - 1) / u))
    (neg_nonneg.mpr hJ) (neg_nonneg.mpr hI.1)
  simp only [neg_add, neg_neg] at he
  rw [laplace_kernel_seed_split a ha0 s δ hδ hδa, abs_sub_comm]
  change |Real.exp (∑ j, ∫ u in (α j)..(a j.succ),
      (Real.exp (-(s j : ℝ) * u) - 1) / u) - _| ≤ _
  rw [abs_of_nonneg he.1]
  exact he.2.trans (by simpa only [abs_of_nonpos hI.1, sub_zero] using hI.2)

open Classical in
theorem harmonic_joint_laplace_cutoff_bound {m : ℕ}
    (W : ℕ) (R ζ : ℝ) (a : Fin (m + 2) → ℝ) (ha0 : a 0 = 0)
    (s : Fin (m + 1) → ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hδa : δ ≤ a (0 : Fin (m + 1)).succ) :
    |(∫ c, Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
        ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass W R ζ -
      (∫ c : FiniteMeasure ℝ, Real.exp (-(∑ j, (s j : ℝ) *
          ((c.restrict (Set.Ioc (if j = 0 then δ else a j.castSucc)
            (a j.succ))).mass : ℝ)))
        ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass W R ζ| ≤
      (s 0 : ℝ) * ((∫ c : FiniteMeasure ℝ,
        ((c.restrict (Set.Ioc (0 : ℝ) δ)).mass : ℝ)
        ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass W R ζ) := by
  let f (c : FiniteMeasure ℝ) :=
    Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
  let g (c : FiniteMeasure ℝ) :=
    Real.exp (-(∑ j, (s j : ℝ) *
      ((c.restrict (Set.Ioc (if j = 0 then δ else a j.castSucc) (a j.succ))).mass : ℝ)))
  let t (c : FiniteMeasure ℝ) := ((c.restrict (Set.Ioc (0 : ℝ) δ)).mass : ℝ)
  have hfm : Measurable f :=
    (Finset.measurable_fun_sum Finset.univ fun j _ =>
      (measurable_fragmentBandMasses a).eval.const_mul _).neg.exp
  have hgm : Measurable g :=
    (Finset.measurable_fun_sum Finset.univ fun j _ =>
      (measurable_restricted_mass _ measurableSet_Ioc).const_mul _).neg.exp
  have hfi := integrable_harmonicConfigurationMass W R ζ f hfm.stronglyMeasurable
  have hgi := integrable_harmonicConfigurationMass W R ζ g hgm.stronglyMeasurable
  have hti := integrable_harmonicConfigurationMass W R ζ t
    (measurable_restricted_mass _ measurableSet_Ioc).stronglyMeasurable
  have hpoint (c : FiniteMeasure ℝ) :
      0 ≤ g c - f c ∧ g c - f c ≤ (s 0 : ℝ) * t c := by
    dsimp only [f, g, t]
    rw [band_seed_split a ha0 (fun j => (s j : ℝ)) δ hδ hδa c]
    apply exp_neg_add_sub_bound <;> positivity
  have hnonneg :
      0 ≤ (∫ c, g c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) -
        (∫ c, f c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) := by
    rw [← integral_sub hgi hfi]
    exact integral_nonneg fun c => (hpoint c).1
  have hle :
      (∫ c, g c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) -
        (∫ c, f c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) ≤
      (s 0 : ℝ) *
        (∫ c, t c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) := by
    rw [← integral_sub hgi hfi, ← integral_const_mul]
    exact integral_mono (hgi.sub hfi) (hti.const_mul (s 0 : ℝ))
      (fun c => (hpoint c).2)
  change |(∫ c, f c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
      harmonicFragmentMass W R ζ -
    (∫ c, g c ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
      harmonicFragmentMass W R ζ| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (harmonic_fragment_mass_pos W R ζ),
    abs_sub_comm, abs_of_nonneg hnonneg]
  exact (div_le_div_of_nonneg_right hle (harmonic_fragment_mass_pos W R ζ).le).trans_eq
    (mul_div_assoc _ _ _)

theorem tendsto_of_cutoff_approximations
    (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (K : ℝ) (G : ℝ → ℝ)
    (a s : ℝ) (r : ℝ → ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hr : Tendsto r atTop (𝓝 0))
    (hF : ∀ δ, 0 < δ → δ < a → Tendsto (F δ) atTop (𝓝 (G δ)))
    (happrox : ∀ δ, 0 < δ → δ < a →
      ∀ᶠ x in atTop, |f x - F δ x| ≤ s * (δ + r x))
    (hG : ∀ δ, 0 < δ → δ < a → |K - G δ| ≤ s * δ) :
    Tendsto f atTop (𝓝 K) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := min (a / 2) (ε / (8 * (s + 1)))
  have hden : 0 < 8 * (s + 1) := by positivity
  have hδpos : 0 < δ := by positivity
  have hδa : δ < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδε : δ * (8 * (s + 1)) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hFε := (Metric.tendsto_nhds.mp (hF δ hδpos hδa)) (ε / 4) (by positivity)
  have hrδ := hr.eventually_lt_const hδpos
  filter_upwards [happrox δ hδpos hδa, hFε, hrδ] with x hfx hFx hrx
  have hGδ := hG δ hδpos hδa
  simp only [← Real.dist_eq] at hfx hGδ
  have hsr : s * r x ≤ s * δ := mul_le_mul_of_nonneg_left hrx.le hs
  nlinarith only [hfx, hFx, hGδ, hsr, hδε, hδpos, hε,
    dist_triangle4_right (f x) K (F δ x) (G δ)]

theorem joint_band_laplace_fragmentLaw {m : ℕ} (ζ : ℝ)
    (a : Fin (m + 2) → ℝ) (s : Fin (m + 1) → ℝ≥0)
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (haLast : a (Fin.last (m + 1)) = ζ) :
    (∫ c, Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
      ∂(fragmentLaw ζ)) =
      Real.exp (∑ j, ∫ u in (a j.castSucc)..(a j.succ),
        (Real.exp (-(s j : ℝ) * u) - 1) / u) := by
  classical
  let : IsProbabilityMeasure (fragmentLaw ζ) := fragmentLaw_isProbabilityMeasure ζ
  let I (j : Fin (m + 1)) := Set.Ioc (a j.castSucc) (a j.succ)
  let h (u : ℝ) := ∑ j, (I j).indicator (fun _ => (s j : ℝ)) u
  let k (u : ℝ) := (1 - Real.exp (-h u * u)) / u
  have hI (j : Fin (m + 1)) : MeasurableSet (I j) := measurableSet_Ioc
  have hdis : Pairwise (fun i j : Fin (m + 1) => Disjoint (I i) (I j)) :=
    pairwise_disjoint_adjacent_Ioc a ha.monotone
  have hsub (j : Fin (m + 1)) : I j ⊆ Set.Ioc (0 : ℝ) ζ := by
    rw [← ha0, ← haLast]
    exact Set.Ioc_subset_Ioc (ha.monotone (Fin.zero_le _)) (ha.monotone (Fin.le_last _))
  have hh : Measurable h :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hI j)
  have hh_nonneg (u : ℝ) : 0 ≤ h u :=
    Finset.sum_nonneg fun j _ =>
      Set.indicator_nonneg (fun _ _ => (s j).coe_nonneg) u
  have h_at {u : ℝ} {j : Fin (m + 1)} (hu : u ∈ I j) : h u = s j := by
    dsimp only [h]
    rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem hu _
    · intro i _ hij
      exact Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp (hdis hij) hi hu) _
    · simp
  have hk_nonneg : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) ζ), 0 ≤ k u :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
      simpa only [k, ← neg_div, neg_sub] using
        neg_nonneg.mpr (laplace_kernel_point_bounds (h u) u (hh_nonneg u) hu.1).1
  have hk_scalar_int (j : Fin (m + 1)) :
      Integrable (fun u : ℝ => (1 - Real.exp (-(s j : ℝ) * u)) / u)
        (volume.restrict (Set.Ioc (0 : ℝ) ζ)) := by
    have hζ : 0 ≤ ζ := by
      simpa only [ha0, haLast] using ha.monotone (Fin.zero_le (Fin.last (m + 1)))
    simpa only [IntegrableOn, Pi.neg_def, ← neg_div, neg_sub] using
      (laplace_kernel_intervalIntegrable (s j) 0 ζ (s j).coe_nonneg le_rfl hζ).1.neg
  have hk_point (u : ℝ) :
      k u = ∑ j, (I j).indicator
        (fun u => (1 - Real.exp (-(s j : ℝ) * u)) / u) u := by
    by_cases hex : ∃ j, u ∈ I j
    · obtain ⟨j, hj⟩ := hex
      rw [Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem hj]
        dsimp only [k]
        rw [h_at hj]
      · intro i _ hij
        exact Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp (hdis hij) hi hj) _
      · simp
    · have ho : ∀ j, u ∉ I j := not_exists.mp hex
      simp [k, h, ho]
  have hk_int : Integrable k (volume.restrict (Set.Ioc (0 : ℝ) ζ)) :=
    (integrable_finsetSum Finset.univ fun j _ => (hk_scalar_int j).indicator (hI j)).congr
      (Eventually.of_forall fun u => (hk_point u).symm)
  have hk_sum :
      (∫ u in Set.Ioc (0 : ℝ) ζ, k u) =
        ∑ j, ∫ u in I j, (1 - Real.exp (-(s j : ℝ) * u)) / u := by
    simp_rw [hk_point]
    rw [integral_finsetSum Finset.univ
      (fun j _ => (hk_scalar_int j).indicator (hI j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [setIntegral_indicator (hI j), Set.inter_eq_right.mpr (hsub j)]
  have hstep_int (c : FiniteMeasure ℝ) : Integrable h (c : Measure ℝ) :=
    integrable_finsetSum Finset.univ fun j _ =>
      (integrable_const (s j : ℝ)).indicator (hI j)
  have hstep_integral (c : FiniteMeasure ℝ) :
      (∫ u, h u ∂(c : Measure ℝ)) =
        ∑ j, (s j : ℝ) * fragmentBandMasses a c j := by
    dsimp only [h]
    rw [integral_finsetSum Finset.univ
      (fun j _ => (integrable_const (s j : ℝ)).indicator (hI j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (hI j)]
    simp only [smul_eq_mul, FiniteMeasure.measureReal_eq_coe_coeFn,
      fragmentBandMasses, FiniteMeasure.restrict_mass, I]
    exact mul_comm _ _
  have hpoint (c : FiniteMeasure ℝ) :
      EReal.exp (-((∫⁻ u, ENNReal.ofReal (h u) ∂(c : Measure ℝ)) : EReal)) =
        ENNReal.ofReal
          (Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep_int c)
      (Filter.Eventually.of_forall hh_nonneg), EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg hh_nonneg), ← EReal.coe_neg,
      EReal.exp_coe, hstep_integral]
  have hinner (u : ℝ) (hu : 0 ≤ u) :
      EReal.exp (-((ENNReal.ofReal u * ENNReal.ofReal (h u) : ℝ≥0∞) : EReal)) =
        ENNReal.ofReal (Real.exp (-h u * u)) := by
    rw [mul_comm (ENNReal.ofReal u) (ENNReal.ofReal (h u)),
      ← ENNReal.ofReal_mul (hh_nonneg u), EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (hh_nonneg u) hu),
      ← EReal.coe_neg, EReal.exp_coe]
    simp only [neg_mul]
  have hintensity :
      (∫⁻ u, 1 - EReal.exp
        (-((ENNReal.ofReal u * ENNReal.ofReal (h u) : ℝ≥0∞) : EReal))
        ∂((volume.restrict (Set.Ioc (0 : ℝ) ζ)).withDensity
          (fun u : ℝ => ENNReal.ofReal (1 / u)))) =
        ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) ζ, k u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hk_int hk_nonneg,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change ENNReal.ofReal (1 / u) *
        (1 - EReal.exp
          (-((ENNReal.ofReal u * ENNReal.ofReal (h u) : ℝ≥0∞) : EReal))) =
      ENNReal.ofReal ((1 - Real.exp (-h u * u)) / u)
    rw [hinner u hu.1.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hu.1.le)]
    congr 1
    ring
  have hleft_int : Integrable
      (fun c => Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j)))
      (fragmentLaw ζ) := by
    have hsum : Measurable
        (fun c : FiniteMeasure ℝ => ∑ j, (s j : ℝ) * fragmentBandMasses a c j) :=
      Finset.measurable_fun_sum _ fun j _ =>
        measurable_const.mul (measurable_fragmentBandMasses a).eval
    refine (integrable_const (1 : ℝ)).mono' hsum.neg.exp.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ =>
        mul_nonneg (s j).coe_nonneg (NNReal.coe_nonneg _))
  have horientation :
      (∑ j, ∫ u in (a j.castSucc)..(a j.succ),
        (Real.exp (-(s j : ℝ) * u) - 1) / u) =
        -(∫ u in Set.Ioc (0 : ℝ) ζ, k u) := by
    rw [hk_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_of_le (ha.monotone j.castSucc_le_succ), ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by ring
  have hmain := lintegral_exp_neg_fragmentLaw ζ (fun u => ENNReal.ofReal (h u))
    hh.ennreal_ofReal
  simp_rw [hpoint] at hmain
  rw [← ofReal_integral_eq_lintegral_ofReal hleft_int
      (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _),
    hintensity, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hk_nonneg),
    ← EReal.coe_neg, EReal.exp_coe] at hmain
  rw [horientation]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => Real.exp_nonneg _) (Real.exp_nonneg _)).1 hmain

theorem harmonic_fragment_joint_band_laplace_tendsto
    {m : ℕ} (H : Finset ℕ) (ρ ζ : ℝ)
    (a : Fin (m + 2) → ℝ) (s : Fin (m + 1) → ℝ≥0)
    (hρ : 0 < ρ) (hζ : 0 < ζ)
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (haLast : a (Fin.last (m + 1)) = ζ) :
    let L : FiniteMeasure ℝ → ℝ := fun c =>
      Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
    let K : ℝ := Real.exp (∑ j,
      ∫ u in (a j.castSucc)..(a j.succ),
        (Real.exp (-(s j : ℝ) * u) - 1) / u)
    (∫ c, L c ∂(fragmentLaw ζ)) = K ∧
      Filter.Tendsto
        (fun x : ℝ =>
          let W := presievingModulus H x
          let R := x ^ ρ
          (∫ c, L c
            ∂(harmonicConfigurationMass W R ζ : Measure (FiniteMeasure ℝ))) /
            harmonicFragmentMass W R ζ)
        Filter.atTop (nhds K) := by
  classical
  dsimp only
  refine ⟨joint_band_laplace_fragmentLaw ζ a s ha ha0 haLast, ?_⟩
  obtain ⟨C, _, hseed⟩ := seed_global_bound
  let f (x : ℝ) :=
    (∫ c, Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
      ∂(harmonicConfigurationMass (presievingModulus H x) (x ^ ρ) ζ :
        Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ
  let F (δ x : ℝ) :=
    (∫ c : FiniteMeasure ℝ, Real.exp (-(∑ j, (s j : ℝ) *
        ((c.restrict (Set.Ioc (if j = 0 then δ else a j.castSucc) (a j.succ))).mass : ℝ)))
      ∂(harmonicConfigurationMass (presievingModulus H x) (x ^ ρ) ζ :
        Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ
  let G (δ : ℝ) :=
    Real.exp (∑ j, ∫ u in (if j = 0 then δ else a j.castSucc)..(a j.succ),
      (Real.exp (-(s j : ℝ) * u) - 1) / u)
  have ha1 : 0 < a (0 : Fin (m + 1)).succ := by
    simpa only [ha0] using ha (Fin.succ_pos 0)
  apply tendsto_of_cutoff_approximations f F _ G
    (a (0 : Fin (m + 1)).succ) (s 0 : ℝ) (fun x => C / Real.log (x ^ ρ))
    ha1 (s 0).coe_nonneg (logarithmic_error_vanishes ρ C hρ)
  · intro δ hδ hδa
    let α (j : Fin (m + 1)) : ℝ := if j = 0 then δ else a j.castSucc
    have hα (j : Fin (m + 1)) : 0 < α j := by
      by_cases hj : j = 0
      · simpa [α, hj] using hδ
      · have hp := ha (Fin.castSucc_pos (Fin.pos_iff_ne_zero.mpr hj))
        simpa [α, hj, ha0] using hp
    have hαβ (j : Fin (m + 1)) : α j ≤ a j.succ := by
      by_cases hj : j = 0
      · simpa [α, hj] using hδa.le
      · simpa [α, hj] using ha.monotone j.castSucc_le_succ
    have hβζ (j : Fin (m + 1)) : a j.succ ≤ ζ := by
      rw [← haLast]
      exact ha.monotone (Fin.le_last _)
    have hsub (j : Fin (m + 1)) :
        Set.Ioc (α j) (a j.succ) ⊆ Set.Ioc (a j.castSucc) (a j.succ) := by
      apply Set.Ioc_subset_Ioc_left
      by_cases hj : j = 0
      · simpa [α, hj, ha0] using hδ.le
      · simp [α, hj]
    have hdis : Pairwise (fun i j : Fin (m + 1) =>
        Disjoint (Set.Ioc (α i) (a i.succ)) (Set.Ioc (α j) (a j.succ))) := by
      intro i j hij
      exact (pairwise_disjoint_adjacent_Ioc a ha.monotone hij).mono (hsub i) (hsub j)
    exact harmonic_disjoint_positive_band_laplace_tendsto H ρ ζ α
      (fun j => a j.succ) (fun j => (s j : ℝ)) hρ hζ hα hαβ hβζ hdis
  · intro δ hδ hδa
    filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1] with x hx
    have he := (hseed (presievingModulus H x) (x ^ ρ) ζ δ hx hδ.le).2
    exact (harmonic_joint_laplace_cutoff_bound (presievingModulus H x) (x ^ ρ) ζ
      a ha0 s δ hδ.le hδa.le).trans (mul_le_mul_of_nonneg_left he (s 0).coe_nonneg)
  · intro δ hδ hδa
    exact joint_laplace_kernel_cutoff_bound a ha.monotone ha0 s δ hδ.le hδa.le

end PrimeGap186

namespace MeasureTheory

theorem FiniteMeasure.mass_map_of_aemeasurable
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : FiniteMeasure Ω) {f : Ω → Ω'} (hf : AEMeasurable f (μ : Measure Ω)) :
    (μ.map f).mass = μ.mass := by
  simpa [FiniteMeasure.mass] using μ.map_apply_of_aemeasurable hf .univ

theorem FiniteMeasure.normalize_map
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Nonempty Ω] [Nonempty Ω'] (μ : FiniteMeasure Ω) (hμ : μ ≠ 0)
    {f : Ω → Ω'} (hf : Measurable f) :
    (μ.map f).normalize = μ.normalize.map f := by
  have hmass : (μ.map f).mass = μ.mass :=
    μ.mass_map_of_aemeasurable hf.aemeasurable
  apply ProbabilityMeasure.toMeasure_injective
  rw [(μ.map f).toMeasure_normalize_eq_of_ne_zero (by
      simpa only [← FiniteMeasure.mass_ne_zero_iff, hmass] using hμ),
    ProbabilityMeasure.toMeasure_map, μ.toMeasure_normalize_eq_of_ne_zero hμ,
    Measure.map_smul _ hf.aemeasurable, hmass, FiniteMeasure.toMeasure_map]

theorem FiniteMeasure.inv_toNNReal_smul_eq_mass_div_smul_normalize
    {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω] (μ : FiniteMeasure Ω) (b : ℝ) :
    (b⁻¹).toNNReal • μ =
      (μ.mass.toReal / b).toNNReal • μ.normalize.toFiniteMeasure := by
  nth_rw 1 [μ.self_eq_mass_smul_normalize]
  rw [smul_smul, Real.toNNReal_div μ.mass.coe_nonneg, Real.toNNReal_coe,
    Real.toNNReal_inv, div_eq_mul_inv, mul_comm]

theorem isTightMeasureSet_range_nnreal_pi_of_lintegral_sum_le
    {I ι : Type*} [Fintype ι] (μ : I → Measure (ι → ℝ≥0)) (C : ℝ≥0)
    (hμ : ∀ i, (∫⁻ v, ∑ j, (v j : ℝ≥0∞) ∂μ i) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (C : ℝ≥0∞)) ENNReal.coe_ne_top hε.ne'
  refine ⟨Set.Icc (0 : ι → ℝ≥0) (fun _ ↦ r⁻¹), isCompact_Icc, ?_⟩
  rintro ν ⟨i, rfl⟩
  have hsubset : (Set.Icc (0 : ι → ℝ≥0) (fun _ ↦ r⁻¹))ᶜ ⊆
      {v | ((r⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ∑ j, (v j : ℝ≥0∞)} := by
    intro v hv
    obtain ⟨j, hj⟩ : ∃ j, r⁻¹ < v j := by
      simpa [Set.mem_Icc, Pi.le_def, not_forall] using hv
    exact (ENNReal.coe_le_coe.mpr hj.le).trans
      (Finset.single_le_sum (f := fun j ↦ (v j : ℝ≥0∞))
        (fun _ _ ↦ zero_le) (Finset.mem_univ j))
  calc
    μ i (Set.Icc (0 : ι → ℝ≥0) (fun _ ↦ r⁻¹))ᶜ ≤
        μ i {v | ((r⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ∑ j, (v j : ℝ≥0∞)} :=
      measure_mono hsubset
    _ ≤ (∫⁻ v, ∑ j, (v j : ℝ≥0∞) ∂μ i) / ((r⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      meas_ge_le_lintegral_div (Measurable.aemeasurable (by fun_prop))
        (by simp [hr.ne']) ENNReal.coe_ne_top
    _ ≤ (C : ℝ≥0∞) / ((r⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.div_le_div_right (hμ i) _
    _ ≤ ε := by
      rw [ENNReal.coe_inv hr.ne', div_eq_mul_inv, inv_inv, mul_comm]
      exact hrε.le

theorem tendsto_of_tight_of_joint_nonnegative_laplace
    {d : ℕ} {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (Fin d → ℝ≥0)}
    {ν : ProbabilityMeasure (Fin d → ℝ≥0)}
    (ht : IsTightMeasureSet
      (Set.range (fun i => (μ i : Measure (Fin d → ℝ≥0)))))
    (hL : ∀ s : Fin d → ℝ≥0,
      Tendsto
        (fun i => ∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))
          ∂(μ i : Measure (Fin d → ℝ≥0))) l
        (𝓝 (∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))
          ∂(ν : Measure (Fin d → ℝ≥0))))) :
    Tendsto μ l (𝓝 ν) := by
  classical
  let E := Fin d → ℝ≥0
  have hc (s : Fin d → ℝ≥0) :
      Continuous (fun v : E => Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))) := by
    fun_prop
  have hb (s : Fin d → ℝ≥0) (v : E) :
      ‖Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (by positivity)
  let L : (Fin d → ℝ≥0) → E →ᵇ ℝ := fun s =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun v => Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))) (hc s) 1 (hb s)
  have hzero : L 0 = 1 := by
    ext v
    simp [L]
  have hmul (s t : Fin d → ℝ≥0) : L s * L t = L (s + t) := by
    ext v
    simp [L, ← Real.exp_add, add_mul, Finset.sum_add_distrib, add_comm]
  have hstar (f : E →ᵇ ℝ) : star f = f := by
    ext v
    simp
  let S : Submonoid (E →ᵇ ℝ) :=
    { carrier := Set.range L
      one_mem' := ⟨0, hzero⟩
      mul_mem' := by
        rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨s + t, (hmul s t).symm⟩ }
  let A := StarAlgebra.adjoin ℝ (Set.range L)
  have hstars : star (Set.range L) = Set.range L := by
    ext f
    simp only [Set.mem_star, hstar]
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℝ (Set.range L) := by
    dsimp [A]
    rw [StarAlgebra.adjoin_eq_span, hstars, Set.union_self]
    change Submodule.span ℝ ((Submonoid.closure (S : Set (E →ᵇ ℝ))) : Set (E →ᵇ ℝ)) = _
    rw [Submonoid.closure_eq]
    rfl
  have hsep :
      (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro v w hvw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hvw
    let s : Fin d → ℝ≥0 := Pi.single j 1
    refine ⟨(L s : E → ℝ), ?_, ?_⟩
    · refine ⟨(L s).toContinuousMap, ?_, rfl⟩
      exact StarSubalgebra.mem_map.mpr
        ⟨L s, StarAlgebra.subset_adjoin ℝ (Set.range L) ⟨s, rfl⟩, rfl⟩
    · simpa [L, s, Pi.single_apply, apply_ite] using hj
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ ht hsep
  intro g hg
  change g ∈ A.toSubalgebra.toSubmodule at hg
  rw [hspan] at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    exact hL s
  | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
  | add f g _ _ hf hg =>
    simpa only [FunLike.coe_add, Pi.add_apply, integral_add,
      BoundedContinuousFunction.integrable] using hf.add hg
  | smul a f _ hf =>
    simpa only [FunLike.coe_smul, Pi.smul_apply, integral_smul] using hf.const_smul a

end MeasureTheory

namespace PrimeGap186

theorem measurable_nnreal_fragmentBandMasses {m : ℕ}
    (a : Fin (m + 2) → ℝ) :
    Measurable (fun c : FiniteMeasure ℝ => fun j : Fin (m + 1) =>
      (c.restrict (Set.Ioc (a j.castSucc) (a j.succ))).mass) := by
  apply Measurable.of_eval
  intro j
  exact measurable_coe_nnreal_real_iff.mp
    (measurable_restricted_mass _ measurableSet_Ioc)

theorem normalized_nnreal_band_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℕ) (R ζ : ℝ) {m : ℕ} (a : Fin (m + 2) → ℝ),
      Monotone a → a 0 = 0 → a (Fin.last (m + 1)) = ζ → 0 ≤ ζ → 1 < R →
      (∫⁻ v : Fin (m + 1) → ℝ≥0, ∑ j, (v j : ℝ≥0∞)
        ∂(((harmonicConfigurationMass W R ζ).normalize.map
          (fun c : FiniteMeasure ℝ => fun j : Fin (m + 1) =>
            (c.restrict (Set.Ioc (a j.castSucc) (a j.succ))).mass)) :
            Measure (Fin (m + 1) → ℝ≥0))) ≤
        ENNReal.ofReal (ζ + C / Real.log R) := by
  obtain ⟨C, hC, hbound⟩ := seed_global_bound
  refine ⟨C, hC, ?_⟩
  intro W R ζ m a ha ha0 haLast hζ hR
  have hsum (c : FiniteMeasure ℝ) :
      (∑ j : Fin (m + 1), (c.restrict
        (Set.Ioc (a j.castSucc) (a j.succ))).mass) =
          (c.restrict (Set.Ioc (0 : ℝ) ζ)).mass := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_sum, fragmentBandMasses, ha0, haLast] using
      sum_fragmentBandMasses a ha c
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map (by fun_prop) (measurable_nnreal_fragmentBandMasses a)]
  simp_rw [← ENNReal.ofNNReal_finsetSum, hsum]
  rw [lintegral_coe_eq_integral _ ?_, integral_normalize_harmonicConfigurationMass]
  · exact ENNReal.ofReal_le_ofReal (hbound W R ζ ζ hR hζ).2
  · rw [(harmonicConfigurationMass W R ζ).toMeasure_normalize_eq_of_ne_zero
      (harmonicConfigurationMass_ne_zero W R ζ)]
    exact (integrable_harmonicConfigurationMass W R ζ _
      (measurable_restricted_mass _ measurableSet_Ioc).stronglyMeasurable).smul_measure_nnreal

theorem harmonic_fragment_band_vector_tendsto
    {m : ℕ} (H : Finset ℕ) (ρ ζ : ℝ)
    (a : Fin (m + 2) → ℝ)
    (hρ : 0 < ρ) (hζ : 0 < ζ)
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (haLast : a (Fin.last (m + 1)) = ζ) :
    let P : ProbabilityMeasure (FiniteMeasure ℝ) :=
      ⟨fragmentLaw ζ, fragmentLaw_isProbabilityMeasure ζ⟩
    let ν : FiniteMeasure (Fin (m + 1) → ℝ) :=
      P.toFiniteMeasure.map (fragmentBandMasses a)
    Filter.Tendsto
      (fun x : ℝ =>
        let W := presievingModulus H x
        let R := x ^ ρ
        let V := (harmonicConfigurationMass W R ζ).map (fragmentBandMasses a)
        (V.normalize, ((fragmentNormalization W R)⁻¹).toNNReal • V))
      Filter.atTop
      (nhds (ν.normalize,
        (Real.exp Real.eulerMascheroniConstant * ζ).toNNReal • ν)) := by
  classical
  have hJoint (s : Fin (m + 1) → ℝ≥0) :
      Tendsto
        (fun x : ℝ =>
          (∫ c : FiniteMeasure ℝ,
            Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
              ∂(harmonicConfigurationMass (presievingModulus H x) (x ^ ρ) ζ :
                Measure (FiniteMeasure ℝ))) /
            harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ)
        atTop (𝓝 (∫ c : FiniteMeasure ℝ,
          Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j)) ∂fragmentLaw ζ)) := by
    have h := harmonic_fragment_joint_band_laplace_tendsto H ρ ζ a s hρ hζ ha ha0 haLast
    dsimp only at h
    rw [h.1]
    exact h.2
  let E := Fin (m + 1) → ℝ≥0
  let q : FiniteMeasure ℝ → E := fun c j =>
    (c.restrict (Set.Ioc (a j.castSucc) (a j.succ))).mass
  have hq : Measurable q := measurable_nnreal_fragmentBandMasses a
  let e : E → Fin (m + 1) → ℝ := fun v j => (v j : ℝ)
  have he : Continuous e := by fun_prop
  have hf : Measurable (fragmentBandMasses a) := measurable_fragmentBandMasses a
  let U : ℝ → FiniteMeasure (FiniteMeasure ℝ) := fun x =>
    harmonicConfigurationMass (presievingModulus H x) (x ^ ρ) ζ
  let B : ℝ → ℝ := fun x => fragmentNormalization (presievingModulus H x) (x ^ ρ)
  let μ : ℝ → ProbabilityMeasure E := fun x => (U x).normalize.map q
  let P : ProbabilityMeasure (FiniteMeasure ℝ) :=
    ⟨fragmentLaw ζ, fragmentLaw_isProbabilityMeasure ζ⟩
  let νp : ProbabilityMeasure E := P.map q
  let V : ℝ → FiniteMeasure (Fin (m + 1) → ℝ) :=
    fun x => (U x).map (fragmentBandMasses a)
  let ν : FiniteMeasure (Fin (m + 1) → ℝ) :=
    P.toFiniteMeasure.map (fragmentBandMasses a)
  change Tendsto (fun x => ((V x).normalize, ((B x)⁻¹).toNNReal • V x)) atTop
    (𝓝 (ν.normalize, (Real.exp Real.eulerMascheroniConstant * ζ).toNNReal • ν))
  have htest (s : Fin (m + 1) → ℝ≥0) :
      StronglyMeasurable (fun v : E => Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))) := by
    fun_prop
  have hxLap (x : ℝ) (s : Fin (m + 1) → ℝ≥0) :
      (∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂(μ x : Measure E)) =
        (∫ c : FiniteMeasure ℝ,
          Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j))
            ∂(U x : Measure (FiniteMeasure ℝ))) /
          harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ := by
    dsimp only [μ]
    rw [ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable hq (htest s)]
    exact integral_normalize_harmonicConfigurationMass _ _ _ _
  have hνLap (s : Fin (m + 1) → ℝ≥0) :
      (∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂(νp : Measure E)) =
        ∫ c : FiniteMeasure ℝ,
          Real.exp (-(∑ j, (s j : ℝ) * fragmentBandMasses a c j)) ∂fragmentLaw ζ :=
    integral_map_of_stronglyMeasurable hq (htest s)
  have hLap (s : Fin (m + 1) → ℝ≥0) :
      Tendsto
        (fun x => ∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂(μ x : Measure E))
        atTop
        (𝓝 (∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂(νp : Measure E))) := by
    rw [hνLap s]
    exact (hJoint s).congr' (Eventually.of_forall fun x => (hxLap x s).symm)
  obtain ⟨C, _hC, hbound⟩ := normalized_nnreal_band_moment_bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hρ).eventually_gt_atTop 1).and
      ((logarithmic_error_vanishes ρ C hρ).eventually_le_const zero_lt_one))
  let μ' : ℝ → ProbabilityMeasure E := fun x => μ (max x X)
  have hmoment (x : ℝ) :
      (∫⁻ v : E, ∑ j, (v j : ℝ≥0∞) ∂(μ' x : Measure E)) ≤
        ((ζ + 1).toNNReal : ℝ≥0∞) := by
    obtain ⟨hRx, hEx⟩ := hX (max x X) (le_max_right _ _)
    calc
      _ ≤ ENNReal.ofReal (ζ + C / Real.log ((max x X) ^ ρ)) :=
        hbound (presievingModulus H (max x X)) ((max x X) ^ ρ) ζ
          a ha.monotone ha0 haLast hζ.le hRx
      _ ≤ ENNReal.ofReal (ζ + 1) := ENNReal.ofReal_le_ofReal (add_le_add le_rfl hEx)
      _ = _ := rfl
  have ht : IsTightMeasureSet (Set.range (fun x => (μ' x : Measure E))) :=
    isTightMeasureSet_range_nnreal_pi_of_lintegral_sum_le _ (ζ + 1).toNNReal hmoment
  have hweak' : Tendsto μ' atTop (𝓝 νp) := by
    apply tendsto_of_tight_of_joint_nonnegative_laplace ht
    intro s
    exact (hLap s).comp
      (tendsto_atTop_mono (fun x => le_max_left x X) tendsto_id)
  have hweak : Tendsto μ atTop (𝓝 νp) := by
    apply hweak'.congr'
    filter_upwards [eventually_ge_atTop X] with x hx
    simp only [μ', max_eq_left hx]
  have hcompose (Q : ProbabilityMeasure (FiniteMeasure ℝ)) :
      (Q.map q).map e = Q.map (fragmentBandMasses a) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map he.measurable hq)
  have hμMap (x : ℝ) :
      (μ x).map e = (V x).normalize := by
    dsimp only [μ, V]
    rw [hcompose]
    exact ((U x).normalize_map (harmonicConfigurationMass_ne_zero _ _ _) hf).symm
  have hνMap : νp.map e = ν.normalize := by
    dsimp only [νp]
    rw [hcompose]
    change P.map (fragmentBandMasses a) =
      (P.map (fragmentBandMasses a)).toFiniteMeasure.normalize
    exact (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self
      (P.map (fragmentBandMasses a))).symm
  have hprob : Tendsto (fun x => (V x).normalize) atTop (𝓝 ν.normalize) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ νp hweak he
    rw [hνMap] at h
    exact h.congr' (Eventually.of_forall hμMap)
  have hνFinite : ν.normalize.toFiniteMeasure = ν := by
    change (P.map (fragmentBandMasses a)).toFiniteMeasure.normalize.toFiniteMeasure =
      (P.map (fragmentBandMasses a)).toFiniteMeasure
    rw [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]
  have hmass (x : ℝ) :
      (V x).mass.toReal = harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ := by
    dsimp only [V]
    rw [FiniteMeasure.mass_map_of_aemeasurable _ hf.aemeasurable]
    exact harmonicConfigurationMass_mass _ _ _
  have hscalar (x : ℝ) :
      ((B x)⁻¹).toNNReal • V x =
        (harmonicFragmentMass (presievingModulus H x) (x ^ ρ) ζ / B x).toNNReal •
          (V x).normalize.toFiniteMeasure := by
    rw [FiniteMeasure.inv_toNNReal_smul_eq_mass_div_smul_normalize, hmass x]
  have hscaled := (tendsto_real_toNNReal
    (harmonic_fragment_normalizer_tendsto H ρ ζ hρ hζ)).smul
      ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hprob)
  rw [hνFinite] at hscaled
  exact hprob.prodMk_nhds (hscaled.congr'
    (Eventually.of_forall fun x => (hscalar x).symm))

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

theorem card_divisors_pow_le_zeta_pow
    (K n : ℕ) (hn : 0 < n) :
    (Nat.divisors n).card ^ K ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ K)) n := by
  induction K generalizing n with
  | zero => simp [hn.ne']
  | succ K ih =>
    rw [pow_succ 2 K, mul_two,
      pow_add (ArithmeticFunction.zeta : ArithmeticFunction ℕ), ArithmeticFunction.mul_apply]
    calc
      n.divisors.card ^ (K + 1) =
          ∑ p ∈ n.divisorsAntidiagonal, n.divisors.card ^ K := by
        simp [← Nat.map_div_right_divisors, pow_succ, mul_comm]
      _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
          (ArithmeticFunction.zeta ^ (2 ^ K)) p.1 *
            (ArithmeticFunction.zeta ^ (2 ^ K)) p.2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hpos := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
        calc
          _ ≤ (p.1.divisors.card * p.2.divisors.card) ^ K :=
            Nat.pow_le_pow_left (by
              rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.divisors_mul]
              exact Finset.card_mul_le) K
          _ = p.1.divisors.card ^ K * p.2.divisors.card ^ K := mul_pow _ _ _
          _ ≤ _ := Nat.mul_le_mul (ih _ (Nat.pos_of_ne_zero hpos.1))
            (ih _ (Nat.pos_of_ne_zero hpos.2))

theorem sum_zeta_pow_div_le_harmonic_pow (j X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) / (n : ℝ)) ≤
      (harmonic X : ℝ) ^ j := by
  have hweight (f g : ArithmeticFunction ℝ) :
      (f * g).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) =
        f.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) *
          g.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
    ext n
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.mul_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    rw [div_mul_div_comm, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp ha).1]
  have hconv (f g : ArithmeticFunction ℕ) :
      (∑ n ∈ Finset.Icc 1 X, ((f * g) n : ℝ) / (n : ℝ)) ≤
        (∑ n ∈ Finset.Icc 1 X, (f n : ℝ) / (n : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (g n : ℝ) / (n : ℝ)) := by
    have hreindex := ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter
      ((f : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ))
      ((g : ArithmeticFunction ℝ).pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)) X
    rw [← hweight, ← ArithmeticFunction.natCoe_mul] at hreindex
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.id_apply] at hreindex
    rw [← Finset.Icc_succ_left_eq_Ioc (0 : ℕ) X] at hreindex
    calc
      _ = ∑ a ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X with a.1 * a.2 ≤ X,
          ((f a.1 : ℝ) / (a.1 : ℝ)) * ((g a.2 : ℝ) / (a.2 : ℝ)) := hreindex
      _ ≤ ∑ a ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
          ((f a.1 : ℝ) / (a.1 : ℝ)) * ((g a.2 : ℝ) / (a.2 : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro a ha hnot
        positivity
      _ = _ := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
  have hzeta : (∑ n ∈ Finset.Icc 1 X,
      (ArithmeticFunction.zeta n : ℝ) / (n : ℝ)) = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro n hn
    rw [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1),
      Nat.cast_one, one_div]
  have hHnonneg : 0 ≤ (harmonic X : ℝ) := by unfold harmonic; positivity
  induction j with
  | zero =>
    by_cases hX : X = 0 <;>
      simp [ArithmeticFunction.one_apply, ite_div, hX, Nat.one_le_iff_ne_zero]
  | succ j ih =>
    calc
      _ ≤ (∑ n ∈ Finset.Icc 1 X,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) / (n : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.zeta n : ℝ) / (n : ℝ)) := by
        simpa only [pow_succ] using
          hconv ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) ArithmeticFunction.zeta
      _ ≤ (harmonic X : ℝ) ^ j * (harmonic X : ℝ) := by
        rw [hzeta]
        exact mul_le_mul_of_nonneg_right ih hHnonneg
      _ = _ := (pow_succ _ _).symm

theorem sum_card_divisors_pow_le_mul_log_pow (K X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, ((Nat.divisors n).card : ℝ) ^ K) ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1) := by
  let j : ℕ := 2 ^ K - 1
  have hj : j + 1 = 2 ^ K := Nat.sub_add_cancel Nat.one_le_two_pow
  have hz := congrArg (fun z : ℕ => (z : ℝ))
    (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) X)
  push_cast at hz
  rw [← Finset.Icc_succ_left_eq_Ioc (0 : ℕ) X] at hz
  simp only [ArithmeticFunction.natCoe_nat, ← pow_succ, hj] at hz
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ K)) n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast card_divisors_pow_le_zeta_pow K n
        (Finset.mem_Icc.mp hn).1
    _ = ∑ n ∈ Finset.Icc 1 X,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) *
          ((X / n : ℕ) : ℝ) := hz
    _ ≤ ∑ n ∈ Finset.Icc 1 X,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) *
          ((X : ℝ) / (n : ℝ)) :=
      Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
    _ = (X : ℝ) * ∑ n ∈ Finset.Icc 1 X,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) / (n : ℝ) := by
      simp [Finset.mul_sum, mul_div_left_comm]
    _ ≤ (X : ℝ) * (harmonic X : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left (sum_zeta_pow_div_le_harmonic_pow j X) (Nat.cast_nonneg X)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold harmonic; positivity) (harmonic_le_one_add_log X) j)
      (Nat.cast_nonneg X)

theorem div_totient_le_card_divisors (q : ℕ) :
    (q : ℝ) / (q.totient : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  have hφ := Nat.totient_pos.mpr hq
  apply (div_le_iff₀ (Nat.cast_pos.mpr hφ)).mpr
  have h := Finset.sum_le_sum fun d (hd : d ∈ q.divisors) ↦
    Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  rw [Nat.sum_totient, Finset.sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

end PrimeGap186

section
open Polynomial

universe u v w

namespace PrimeGap186

open Classical in

noncomputable def mobiusDenominator {K : Type u} [Field K]
    (S : Finset K) (z₀ b : K) : K[X] :=
  (if b = 0 then 1 else X) *
    ∏ z ∈ S.erase z₀, (X - C ((z - z₀)⁻¹))

open Classical in

noncomputable def mobiusNumerator {K : Type u} [Field K]
    (S : Finset K) (a : K → K) (z₀ b c : K) : K[X] :=
  let Q := S.erase z₀
  let J : K[X] := if b = 0 then 1 else X
  let P : K[X] := ∏ z ∈ Q, (X - C ((z - z₀)⁻¹))
  let c' := c + b * z₀ + ∑ z ∈ Q, a z / (z₀ - z)
  (C (a z₀) * X + C c') * mobiusDenominator S z₀ b + C b * P -
    ∑ z ∈ Q, C (a z / (z₀ - z) ^ 2) * J *
      ∏ v ∈ Q.erase z, (X - C ((v - z₀)⁻¹))

noncomputable def clearedTraceNumerator {K : Type u} [CommSemiring K]
    (p m : ℕ) (A D : K[X]) : K[X] :=
  ∑ j ∈ Finset.range m, expand K (p ^ j) A * D ^ (p ^ (m - 1) - p ^ j)

theorem scalar_sub_of_natDegree_lt {K : Type*} [Field K]
    {B N : K[X]} (h : B.natDegree < N.natDegree) (hN : N ≠ 0) (t : K) :
    C t * B - N ≠ 0 ∧ (C t * B - N).natDegree = N.natDegree ∧
      (C t * B - N).leadingCoeff = -N.leadingCoeff := by
  have hl := (natDegree_C_mul_le t B).trans_lt h
  have hc := leadingCoeff_sub_of_degree_lt' (degree_lt_degree hl)
  refine ⟨?_, natDegree_sub_eq_right_of_natDegree_lt hl, hc⟩
  simpa only [← leadingCoeff_ne_zero, hc, neg_ne_zero] using hN

theorem clearedTraceNumerator_degrees
    {K : Type u} [Field K] (p m : ℕ) (hp : 1 < p) (hm : 0 < m)
    (A D : K[X]) (hD : D ≠ 0) (hAD : A.natDegree = D.natDegree + 1) :
    let d := D.natDegree
    let T := p ^ (m - 1)
    let L := p ^ (2 * m - 1)
    let B := D ^ T
    let N := clearedTraceNumerator p m A D
    let BH := expand K (p ^ m) B
    let NH := expand K (p ^ m) N
    let U : ℕ → K[X] := fun j => expand K (p ^ j) A * D ^ (T - p ^ j)
    A ≠ 0 ∧ 0 < T ∧
    (∀ j ∈ Finset.range m,
      p ^ j ≤ T ∧ U j ≠ 0 ∧ (U j).natDegree = d * T + p ^ j) ∧
    (∀ j ∈ Finset.range m, j ≠ m - 1 →
      (U j).natDegree < (U (m - 1)).natDegree) ∧
    (U (m - 1)).leadingCoeff = A.leadingCoeff ∧
    B ≠ 0 ∧ N ≠ 0 ∧ BH ≠ 0 ∧ NH ≠ 0 ∧
    B.natDegree = d * T ∧ N.natDegree = (d + 1) * T ∧
    BH.natDegree = d * L ∧ NH.natDegree = (d + 1) * L ∧
    N.leadingCoeff = A.leadingCoeff ∧ NH.leadingCoeff = A.leadingCoeff ∧
    (∀ t : K,
      C t * B - N ≠ 0 ∧
      (C t * B - N).natDegree = (d + 1) * T ∧
      (C t * B - N).leadingCoeff = -A.leadingCoeff) ∧
    (∀ (E : Type v) [Field E] (φ : K →+* E),
      let AE := A.map φ
      let DE := D.map φ
      let BE := B.map φ
      let NE := N.map φ
      let BHE := BH.map φ
      let NHE := NH.map φ
      let UE : ℕ → E[X] := fun j => (U j).map φ
      AE ≠ 0 ∧ DE ≠ 0 ∧ AE.natDegree = d + 1 ∧ DE.natDegree = d ∧
      (∀ j ∈ Finset.range m,
        UE j = expand E (p ^ j) AE * DE ^ (T - p ^ j) ∧
        UE j ≠ 0 ∧ (UE j).natDegree = d * T + p ^ j) ∧
      (∀ j ∈ Finset.range m, j ≠ m - 1 →
        (UE j).natDegree < (UE (m - 1)).natDegree) ∧
      (UE (m - 1)).leadingCoeff = φ A.leadingCoeff ∧
      BE = DE ^ T ∧ NE = clearedTraceNumerator p m AE DE ∧
      BHE = expand E (p ^ m) BE ∧ NHE = expand E (p ^ m) NE ∧
      BE ≠ 0 ∧ NE ≠ 0 ∧ BHE ≠ 0 ∧ NHE ≠ 0 ∧
      BE.natDegree = d * T ∧ NE.natDegree = (d + 1) * T ∧
      BHE.natDegree = d * L ∧ NHE.natDegree = (d + 1) * L ∧
      NE.leadingCoeff = φ A.leadingCoeff ∧ NHE.leadingCoeff = φ A.leadingCoeff ∧
      (∀ t : E,
        C t * BE - NE ≠ 0 ∧
        (C t * BE - NE).natDegree = (d + 1) * T ∧
        (C t * BE - NE).leadingCoeff = -φ A.leadingCoeff)) := by
  classical
  intro d T L B N BH NH U
  have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp
  have hT : 0 < T := Nat.pow_pos hp0
  have hA : A ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by simp [hAD])
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hU : ∀ j ∈ Finset.range m,
      p ^ j ≤ T ∧ U j ≠ 0 ∧ (U j).natDegree = d * T + p ^ j := by
    intro j hj
    have hjle : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
    have hjp : p ^ j ≤ T := Nat.pow_le_pow_right hp0 hjle
    have hExp : expand K (p ^ j) A ≠ 0 := (Polynomial.expand_ne_zero (Nat.pow_pos hp0)).mpr hA
    have hPow : D ^ (T - p ^ j) ≠ 0 := pow_ne_zero _ hD
    refine ⟨hjp, mul_ne_zero hExp hPow, ?_⟩
    simp only [U, Polynomial.natDegree_mul hExp hPow, Polynomial.natDegree_expand,
      Polynomial.natDegree_pow, hAD]
    dsimp only [d]
    have heq : T - p ^ j + p ^ j = T := Nat.sub_add_cancel hjp
    linear_combination D.natDegree * heq
  have hlast : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have htopdeg := (hU (m - 1) hlast).2.2
  have hlt : ∀ j ∈ Finset.range m, j ≠ m - 1 →
      (U j).natDegree < (U (m - 1)).natDegree := by
    intro j hj hne
    rw [(hU j hj).2.2, htopdeg]
    apply Nat.add_lt_add_left
    apply Nat.pow_lt_pow_right hp
    have := Finset.mem_range.mp hj
    omega
  have htopLC : (U (m - 1)).leadingCoeff = A.leadingCoeff := by
    simp only [U, T, Nat.sub_self, pow_zero, mul_one]
    exact Polynomial.leadingCoeff_expand (Nat.pow_pos hp0)
  have hlow : (∑ j ∈ Finset.range (m - 1), U j).natDegree < (U (m - 1)).natDegree := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 ?_)
    · change 0 < (U (m - 1)).natDegree
      rw [htopdeg]
      omega
    · intro j hj
      exact hlt j (Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans_le (Nat.sub_le _ _)))
        (ne_of_lt (Finset.mem_range.mp hj))
  have hNsum : N = (∑ j ∈ Finset.range (m - 1), U j) + U (m - 1) := by
    change (∑ j ∈ Finset.range m, U j) = _
    conv_lhs => rw [← hm1, Finset.sum_range_succ]
  have hNlc : N.leadingCoeff = A.leadingCoeff := by
    rw [hNsum, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlow), htopLC]
  have hNne : N ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (hNlc ▸ Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hNdeg : N.natDegree = (d + 1) * T := by
    rw [hNsum, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlow, htopdeg]
    change d * T + T = (d + 1) * T
    ring
  have hBne : B ≠ 0 := pow_ne_zero _ hD
  have hBdeg : B.natDegree = d * T := by simp [B, d, Polynomial.natDegree_pow, mul_comm]
  have hBHne : BH ≠ 0 := (Polynomial.expand_ne_zero (Nat.pow_pos hp0)).mpr hBne
  have hNHne : NH ≠ 0 := (Polynomial.expand_ne_zero (Nat.pow_pos hp0)).mpr hNne
  have hL : T * p ^ m = L := by
    dsimp only [L, T]
    rw [← pow_add]
    congr 1
    omega
  have hBHdeg : BH.natDegree = d * L := by
    simp only [BH, Polynomial.natDegree_expand, hBdeg, mul_assoc, hL]
  have hNHdeg : NH.natDegree = (d + 1) * L := by
    simp only [NH, Polynomial.natDegree_expand, hNdeg, mul_assoc, hL]
  have hNHlc : NH.leadingCoeff = A.leadingCoeff := by
    simp only [NH, Polynomial.leadingCoeff_expand (Nat.pow_pos hp0), hNlc]
  have hBNlt : B.natDegree < N.natDegree := by rw [hBdeg, hNdeg]; nlinarith
  have hdiff : ∀ t : K, C t * B - N ≠ 0 ∧ (C t * B - N).natDegree = (d + 1) * T ∧
      (C t * B - N).leadingCoeff = -A.leadingCoeff := by
    intro t
    simpa only [hNdeg, hNlc] using scalar_sub_of_natDegree_lt hBNlt hNne t
  refine ⟨hA, hT, hU, hlt, htopLC, hBne, hNne, hBHne, hNHne, hBdeg,
    hNdeg, hBHdeg, hNHdeg, hNlc, hNHlc, hdiff, ?_⟩
  intro E _ φ AE DE BE NE BHE NHE UE
  have hBE : BE = DE ^ T := by simp [BE, DE, B]
  have hNE : NE = clearedTraceNumerator p m AE DE := by
    dsimp only [NE, N]
    delta clearedTraceNumerator
    simp [AE, DE, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_expand, Polynomial.map_pow]
  have hBHE : BHE = expand E (p ^ m) BE := Polynomial.map_expand
  have hNHE : NHE = expand E (p ^ m) NE := Polynomial.map_expand
  refine ⟨Polynomial.map_ne_zero hA, Polynomial.map_ne_zero hD,
    (Polynomial.natDegree_map φ).trans hAD, Polynomial.natDegree_map φ,
    ?_, ?_, ?_, hBE, hNE, hBHE, hNHE,
    Polynomial.map_ne_zero hBne, Polynomial.map_ne_zero hNne,
    Polynomial.map_ne_zero hBHne, Polynomial.map_ne_zero hNHne,
    (Polynomial.natDegree_map φ).trans hBdeg, (Polynomial.natDegree_map φ).trans hNdeg,
    (Polynomial.natDegree_map φ).trans hBHdeg, (Polynomial.natDegree_map φ).trans hNHdeg,
    (Polynomial.leadingCoeff_map φ).trans (congrArg φ hNlc),
    (Polynomial.leadingCoeff_map φ).trans (congrArg φ hNHlc), ?_⟩
  · intro j hj
    refine ⟨?_, Polynomial.map_ne_zero (hU j hj).2.1,
      (Polynomial.natDegree_map φ).trans (hU j hj).2.2⟩
    simp [UE, U, AE, DE, Polynomial.map_mul, Polynomial.map_expand, Polynomial.map_pow]
  · intro j hj hn
    simpa only [UE, Polynomial.natDegree_map] using hlt j hj hn
  · exact (Polynomial.leadingCoeff_map φ).trans (congrArg φ htopLC)
  · intro t
    have hltE : BE.natDegree < NE.natDegree := by
      simpa only [BE, NE, Polynomial.natDegree_map] using hBNlt
    simpa only [show NE.natDegree = (d + 1) * T from (Polynomial.natDegree_map φ).trans hNdeg,
      show NE.leadingCoeff = φ A.leadingCoeff from
        (Polynomial.leadingCoeff_map φ).trans (congrArg φ hNlc)] using
        scalar_sub_of_natDegree_lt hltE (Polynomial.map_ne_zero hNne) t

theorem zmod_expand_eq_pow (p n : ℕ) [Fact p.Prime] (g : (ZMod p)[X]) :
    expand (ZMod p) (p ^ n) g = g ^ (p ^ n) := by
  simpa [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, iterateFrobenius_def] using
    Polynomial.map_iterateFrobenius_expand p g n

theorem clearedTraceNumerator_trace
    (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    {E : Type u} [Field E] [Finite E] [Algebra (ZMod p) E]
    (hfinrank : Module.finrank (ZMod p) E = 2 * m)
    (A D : (ZMod p)[X]) (x : E)
    (hx : (D.map (algebraMap (ZMod p) E)).eval x ≠ 0) :
    let φ : ZMod p →+* E := algebraMap (ZMod p) E
    let T := p ^ (m - 1)
    let B := D ^ T
    let N := clearedTraceNumerator p m A D
    let BH := expand (ZMod p) (p ^ m) B
    let NH := expand (ZMod p) (p ^ m) N
    let AE := A.map φ
    let DE := D.map φ
    let BE := B.map φ
    let NE := N.map φ
    let BHE := BH.map φ
    let NHE := NH.map φ
    let f := AE.eval x / DE.eval x
    BE.eval x = DE.eval x ^ T ∧ BE.eval x ≠ 0 ∧
    BHE.eval x = BE.eval x ^ (p ^ m) ∧ BHE.eval x ≠ 0 ∧
    NHE.eval x = NE.eval x ^ (p ^ m) ∧
    NE.eval x / BE.eval x = (∑ j ∈ Finset.range m, f ^ (p ^ j)) ∧
    NHE.eval x / BHE.eval x = (∑ j ∈ Finset.range m, f ^ (p ^ (m + j))) ∧
    φ (Algebra.trace (ZMod p) E f) =
      NE.eval x / BE.eval x + NHE.eval x / BHE.eval x ∧
    (∀ t : ZMod p, Algebra.trace (ZMod p) E f = t ↔
      NHE.eval x * BE.eval x =
        BHE.eval x * (φ t * BE.eval x - NE.eval x)) := by
  classical
  intro φ T B N BH NH AE DE BE NE BHE NHE f
  let : CharP E p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (ZMod p) E) p
  have hBE : BE.eval x = DE.eval x ^ T := by
    simp [BE, B, DE]
  have hBE0 : BE.eval x ≠ 0 := by rw [hBE]; exact pow_ne_zero _ hx
  have hBHE : BHE.eval x = BE.eval x ^ (p ^ m) := by
    simp only [BHE, BH, zmod_expand_eq_pow, Polynomial.map_pow, Polynomial.eval_pow, BE]
  have hBHE0 : BHE.eval x ≠ 0 := by rw [hBHE]; exact pow_ne_zero _ hBE0
  have hNHE : NHE.eval x = NE.eval x ^ (p ^ m) := by
    simp only [NHE, NH, zmod_expand_eq_pow, Polynomial.map_pow, Polynomial.eval_pow, NE]
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have hlow : NE.eval x / BE.eval x = ∑ j ∈ Finset.range m, f ^ (p ^ j) := by
    rw [hBE]
    dsimp only [NE, N, clearedTraceNumerator]
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp : p ^ j ≤ T := Nat.pow_le_pow_right hp0 (by have := Finset.mem_range.mp hj; omega)
    rw [Polynomial.map_mul, Polynomial.map_pow, zmod_expand_eq_pow,
      Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
    change AE.eval x ^ (p ^ j) * DE.eval x ^ (T - p ^ j) / DE.eval x ^ T = _
    dsimp only [f]
    rw [div_pow]
    have hxq : DE.eval x ≠ 0 := hx
    rw [← pow_sub_mul_pow (DE.eval x) hjp]
    field_simp [hxq]
  have hhigh : NHE.eval x / BHE.eval x = ∑ j ∈ Finset.range m, f ^ (p ^ (m + j)) := by
    rw [hNHE, hBHE, ← div_pow, hlow, sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [← pow_mul, ← pow_add, add_comm]
  have htr : φ (Algebra.trace (ZMod p) E f) = NE.eval x / BE.eval x + NHE.eval x / BHE.eval x := by
    rw [hlow, hhigh]
    simpa only [Nat.card_eq_fintype_card, ZMod.card, hfinrank,
      show 2 * m = m + m by omega, Finset.sum_range_add] using
      FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E f
  refine ⟨hBE, hBE0, hBHE, hBHE0, hNHE, hlow, hhigh, htr, ?_⟩
  intro t
  rw [← φ.injective.eq_iff, htr]
  constructor <;> intro h <;> field_simp [hBE0, hBHE0] at h ⊢ <;> linear_combination h

open Classical in
theorem mobius_normalization
    {K : Type u} {E : Type v} [Field K] [Field E]
    (φ : K →+* E) (S : Finset K) (a : K → K) (z₀ b c : K)
    (hz₀ : z₀ ∈ S) (ha : ∀ z ∈ S, a z ≠ 0) :
    let Q := S.erase z₀
    let w : K → K := fun z => (z - z₀)⁻¹
    let J : K[X] := if b = 0 then 1 else X
    let P : K[X] := ∏ z ∈ Q, (X - C (w z))
    let F : Finset K := Q.image w ∪ (if b = 0 then ∅ else {0})
    let s := S.card + if b = 0 then 0 else 1
    let D := mobiusDenominator S z₀ b
    let A := mobiusNumerator S a z₀ b c
    let DE := D.map φ
    let AE := A.map φ
    D.Monic ∧ D ≠ 0 ∧ A ≠ 0 ∧
    D.natDegree = s - 1 ∧ A.natDegree = s ∧ A.leadingCoeff = a z₀ ∧
    Set.InjOn w (↑Q : Set K) ∧
    (∀ z ∈ Q, w z ≠ 0 ∧ -a z / (z₀ - z) ^ 2 ≠ 0) ∧
    Set.InjOn (fun z => φ (w z)) (↑Q : Set K) ∧
    (∀ z ∈ Q, φ (w z) ≠ 0 ∧ φ (-a z / (z₀ - z) ^ 2) ≠ 0) ∧
    F.card = s - 1 ∧ (0 ∈ F ↔ b ≠ 0) ∧
    (∀ u : E, DE.eval u ≠ 0 ↔
      (b = 0 ∨ u ≠ 0) ∧ ∀ z ∈ Q, u ≠ φ (w z)) ∧
    (∀ z ∈ Q,
      D.eval (w z) = 0 ∧
      A.eval (w z) =
        (-a z / (z₀ - z) ^ 2) * J.eval (w z) *
          (∏ v ∈ Q.erase z, (w z - w v)) ∧
      A.eval (w z) ≠ 0 ∧
      DE.eval (φ (w z)) = 0 ∧
      AE.eval (φ (w z)) =
        φ ((-a z / (z₀ - z) ^ 2) * J.eval (w z) *
          ∏ v ∈ Q.erase z, (w z - w v)) ∧
      AE.eval (φ (w z)) ≠ 0) ∧
    (b ≠ 0 →
      A.eval 0 = b * P.eval 0 ∧ A.eval 0 ≠ 0 ∧
      AE.eval 0 = φ (b * P.eval 0) ∧ AE.eval 0 ≠ 0) ∧
    (∀ u : E, u ≠ 0 →
      (DE.eval u ≠ 0 ↔ ∀ z ∈ S, φ z₀ + u⁻¹ ≠ φ z)) ∧
    (∀ u : E, u ≠ 0 → DE.eval u ≠ 0 →
      AE.eval u / DE.eval u =
        φ b * (φ z₀ + u⁻¹) + φ c +
          ∑ z ∈ S, φ (a z) / (φ z₀ + u⁻¹ - φ z)) ∧
    Set.BijOn (fun x : E => (x - φ z₀)⁻¹)
      {x : E | ∀ z ∈ S, x ≠ φ z}
      {u : E | u ≠ 0 ∧ DE.eval u ≠ 0} ∧
    (∀ x : E, (∀ z ∈ S, x ≠ φ z) →
      φ z₀ + ((x - φ z₀)⁻¹)⁻¹ = x) ∧
    (∀ u : E, u ≠ 0 ∧ DE.eval u ≠ 0 →
      ((φ z₀ + u⁻¹) - φ z₀)⁻¹ = u) ∧
    (b = 0 → DE.eval 0 ≠ 0 ∧ AE.eval 0 = φ c * DE.eval 0) ∧
    (b ≠ 0 → DE.eval 0 = 0) := by
  intro Q w J P F s D A DE AE
  let c' := c + b * z₀ + ∑ z ∈ Q, a z / (z₀ - z)
  have hQ (z : K) (hz : z ∈ Q) : z ≠ z₀ ∧ z ∈ S := Finset.mem_erase.mp hz
  have hspos : 0 < S.card := Finset.card_pos.mpr ⟨z₀, hz₀⟩
  have hcard : Q.card = S.card - 1 := Finset.card_erase_of_mem hz₀
  have hw : Function.Injective w := inv_injective.comp sub_left_injective
  have hw0 (z : K) (hz : z ∈ Q) : w z ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (hQ z hz).1)
  have hdelt (z : K) (hz : z ∈ Q) : z₀ - z ≠ 0 := sub_ne_zero.mpr (hQ z hz).1.symm
  have hres (z : K) (hz : z ∈ Q) : -a z / (z₀ - z) ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (ha z (hQ z hz).2)) (pow_ne_zero _ (hdelt z hz))
  have hwi : Set.InjOn w (↑Q : Set K) := hw.injOn
  have hwEi : Set.InjOn (fun z => φ (w z)) (↑Q : Set K) := (φ.injective.comp hw).injOn
  have hzimg : 0 ∉ Q.image w := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz eq
    exact hw0 z hz eq
  have hDP : D = J * P := rfl
  have hPmono : P.Monic := Polynomial.monic_prod_X_sub_C w Q
  have hPdeg : P.natDegree = Q.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Q w
  have hJmono : J.Monic := by
    by_cases hb : b = 0 <;> simp [J, hb, Polynomial.monic_X]
  have hDmono : D.Monic := hDP ▸ hJmono.mul hPmono
  have hDdeg : D.natDegree = s - 1 := by
    rw [hDP, Polynomial.natDegree_mul hJmono.ne_zero hPmono.ne_zero, hPdeg]
    by_cases hb : b = 0
    · simp only [J, hb, ↓reduceIte, Polynomial.natDegree_one, zero_add]
      simpa [s, hb] using hcard
    · simp only [J, hb, ↓reduceIte, Polynomial.natDegree_X]
      simp only [s, hb, ↓reduceIte, hcard]
      omega
  have hJdeg : J.natDegree + Q.card = D.natDegree := by
    rw [hDP, Polynomial.natDegree_mul hJmono.ne_zero hPmono.ne_zero, hPdeg]
  have hsD : D.natDegree + 1 = s := by rw [hDdeg]; dsimp only [s]; split_ifs <;> omega
  have haz₀ : a z₀ ≠ 0 := ha z₀ hz₀
  have hAform : A = (C (a z₀) * X + C c') * D + C b * P -
      ∑ z ∈ Q, C (a z / (z₀ - z) ^ 2) * J *
        ∏ v ∈ Q.erase z, (X - C (w v)) := rfl
  have hlin : (C (a z₀) * X + C c').natDegree = 1 := Polynomial.natDegree_linear haz₀
  have hlinlc : (C (a z₀) * X + C c').leadingCoeff = a z₀ :=
    Polynomial.leadingCoeff_linear haz₀
  let G : K[X] := (C (a z₀) * X + C c') * D
  let R : K[X] := ∑ z ∈ Q, C (a z / (z₀ - z) ^ 2) * J *
        ∏ v ∈ Q.erase z, (X - C (w v))
  have hGdeg : G.natDegree = s := by
    rw [show G = (C (a z₀) * X + C c') * D from rfl,
      Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hlin]; omega))
        hDmono.ne_zero, hlin]
    simpa [Nat.add_comm] using hsD
  have hGlc : G.leadingCoeff = a z₀ := by
    simp only [G, Polynomial.leadingCoeff_mul, hlinlc, hDmono.leadingCoeff, mul_one]
  have hCb : (C b * P).natDegree ≤ D.natDegree := le_trans (Polynomial.natDegree_C_mul_le b P) (by
    rw [hPdeg, ← hJdeg]
    omega)
  have hR : R.natDegree ≤ D.natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro z hz
    calc
      _ ≤ J.natDegree + (∏ v ∈ Q.erase z, (X - C (w v))).natDegree :=
        Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ J) _)
      _ = J.natDegree + (Q.erase z).card := by
        rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
      _ ≤ J.natDegree + Q.card := Nat.add_le_add_left Finset.card_erase_le _
      _ = D.natDegree := hJdeg
  have ht : D.natDegree < G.natDegree := by rw [hGdeg, ← hsD]; omega
  have hplus : (G + C b * P).natDegree = s :=
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt (hCb.trans_lt ht)).trans hGdeg
  have hpluslc : (G + C b * P).leadingCoeff = a z₀ := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree (hCb.trans_lt ht)),
      hGlc]
  have hRlt : R.natDegree < (G + C b * P).natDegree := by
    rw [hplus]
    exact hR.trans_lt (by simpa [hGdeg] using ht)
  have hAdeg : A.natDegree = s := by
    rw [hAform]
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hRlt).trans hplus
  have hAlc : A.leadingCoeff = a z₀ := by
    rw [hAform]
    exact
      (Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hRlt)).trans hpluslc
  have hAne : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hAlc ▸ haz₀)
  have hFcard : F.card = s - 1 := by
    by_cases hb : b = 0 <;>
      simp [F, s, hb, hzimg, Finset.card_image_of_injOn hwi, hcard, Nat.sub_add_cancel hspos]
  have hFzero : (0 ∈ F ↔ b ≠ 0) := by
    by_cases hb : b = 0 <;> simp [F, hb, hzimg]
  have hJE (u : E) : (J.map φ).eval u = if b = 0 then 1 else u := by
    by_cases hb : b = 0 <;> simp [J, hb]
  have hPE (q : Finset K) (u : E) :
      ((∏ z ∈ q, (X - C (w z))).map φ).eval u = ∏ z ∈ q, (u - φ (w z)) := by
    simp [Polynomial.map_prod, Polynomial.eval_prod]
  have hDEE (u : E) : DE.eval u = (if b = 0 then 1 else u) * ∏ z ∈ Q, (u - φ (w z)) := by
    simp only [DE, hDP, Polynomial.map_mul, Polynomial.eval_mul, hJE, P, hPE]
  have hDEreg (u : E) : DE.eval u ≠ 0 ↔
      (b = 0 ∨ u ≠ 0) ∧ ∀ z ∈ Q, u ≠ φ (w z) := by
    rw [hDEE, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    by_cases hb : b = 0 <;> simp [hb, sub_ne_zero]
  have hAEE (u : E) : AE.eval u = (φ (a z₀) * u + φ c') * DE.eval u +
      φ b * (P.map φ).eval u -
      ∑ z ∈ Q, φ (a z / (z₀ - z) ^ 2) * (J.map φ).eval u *
        (∏ v ∈ Q.erase z, (u - φ (w v))) := by
    simp [AE, hAform, DE, Polynomial.map_sum, Polynomial.map_mul, Polynomial.eval_finsetSum,
      hPE]
  have hPK (q : Finset K) (u : K) :
      (∏ z ∈ q, (X - C (w z))).eval u = ∏ z ∈ q, (u - w z) := by
    simp [Polynomial.eval_prod]
  have hPzero (z : K) (hz : z ∈ Q) : P.eval (w z) = 0 := by
    simp only [P, hPK]
    exact Finset.prod_eq_zero hz (sub_self _)
  have hDzero (z : K) (hz : z ∈ Q) : D.eval (w z) = 0 := by
    simp [hDP, hPzero z hz]
  have hAvalue (z : K) (hz : z ∈ Q) :
      A.eval (w z) = (-a z / (z₀ - z) ^ 2) * J.eval (w z) *
        (∏ v ∈ Q.erase z, (w z - w v)) := by
    rw [hAform, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, hDzero z hz,
      mul_zero, zero_add, Polynomial.eval_mul, hPzero z hz, mul_zero, zero_sub]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem z hz]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, hPK, neg_mul, neg_div]
    · intro y hy hyz
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hPK]
      have hz' : z ∈ Q.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyz, hz⟩
      have hp := Finset.prod_eq_zero (f := fun v => w z - w v) hz' (sub_self (w z))
      rw [hp, mul_zero]
  have hAvalue0 (z : K) (hz : z ∈ Q) :
      (-a z / (z₀ - z) ^ 2) * J.eval (w z) * (∏ v ∈ Q.erase z, (w z - w v)) ≠ 0 := by
    have hJz : J.eval (w z) ≠ 0 := by
      by_cases hb : b = 0 <;> simp [J, hb, hw0 z hz]
    have hpr : (∏ v ∈ Q.erase z, (w z - w v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
      intro v hv
      exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hv).1 (hw h.symm)))
    exact mul_ne_zero (mul_ne_zero (hres z hz) hJz) hpr
  have hpoles (z : K) (hz : z ∈ Q) :
      D.eval (w z) = 0 ∧
      A.eval (w z) = (-a z / (z₀ - z) ^ 2) * J.eval (w z) * (∏ v ∈ Q.erase z, (w z - w v)) ∧
      A.eval (w z) ≠ 0 ∧ DE.eval (φ (w z)) = 0 ∧
      AE.eval (φ (w z)) = φ ((-a z / (z₀ - z) ^ 2) * J.eval (w z) *
        ∏ v ∈ Q.erase z, (w z - w v)) ∧ AE.eval (φ (w z)) ≠ 0 := by
    have hzi := hAvalue z hz
    have hzi0 : A.eval (w z) ≠ 0 := hzi ▸ hAvalue0 z hz
    refine ⟨hDzero z hz, hzi, hzi0, ?_, ?_, ?_⟩
    · simp only [DE, Polynomial.eval_map_apply, hDzero z hz, map_zero]
    · simpa only [AE, Polynomial.eval_map_apply] using congrArg φ hzi
    · simpa only [AE, Polynomial.eval_map_apply] using (gap186MapNeZero φ).mpr hzi0
  have hP0 : P.eval 0 ≠ 0 := by
    simp only [P, hPK]
    exact Finset.prod_ne_zero_iff.mpr (by intro z hz; simpa using hw0 z hz)
  have hbvalue (hb : b ≠ 0) : A.eval 0 = b * P.eval 0 ∧ A.eval 0 ≠ 0 ∧
      AE.eval 0 = φ (b * P.eval 0) ∧ AE.eval 0 ≠ 0 := by
    have hj0 : J.eval 0 = 0 := by simp [J, hb]
    have hd0 : D.eval 0 = 0 := by simp [hDP, hj0]
    have ev : A.eval 0 = b * P.eval 0 := by
      rw [hAform]
      simp [hd0, hj0, Polynomial.eval_finsetSum]
    have ev0 : b * P.eval 0 ≠ 0 := mul_ne_zero hb hP0
    have hmap : AE.eval 0 = φ (b * P.eval 0) := by
      simpa only [← map_zero φ, AE, Polynomial.eval_map_apply] using congrArg φ ev
    exact ⟨ev, ev.trans_ne ev0, hmap, hmap.trans_ne ((gap186MapNeZero φ).mpr ev0)⟩
  have hwphi (z : K) : φ (w z) = (φ z - φ z₀)⁻¹ := by simp [w, map_inv₀, map_sub]
  have hxiff (u : E) (z : K) :
      (φ z₀ + u⁻¹ = φ z) ↔ u = φ (w z) := by
    rw [hwphi, ← inv_eq_iff_eq_inv, eq_sub_iff_add_eq']
  have hregS (u : E) (hu : u ≠ 0) :
      DE.eval u ≠ 0 ↔ ∀ z ∈ S, φ z₀ + u⁻¹ ≠ φ z := by
    rw [hDEreg u]
    constructor
    · rintro ⟨_, ht⟩ z hz
      by_cases he : z = z₀
      · subst z
        simpa using (inv_ne_zero hu)
      · exact (hxiff u z).not.mpr (ht z (Finset.mem_erase.mpr ⟨he, hz⟩))
    · intro ht
      exact ⟨Or.inr hu, fun z hz => (hxiff u z).not.mp (ht z (hQ z hz).2)⟩
  have heqx (x : E) : φ z₀ + ((x - φ z₀)⁻¹)⁻¹ = x := by simp
  have hequ (u : E) : ((φ z₀ + u⁻¹) - φ z₀)⁻¹ = u := by simp
  have hbij : Set.BijOn (fun x : E => (x - φ z₀)⁻¹)
      {x : E | ∀ z ∈ S, x ≠ φ z} {u : E | u ≠ 0 ∧ DE.eval u ≠ 0} := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hi : (x - φ z₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hx z₀ hz₀))
      refine ⟨hi, (hregS _ hi).mpr ?_⟩
      simpa [heqx] using hx
    · exact (inv_injective.comp sub_left_injective).injOn
    · rintro u ⟨hu, hd⟩
      refine ⟨φ z₀ + u⁻¹, (hregS u hu).mp hd, hequ u⟩
  have hquot (u : E) (hd : DE.eval u ≠ 0) :
      AE.eval u / DE.eval u = φ (a z₀) * u + φ c' +
        φ b * (P.map φ).eval u / DE.eval u -
          ∑ z ∈ Q, φ (a z / (z₀ - z) ^ 2) / (u - φ (w z)) := by
    have hf (z : K) (hz : z ∈ Q) : (u - φ (w z)) * ((J.map φ).eval u *
        (∏ v ∈ Q.erase z, (u - φ (w v)))) = DE.eval u := by
      rw [hDEE, ← Finset.mul_prod_erase Q (fun v => u - φ (w v)) hz, hJE]
      ring
    rw [hAEE, sub_div, add_div, mul_div_cancel_right₀ _ hd, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    have ht : u - φ (w z) ≠ 0 := sub_ne_zero.mpr (((hDEreg u).mp hd).2 z hz)
    field_simp [hd, ht]
    rw [← hf z hz]
    ring
  have hmid (u : E) (hu : u ≠ 0) (hd : DE.eval u ≠ 0) :
      φ b * (P.map φ).eval u / DE.eval u = φ b / u := by
    by_cases hb : b = 0
    · simp [hb]
    · have hpu : (P.map φ).eval u ≠ 0 := by
        rw [hDEE] at hd
        simpa [hb, P, hPE] using (mul_ne_zero_iff.mp hd).2
      have hev : DE.eval u = u * (P.map φ).eval u := by
        simpa [P, hPE, hb] using hDEE u
      rw [hev]
      field_simp [hu, hpu]
  have hfrac (r δ u : E) (hd : δ ≠ 0) (hu : u ≠ 0) (hh : u + δ⁻¹ ≠ 0) :
      r / (δ + u⁻¹) = r / δ - (r / δ ^ 2) / (u + δ⁻¹) := by
    have hδu : δ * u + 1 ≠ 0 := by
      simpa [mul_add, hd] using mul_ne_zero hd hh
    field_simp [hd, hu, hδu]
    ring
  have hwsub (u : E) (z : K) : u - φ (w z) = u + (φ z₀ - φ z)⁻¹ := by
    rw [hwphi, sub_eq_add_neg, ← inv_neg, neg_sub]
  have hcmap : φ c' = φ c + φ b * φ z₀ + ∑ z ∈ Q, φ (a z) / (φ z₀ - φ z) := by
    simp [c', map_sum, map_div₀]
  have hregular (u : E) (hu : u ≠ 0) (hd : DE.eval u ≠ 0) :
      AE.eval u / DE.eval u = φ b * (φ z₀ + u⁻¹) + φ c +
          ∑ z ∈ S, φ (a z) / (φ z₀ + u⁻¹ - φ z) := by
    rw [hquot u hd, hmid u hu hd, hcmap,
      ← Finset.add_sum_erase S (fun z => φ (a z) / (φ z₀ + u⁻¹ - φ z)) hz₀]
    have hterm (z : K) (hz : z ∈ Q) : φ (a z) / (φ z₀ + u⁻¹ - φ z) =
        φ (a z) / (φ z₀ - φ z) - φ (a z / (z₀ - z) ^ 2) / (u - φ (w z)) := by
      have hdeltE : φ z₀ - φ z ≠ 0 := by
        simpa only [← map_sub φ, ne_eq, map_eq_zero φ] using hdelt z hz
      simpa only [hwsub, map_div₀, map_pow, map_sub, show φ z₀ + u⁻¹ - φ z =
        (φ z₀ - φ z) + u⁻¹ by ring] using
        hfrac (φ (a z)) (φ z₀ - φ z) u hdeltE hu
          (by rw [← hwsub]; exact sub_ne_zero.mpr (((hDEreg u).mp hd).2 z hz))
    have hsumeq : (∑ z ∈ S.erase z₀, φ (a z) / (φ z₀ + u⁻¹ - φ z)) =
        (∑ z ∈ Q, φ (a z) / (φ z₀ - φ z)) - ∑ z ∈ Q, φ (a z / (z₀ - z) ^ 2) / (u - φ (w z)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z hz => hterm z hz)
    rw [hsumeq]
    have hsel : φ (a z₀) / (φ z₀ + u⁻¹ - φ z₀) = φ (a z₀) * u := by simp
    rw [hsel, div_eq_mul_inv]
    ring
  have hbzero (hb : b = 0) : DE.eval 0 ≠ 0 ∧ AE.eval 0 = φ c * DE.eval 0 := by
    have hd : DE.eval 0 ≠ 0 := by
      apply (hDEreg 0).mpr
      refine ⟨Or.inl hb, fun z hz hh => ?_⟩
      exact hw0 z hz (φ.injective (by simpa using hh.symm))
    have hs0 (z : K) (hz : z ∈ Q) :
        φ (a z / (z₀ - z) ^ 2) / ((0 : E) - φ (w z)) = φ (a z) / (φ z₀ - φ z) := by
      rw [hwsub 0, zero_add]
      have hh := (gap186MapNeZero φ).mpr (hdelt z hz)
      simp only [map_sub] at hh
      rw [map_div₀, map_pow, map_sub]
      field_simp
    have hv : AE.eval 0 / DE.eval 0 = φ c := by
      rw [hquot 0 hd, hb]
      simp only [map_zero, mul_zero, zero_add, zero_mul, zero_div, add_zero, hcmap]
      simp only [hb, map_zero, zero_mul, add_zero]
      rw [Finset.sum_congr rfl hs0]
      ring
    exact ⟨hd, (div_eq_iff hd).mp hv⟩
  have hbNonzero (hb : b ≠ 0) : DE.eval 0 = 0 := by simp [hDEE, hb]
  refine ⟨hDmono, hDmono.ne_zero, hAne, hDdeg, hAdeg, hAlc, hwi,
    ?_, hwEi, ?_, hFcard, hFzero, hDEreg, hpoles, hbvalue, hregS, hregular, hbij,
    ?_, ?_, hbzero, hbNonzero⟩
  · intro z hz
    exact ⟨hw0 z hz, hres z hz⟩
  · intro z hz
    exact ⟨(gap186MapNeZero φ).mpr (hw0 z hz), (gap186MapNeZero φ).mpr (hres z hz)⟩
  · intro x hx
    exact heqx x
  · intro u hu
    exact hequ u

open Classical in
theorem mobius_masked_sum
    {K : Type u} {E : Type v} {V : Type w}
    [Field K] [Field E] [Fintype E] [AddCommGroup V]
    (φ : K →+* E) (S M : Finset K) (a : K → K) (z₀ b c : K)
    (hz₀ : z₀ ∈ S) (ha : ∀ z ∈ S, a z ≠ 0) (hSM : S ⊆ M)
    (H : E → V) :
    let DE := (mobiusDenominator S z₀ b).map φ
    let AE := (mobiusNumerator S a z₀ b c).map φ
    let f : E → E := fun x =>
      φ b * x + φ c + ∑ z ∈ S, φ (a z) / (x - φ z)
    (∀ z ∈ M \ S, ∀ v ∈ S, φ z - φ v ≠ 0) ∧
    (∑ x ∈ (Finset.univ : Finset E).filter (fun x => ∀ z ∈ M, x ≠ φ z),
      H (f x)) =
      (∑ u ∈ (Finset.univ : Finset E).filter (fun u => DE.eval u ≠ 0),
        H (AE.eval u / DE.eval u)) -
      (if b = 0 then H (φ c) else 0) -
      ∑ z ∈ M \ S, H (f (φ z)) := by
  intro DE AE f
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heval,
    hbij, heqx, _, hbzero, hbNonzero⟩ := mobius_normalization φ S a z₀ b c hz₀ ha
  have hextra (z : K) (hz : z ∈ M \ S) (v : K) (hv : v ∈ S) : φ z - φ v ≠ 0 :=
    sub_ne_zero.mpr (fun he => (Finset.mem_sdiff.mp hz).2 (φ.injective he ▸ hv))
  refine ⟨hextra, ?_⟩
  let old := (Finset.univ : Finset E).filter (fun x => ∀ z ∈ S, x ≠ φ z)
  let nzreg := (Finset.univ : Finset E).filter (fun u => u ≠ 0 ∧ DE.eval u ≠ 0)
  let newreg := (Finset.univ : Finset E).filter (fun u => DE.eval u ≠ 0)
  let extra := (M \ S).image φ
  have hmasked : old \ extra =
      (Finset.univ : Finset E).filter (fun x => ∀ z ∈ M, x ≠ φ z) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_exists, not_and, old, extra]
    constructor
    · rintro ⟨hS, hn⟩ z hz eq
      by_cases hh : z ∈ S
      · exact hS z hh eq
      · exact hn z ⟨hz, hh⟩ eq.symm
    · intro hM
      refine ⟨fun z hz eq => hM z (hSM hz) eq, ?_⟩
      intro z hz he
      exact hM z hz.1 he.symm
  have hsub : extra ⊆ old := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have ht := hextra z hz
    simp only [old, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv he
    exact ht v hv (sub_eq_zero.mpr he)
  have himage : (∑ x ∈ extra, H (f x)) = ∑ z ∈ M \ S, H (f (φ z)) :=
    Finset.sum_image φ.injective.injOn
  have hmask : (∑ x ∈ (Finset.univ : Finset E).filter (fun x => ∀ z ∈ M, x ≠ φ z), H (f x)) =
      (∑ x ∈ old, H (f x)) - ∑ z ∈ M \ S, H (f (φ z)) := by
    rw [← hmasked, Finset.sum_sdiff_eq_sub hsub, himage]
  have hreindex : (∑ x ∈ old, H (f x)) = ∑ u ∈ nzreg, H (AE.eval u / DE.eval u) := by
    apply Finset.sum_nbij (fun x : E => (x - φ z₀)⁻¹)
    · intro x hx
      simpa [nzreg] using hbij.1 (Finset.mem_filter.mp hx).2
    · exact (inv_injective.comp sub_left_injective).injOn
    · simpa [old, nzreg] using hbij.2.2
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      obtain ⟨hu, hd⟩ := hbij.1 hx'
      apply congrArg H
      rw [heval _ hu hd, heqx x hx']
  have hfill : (∑ u ∈ nzreg, H (AE.eval u / DE.eval u)) =
      (∑ u ∈ newreg, H (AE.eval u / DE.eval u)) - (if b = 0 then H (φ c) else 0) := by
    by_cases hb : b = 0
    · have hd : DE.eval 0 ≠ 0 := (hbzero hb).1
      have h0 : 0 ∈ newreg := by simp [newreg, hd]
      have hnzeq : nzreg = newreg.erase 0 := by
        ext u
        simp [nzreg, newreg]
      rw [hnzeq, Finset.sum_erase_eq_sub h0, ite_eq_left hb, (hbzero hb).2,
        mul_div_cancel_right₀ _ hd]
    · have hno : DE.eval 0 = 0 := hbNonzero hb
      have heq : nzreg = newreg := by
        ext u
        simp only [nzreg, newreg, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_iff_right_iff_imp.mpr (fun hu he => hu (he ▸ hno))
      rw [heq, ite_eq_right hb, sub_zero]
  simpa only [DE, AE, f, newreg] using hmask.trans (by rw [hreindex, hfill])

noncomputable def clearedAuxiliaryPolynomial {K : Type u} [CommSemiring K]
    (p h : ℕ) (A D : K[X])
    (e : Fin p → Fin (p ^ h + 1) → K[X]) : K[X] :=
  let B := D ^ (p ^ (h + 2))
  let N := clearedTraceNumerator p (h + 3) A D
  ∑ i : Fin p, ∑ l : Fin (p ^ h + 1),
    e i l * (expand K (p ^ (h + 3)) N) ^ i.val *
      (expand K (p ^ (h + 3)) B) ^ (p - 1 - i.val) *
      X ^ (p ^ (2 * (h + 3)) * l.val)

noncomputable def clearedReducedPolynomial {K : Type u} [CommRing K]
    (p h : ℕ) (A D : K[X]) (t : K) (v : ℕ)
    (e : Fin p → Fin (p ^ h + 1) → K[X]) : K[X] :=
  let B := D ^ (p ^ (h + 2))
  let N := clearedTraceNumerator p (h + 3) A D
  ∑ i : Fin p, ∑ l : Fin (p ^ h + 1),
    hasseDeriv v (e i l) * (C t * B - N) ^ i.val *
      B ^ (p - 1 - i.val) * X ^ l.val

theorem constraints_lt_coefficients {p h s : ℕ} (hp : 1 < p) (hs : s < p) :
    p ^ (h + 1) * (p ^ (2 * h + 4) + s * (p - 1) * p ^ (h + 2) + p ^ h) <
      p * p ^ (2 * h + 4) * (p ^ h + 1) := by
  have hp0 : 0 < p := by omega
  have hpm : p - 1 < p := by omega
  have hsle : s ≤ p - 1 := by omega
  have hterm : s * (p - 1) * p ^ 2 ≤ (p - 1) * (p - 1) * p ^ 2 := by gcongr
  have hsquare : (p - 1) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hpm (by norm_num)
  have hfactor : (p - 1) * (p - 1) * p ^ 2 < p ^ 2 * p ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by simpa [pow_two] using hsquare) (Nat.pow_pos hp0)
  have hcore : s * (p - 1) * p ^ 2 + 1 < p ^ 4 := calc
    _ ≤ (p - 1) * (p - 1) * p ^ 2 + 1 := Nat.add_le_add_right hterm 1
    _ < p ^ 2 * p ^ 2 := by nlinarith [show 2 ≤ p by omega]
    _ = p ^ 4 := by ring
  have hinside : s * (p - 1) * p ^ (h + 2) + p ^ h < p ^ (h + 4) := by
    rw [show s * (p - 1) * p ^ (h + 2) + p ^ h =
      p ^ h * (s * (p - 1) * p ^ 2 + 1) by rw [pow_add]; ring,
      pow_add]
    exact Nat.mul_lt_mul_of_pos_left hcore (Nat.pow_pos hp0)
  have hSP : p ^ (2 * h + 4) = p ^ (h + 4) * p ^ h := by
    rw [← pow_add]; congr 1; omega
  have hRS : p ^ (h + 1) * p ^ (h + 4) = p * p ^ (2 * h + 4) := by
    rw [← pow_add, show h + 1 + (h + 4) = 1 + (2 * h + 4) by omega, pow_add, pow_one]
  calc
    _ < p ^ (h + 1) * (p ^ (2 * h + 4) + p ^ (h + 4)) := by
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos hp0)
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left hinside _
    _ = p * p ^ (2 * h + 4) * (p ^ h + 1) := by
      rw [← hRS, hSP]
      ring

theorem exists_nonzero_clearedAuxiliaryCoefficients
    {K : Type u} [Field K] (p h : ℕ) (hp : 1 < p)
    (A D : K[X]) (hD : D ≠ 0)
    (hAD : A.natDegree = D.natDegree + 1)
    (hs : D.natDegree + 1 < p) :
    ∀ t : K, ∃ e : Fin p → Fin (p ^ h + 1) → K[X],
      (∀ i l, (e i l).natDegree < p ^ (2 * h + 4)) ∧
      (∃ i l, e i l ≠ 0) ∧
      ∀ v : ℕ, v < p ^ (h + 1) →
        clearedReducedPolynomial p h A D t v e = 0 := by
  let S₀ := p ^ (2 * h + 4)
  let K₀ := p ^ h
  let R₀ := p ^ (h + 1)
  let T := p ^ (h + 2)
  let s := D.natDegree + 1
  let D₀ := S₀ + s * (p - 1) * T + K₀
  let B := D ^ T
  let N := clearedTraceNumerator p (h + 3) A D
  have hp0 : 0 < p := by omega
  have hS : 0 < S₀ := Nat.pow_pos hp0
  obtain ⟨_, _, _, _, _, _, _, _, _, hBdeg, _, _, _, _, _, hsub, _⟩ :=
    clearedTraceNumerator_degrees.{u, u} p (h + 3) hp (by omega) A D hD hAD
  have hBd : B.natDegree = D.natDegree * T := by simpa [B, T] using hBdeg
  intro t
  have htdeg : (C t * B - N).natDegree = s * T := by simpa [s, B, N, T] using (hsub t).2.1
  let dec := (Polynomial.degreeLTEquiv K S₀).symm
  let fam (u : Fin p → Fin (K₀ + 1) → Fin S₀ → K) (i : Fin p) (l : Fin (K₀ + 1)) :=
    (dec (u i l)).val
  have hbound (u) (i) (l) : (fam u i l).natDegree < S₀ := by
    have hm := Polynomial.mem_degreeLT.mp (dec (u i l)).property
    by_cases hh : fam u i l = 0
    · simpa [hh] using hS
    · exact (Polynomial.natDegree_lt_iff_degree_lt hh).mpr hm
  let F : (Fin p → Fin (K₀ + 1) → Fin S₀ → K) →ₗ[K] Fin R₀ → Fin D₀ → K :=
    { toFun := fun u v j => (clearedReducedPolynomial p h A D t v (fam u)).coeff j
      map_add' := by
        intro u u'
        funext v j
        simp [clearedReducedPolynomial, fam, dec, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a u
        funext v j
        simp [clearedReducedPolynomial, fam, dec, ← Finset.mul_sum] }
  have hdim : Module.finrank K (Fin R₀ → Fin D₀ → K) <
      Module.finrank K (Fin p → Fin (K₀ + 1) → Fin S₀ → K) := by
    simpa [Module.finrank_pi_fintype, Module.finrank_self, R₀, S₀, D₀, s, T, K₀,
      mul_assoc, mul_left_comm, mul_comm] using constraints_lt_coefficients (h := h) hp hs
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff (LinearMap.ker F)).mp
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨fam u, fun i l => hbound u i l, ?_, ?_⟩
  · by_contra hc
    simp only [not_exists, not_not] at hc
    apply hu0
    funext i l
    apply dec.injective
    exact Subtype.ext (by simpa [fam, dec] using hc i l)
  have hred (v : ℕ) : (clearedReducedPolynomial p h A D t v (fam u)).natDegree < D₀ := by
    have hterm (i : Fin p) (l : Fin (K₀ + 1)) :
        (hasseDeriv v (fam u i l) * (C t * B - N) ^ i.val *
          B ^ (p - 1 - i.val) * X ^ l.val).natDegree < D₀ := by
      have hi : i.val ≤ p - 1 := by have := i.isLt; omega
      have hnl : l.val ≤ K₀ := by have := l.isLt; omega
      have hlow : i.val * s * T + (p - 1 - i.val) * D.natDegree * T ≤ s * (p - 1) * T := by
        calc
          _ ≤ i.val * s * T + (p - 1 - i.val) * s * T := by
            gcongr; simp [s]
          _ = s * (p - 1) * T := by
            rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hi]
            ring
      calc
        _ ≤ (hasseDeriv v (fam u i l) * (C t * B - N) ^ i.val *
          B ^ (p - 1 - i.val)).natDegree + (X ^ l.val : K[X]).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (hasseDeriv v (fam u i l)).natDegree +
          ((C t * B - N) ^ i.val).natDegree + (B ^ (p - 1 - i.val)).natDegree + l.val := by
            grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_mul_le,
              Polynomial.natDegree_X_pow]
        _ < D₀ := by
          simp only [Polynomial.natDegree_pow, htdeg, hBd]
          rw [show i.val * (s * T) = i.val * s * T by ring,
            show (p - 1 - i.val) * (D.natDegree * T) = (p - 1 - i.val) * D.natDegree * T by ring]
          have hh : (hasseDeriv v (fam u i l)).natDegree < S₀ :=
            (Polynomial.natDegree_hasseDeriv_le _ _).trans_lt (by
              exact (Nat.sub_le _ _).trans_lt (hbound u i l))
          dsimp [D₀]
          omega
    have hdpos : 0 < D₀ := by dsimp [D₀]; omega
    change (∑ i : Fin p, ∑ l : Fin (K₀ + 1), (_ : K[X])).natDegree < D₀
    refine (natDegree_sum_le_of_forall_le _ _ (n := D₀ - 1) fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun l _ => Nat.le_pred_of_lt (hterm i l)).trans_lt ?_
    omega
  intro v hv
  apply AddMonoidAlgebra.ext
  ext j
  simp only [Polynomial.coeff_zero]
  by_cases hj : j < D₀
  · have hu' : F u = 0 := LinearMap.mem_ker.mp hu
    have hh := congrFun (congrFun hu' (⟨v, hv⟩ : Fin R₀)) (⟨j, hj⟩ : Fin D₀)
    simpa [F, R₀, D₀] using hh
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hred v).trans_le (Nat.le_of_not_gt hj))

theorem clearedAuxiliaryPolynomial_ne_zero_and_degree
    {K : Type u} [Field K] (p h : ℕ) (hp : 1 < p)
    (A D : K[X]) (hD : D ≠ 0)
    (hAD : A.natDegree = D.natDegree + 1)
    (e : Fin p → Fin (p ^ h + 1) → K[X])
    (he : ∀ i l, (e i l).natDegree < p ^ (2 * h + 4))
    (hne : ∃ i l, e i l ≠ 0) :
    let d := D.natDegree
    let L := p ^ (2 * h + 5)
    let B := D ^ (p ^ (h + 2))
    let N := clearedTraceNumerator p (h + 3) A D
    let BH := expand K (p ^ (h + 3)) B
    let NH := expand K (p ^ (h + 3)) N
    (∀ (i : Fin p) (l : Fin (p ^ h + 1)), e i l ≠ 0 →
      (e i l * NH ^ i.val * BH ^ (p - 1 - i.val) *
        X ^ (p ^ (2 * (h + 3)) * l.val)).natDegree =
        d * (p - 1) * L + (e i l).natDegree + L * (i.val + p * l.val)) ∧
    clearedAuxiliaryPolynomial p h A D e ≠ 0 ∧
    (clearedAuxiliaryPolynomial p h A D e).natDegree <
      p ^ (2 * h + 4) + (d + 1) * (p - 1) * L +
        p ^ (2 * (h + 3)) * p ^ h := by
  intro d L B N BH NH
  let S₀ := p ^ (2 * h + 4)
  have hp0 : 0 < p := by omega
  have hLP : 0 < L := Nat.pow_pos hp0
  have hSL : S₀ < L := Nat.pow_lt_pow_right hp (by omega)
  have hexp : p ^ (2 * (h + 3)) = p * L := by
    dsimp [L]; rw [← pow_succ']; congr 1
  obtain ⟨_, _, _, _, _, _, _, hBH0, hNH0, _, _, hBHd, hNHd, _, _, _, _⟩ :=
    clearedTraceNumerator_degrees.{u, u} p (h + 3) hp (by omega) A D hD hAD
  have hBH : BH ≠ 0 := by simpa [BH, B] using hBH0
  have hNH : NH ≠ 0 := by simpa [NH, N] using hNH0
  have hpowL : 2 * (h + 3) - 1 = 2 * h + 5 := by omega
  have hBHdeg : BH.natDegree = d * L := by simpa [BH, B, d, L, hpowL] using hBHd
  have hNHdeg : NH.natDegree = (d + 1) * L := by simpa [NH, N, d, L, hpowL] using hNHd
  let F (a : Fin p × Fin (p ^ h + 1)) :=
    e a.1 a.2 * NH ^ a.1.val * BH ^ (p - 1 - a.1.val) * X ^ (p ^ (2 * (h + 3)) * a.2.val)
  have hnonzero (i : Fin p) (l : Fin (p ^ h + 1)) (hil : e i l ≠ 0) : F (i, l) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hil (pow_ne_zero _ hNH))
      (pow_ne_zero _ hBH)) (pow_ne_zero _ Polynomial.X_ne_zero)
  have hterm (i : Fin p) (l : Fin (p ^ h + 1)) (hil : e i l ≠ 0) :
      (F (i, l)).natDegree = d * (p - 1) * L + (e i l).natDegree + L * (i.val + p * l.val) := by
    have hi : i.val ≤ p - 1 := by have := i.isLt; omega
    have hx : e i l * NH ^ i.val ≠ 0 := mul_ne_zero hil (pow_ne_zero _ hNH)
    have hy : e i l * NH ^ i.val * BH ^ (p - 1 - i.val) ≠ 0 :=
      mul_ne_zero hx (pow_ne_zero _ hBH)
    dsimp [F]
    rw [Polynomial.natDegree_mul hy (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_mul hx (pow_ne_zero _ hBH),
      Polynomial.natDegree_mul hil (pow_ne_zero _ hNH),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X_pow,
      hNHdeg, hBHdeg, hexp]
    have heq : i.val + (p - 1 - i.val) = p - 1 := Nat.add_sub_of_le hi
    linear_combination (d * L) * heq
  have heval : clearedAuxiliaryPolynomial p h A D e = ∑ a, F a := by
    simp only [clearedAuxiliaryPolynomial, F, NH, BH, N, B, ← Finset.univ_product_univ,
      Finset.sum_product]
  refine ⟨hterm, ?_, ?_⟩
  · rw [heval]
    have hpair : Set.Pairwise {a | a ∈ (Finset.univ : Finset (Fin p × Fin (p ^ h + 1))) ∧ F a ≠ 0}
        (Function.onFun Ne (Polynomial.degree ∘ F)) := by
      intro a ha b hb hab eq
      obtain ⟨i, l⟩ := a
      obtain ⟨j, k⟩ := b
      have hi0 : e i l ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha.2))
      have hj0 : e j k ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb.2))
      simp only [Function.comp_apply] at eq
      rw [Polynomial.degree_eq_natDegree ha.2, Polynomial.degree_eq_natDegree hb.2] at eq
      have hlabel := WithBot.coe_eq_coe.mp eq
      rw [hterm i l hi0, hterm j k hj0, Nat.add_assoc, Nat.add_assoc] at hlabel
      have hlabel' := Nat.add_left_cancel hlabel
      have hmod : (e i l).natDegree ≡ (e j k).natDegree [MOD L] := by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod] using congrArg (· % L) hlabel'
      have hcoeff : (e i l).natDegree = (e j k).natDegree :=
        hmod.eq_of_lt_of_lt ((he i l).trans hSL) ((he j k).trans hSL)
      rw [hcoeff] at hlabel'
      have hmix := Nat.mul_left_cancel hLP (Nat.add_left_cancel hlabel')
      have hijM : i.val ≡ j.val [MOD p] := by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod] using congrArg (· % p) hmix
      have hij : i = j := Fin.ext (hijM.eq_of_lt_of_lt i.isLt j.isLt)
      subst j
      have hlk := Nat.mul_left_cancel hp0 (Nat.add_left_cancel hmix)
      exact hab (by simp [Fin.ext hlk])
    have hsum := Polynomial.degree_sum_eq_of_disjoint F Finset.univ hpair
    intro hh
    rw [hh, Polynomial.degree_zero, eq_comm, Finset.sup_eq_bot_iff] at hsum
    obtain ⟨i, l, hil⟩ := hne
    exact hnonzero i l hil (Polynomial.degree_eq_bot.mp (hsum (i, l) (Finset.mem_univ _)))
  · rw [heval]
    let U := S₀ + (d + 1) * (p - 1) * L + p ^ (2 * (h + 3)) * p ^ h
    have hU : 0 < U := by dsimp [U]; have : 0 < S₀ := Nat.pow_pos hp0; omega
    change (∑ a, F a).natDegree < U
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hU).2 ?_)
    intro a ha
    obtain ⟨i, l⟩ := a
    simp only [Function.comp_apply]
    by_cases hc : e i l = 0
    · simpa [F, hc] using hU
    rw [hterm i l hc]
    have hi : i.val ≤ p - 1 := by have := i.isLt; omega
    have hl : l.val ≤ p ^ h := by have := l.isLt; omega
    have hh : L * (i.val + p * l.val) ≤ L * ((p - 1) + p * p ^ h) := by gcongr
    dsimp only [U, S₀]
    rw [hexp]
    nlinarith only [he i l, hh]

theorem coeff_mul_eq_mul_coeff_zero_of_right_low_coeff_eq_zero
    {R : Type*} [CommSemiring R] {F G : R[X]} {r : ℕ}
    (hG : ∀ j, 0 < j → j ≤ r → G.coeff j = 0) :
    (F * G).coeff r = F.coeff r * G.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (r, 0)]
  · rintro ⟨i, j⟩ hij hne
    have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simp_all)
    rw [hG j (Nat.pos_of_ne_zero hj) (by omega), mul_zero]
  · simp

theorem taylor_expand_pow {E : Type*} [CommRing E] {p n : ℕ} [Fact p.Prime]
    [CharP E p] (x : E) (g : E[X]) :
    taylor x (expand E (p ^ n) g) = expand E (p ^ n) (taylor (x ^ (p ^ n)) g) := by
  simp only [taylor_apply, expand_eq_comp_X_pow, comp_assoc, X_pow_comp,
    (add_comp), X_comp, C_comp]
  rw [add_pow_char_pow]
  rw [← map_pow]

theorem coeff_taylor_expand_pow_eq_zero
    {E : Type*} [CommRing E] {p n r : ℕ} [Fact p.Prime] [CharP E p]
    (hp : 0 < p) (x : E) (g : E[X]) (hrpos : 0 < r) (hr : r < p ^ n) :
    (taylor x (expand E (p ^ n) g)).coeff r = 0 := by
  rw [taylor_expand_pow x g, coeff_expand (Nat.pow_pos hp),
    ite_eq_right (Nat.not_dvd_of_pos_of_lt hrpos hr)]

theorem coeff_zero_taylor_expand_pow
    {E : Type*} [CommRing E] {p n : ℕ} [Fact p.Prime] [CharP E p]
    (hp : 0 < p) (x : E) (g : E[X]) :
    (taylor x (expand E (p ^ n) g)).coeff 0 = g.eval (x ^ (p ^ n)) := by
  rw [taylor_expand_pow, coeff_expand (Nat.pow_pos hp)]
  simp

theorem eval_hasseDeriv_mul_expand_pow
    {E : Type*} [CommRing E] {p n r : ℕ} [Fact p.Prime] [CharP E p]
    (hp : 0 < p) (x : E) (e g : E[X]) (hr : r < p ^ n) :
    (hasseDeriv r (e * expand E (p ^ n) g)).eval x =
      (hasseDeriv r e).eval x * g.eval (x ^ (p ^ n)) := by
  rw [← taylor_coeff, taylor_mul,
    coeff_mul_eq_mul_coeff_zero_of_right_low_coeff_eq_zero,
    coeff_zero_taylor_expand_pow hp, taylor_coeff]
  intro j hj hjr
  exact coeff_taylor_expand_pow_eq_zero hp x g hj (hjr.trans_lt hr)

theorem clearedAuxiliary_hasse_trace_and_multiplicity
    (p h : ℕ) [Fact p.Prime]
    {E : Type u} [Field E] [Finite E] [Algebra (ZMod p) E]
    (hfinrank : Module.finrank (ZMod p) E = 2 * (h + 3))
    (A D : (ZMod p)[X])
    (e : Fin p → Fin (p ^ h + 1) → E[X]) :
    let φ : ZMod p →+* E := algebraMap (ZMod p) E
    let AE := A.map φ
    let DE := D.map φ
    let B := DE ^ (p ^ (h + 2))
    let BH := expand E (p ^ (h + 3)) B
    let Ψ := clearedAuxiliaryPolynomial p h AE DE e
    ∀ t : ZMod p,
      (∀ x : E, DE.eval x ≠ 0 →
        Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t →
        ∀ v : ℕ, v < p ^ (h + 1) →
          B.eval x ^ (p - 1) * (hasseDeriv v Ψ).eval x =
            BH.eval x ^ (p - 1) *
              (clearedReducedPolynomial p h AE DE (φ t) v e).eval x) ∧
      (Ψ ≠ 0 →
        (∀ v : ℕ, v < p ^ (h + 1) →
          clearedReducedPolynomial p h AE DE (φ t) v e = 0) →
        ∀ x : E, DE.eval x ≠ 0 →
          Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t →
          p ^ (h + 1) ≤ Ψ.rootMultiplicity x) := by
  let _ := Fintype.ofFinite E
  let _ : CharP E p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (ZMod p) E) p
  intro φ AE DE B BH Ψ
  let N := clearedTraceNumerator p (h + 3) AE DE
  let NH := expand E (p ^ (h + 3)) N
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have hlow : p ^ (h + 1) < p ^ (h + 3) := Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt
    (by omega)
  have hcard : p ^ (2 * (h + 3)) = Fintype.card E := by
    rw [← hfinrank]
    exact FiniteField.pow_finrank_eq_card p E
  have hBM : ((D ^ (p ^ (h + 2))).map φ) = B := by simp [B, DE]
  have hNM : (clearedTraceNumerator p (h + 3) A D).map φ = N := by
    simp [N, clearedTraceNumerator, AE, DE, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_expand, Polynomial.map_pow]
  have hBgood (x : E) (hx : DE.eval x ≠ 0) : B.eval x ≠ 0 := by
    simpa [B, Polynomial.eval_pow] using (pow_ne_zero (p ^ (h + 2)) hx)
  intro t
  have hident : ∀ x : E, DE.eval x ≠ 0 → Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t →
      ∀ v : ℕ, v < p ^ (h + 1) → B.eval x ^ (p - 1) * (hasseDeriv v Ψ).eval x =
        BH.eval x ^ (p - 1) * (clearedReducedPolynomial p h AE DE (φ t) v e).eval x := by
    intro x hx ht v hv
    have htr := clearedTraceNumerator_trace p (h + 3) (by omega) hfinrank A D x hx
    have hdiff : NH.eval x * B.eval x = BH.eval x * (φ t * B.eval x - N.eval x) := by
      simpa only [φ, Polynomial.map_expand,
        show h + 3 - 1 = h + 2 by omega, hBM, hNM, NH, BH] using (htr.2.2.2.2.2.2.2.2 t).mp ht
    have hxcard : x ^ (p ^ (2 * (h + 3))) = x := by rw [hcard]; exact FiniteField.pow_card x
    have hfrozen (i : Fin p) (l : Fin (p ^ h + 1)) :
        (hasseDeriv v (e i l * NH ^ i.val * BH ^ (p - 1 - i.val) *
          X ^ (p ^ (2 * (h + 3)) * l.val))).eval x =
        (hasseDeriv v (e i l)).eval x * NH.eval x ^ i.val *
          BH.eval x ^ (p - 1 - i.val) * x ^ l.val := by
      have heq : NH ^ i.val * BH ^ (p - 1 - i.val) * X ^ (p ^ (2 * (h + 3)) * l.val) =
          expand E (p ^ (h + 3)) (N ^ i.val * B ^ (p - 1 - i.val) * X ^ (p ^ (h + 3) * l.val)) := by
        have hpow : p ^ (2 * (h + 3)) = p ^ (h + 3) * p ^ (h + 3) := by
          rw [← pow_add]; congr 1; omega
        simp only [map_pow, map_mul, expand_X, NH, BH]
        rw [hpow, mul_assoc, pow_mul, pow_mul, pow_mul]
        ring
      have hv' : v < p ^ (h + 3) := hv.trans hlow
      simp only [mul_assoc] at heq ⊢
      rw [heq, eval_hasseDeriv_mul_expand_pow hp0 x _ _ hv']
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hXpow : (x ^ (p ^ (h + 3))) ^ (p ^ (h + 3) * l.val) = x ^ l.val := by
        have hx2 : (x ^ (p ^ (h + 3))) ^ (p ^ (h + 3)) = x := by
          rw [← pow_mul, ← pow_add, show h + 3 + (h + 3) = 2 * (h + 3) by omega, hxcard]
        rw [pow_mul, hx2]
      simp only [NH, BH, expand_eval, hXpow]
    have hpoint (i : Fin p) (l : Fin (p ^ h + 1)) :
        B.eval x ^ (p - 1) * (hasseDeriv v (e i l * NH ^ i.val * BH ^ (p - 1 - i.val) *
          X ^ (p ^ (2 * (h + 3)) * l.val))).eval x = BH.eval x ^ (p - 1) *
          (hasseDeriv v (e i l) * (C (φ t) * B - N) ^ i.val *
            B ^ (p - 1 - i.val) * X ^ l.val).eval x := by
      have hi : i.val ≤ p - 1 := by have := i.isLt; omega
      have hdifpow : NH.eval x ^ i.val * B.eval x ^ i.val =
          BH.eval x ^ i.val * (φ t * B.eval x - N.eval x) ^ i.val := by
        rw [← mul_pow, hdiff, mul_pow]
      rw [hfrozen]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [← pow_mul_pow_sub (B.eval x) hi, ← pow_mul_pow_sub (BH.eval x) hi]
      linear_combination (BH.eval x ^ (p - 1 - i.val) * B.eval x ^ (p - 1 - i.val) *
        (hasseDeriv v (e i l)).eval x * x ^ l.val) * hdifpow
    dsimp only [Ψ, clearedAuxiliaryPolynomial, clearedReducedPolynomial]
    simp only [map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    exact hpoint i l
  refine ⟨hident, ?_⟩
  intro hΨ hred x hx ht
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  apply Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero x Ψ).not.mpr hΨ)
  intro v hv
  rw [Polynomial.taylor_coeff]
  have hid := hident x hx ht v hv
  rw [hred v hv, Polynomial.eval_zero, mul_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero _ (hBgood x hx))

theorem norm_fintype_sum_comp_le_of_card_fiber_le
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (g : X → Y) (weight : Y → ℂ) (A E : ℕ)
    (hfiber : ∀ y : Y,
      (Finset.univ.filter fun x : X => g x = y).card ≤ A + E)
    (hcard : Fintype.card X = Fintype.card Y * A)
    (hmean : ∑ y : Y, weight y = 0)
    (hweight : ∀ y : Y, ‖weight y‖ ≤ 1) :
    ‖∑ x : X, weight (g x)‖ ≤ (Fintype.card Y * E : ℕ) := by
  let N : Y → ℕ := fun y => (Finset.univ.filter fun x : X => g x = y).card
  have hN (y : Y) : N y ≤ A + E := hfiber y
  have hNsum : ∑ y : Y, N y = Fintype.card X := by
    simpa [N] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset X) (Finset.univ : Finset Y) g
  have hdefsum : ∑ y : Y, (A + E - N y) = Fintype.card Y * E := by
    rw [Finset.sum_tsub_distrib _ (fun y _ => hN y), hNsum, hcard]
    simp [mul_add]
  have hgroup : (∑ x : X, weight (g x)) = ∑ y : Y, (N y : ℂ) * weight y := by
    simpa [N, nsmul_eq_mul] using
      (Finset.sum_fiberwise' (Finset.univ : Finset X) g weight).symm
  have hrecenter : (∑ y : Y, (N y : ℂ) * weight y) =
      -∑ y : Y, ((A + E - N y : ℕ) : ℂ) * weight y := by
    simp_rw [Nat.cast_sub (hN _), sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmean]
    simp
  rw [hgroup, hrecenter, norm_neg]
  calc
    ‖∑ y : Y, ((A + E - N y : ℕ) : ℂ) * weight y‖ ≤
        ∑ y : Y, ((A + E - N y : ℕ) : ℝ) := by
      refine norm_sum_le_of_le _ fun y _ => ?_
      rw [norm_mul, Complex.norm_natCast]
      simpa using mul_le_mul_of_nonneg_left (hweight y) (Nat.cast_nonneg (A + E - N y))
    _ = (Fintype.card Y * E : ℕ) := by exact_mod_cast hdefsum

set_option maxHeartbeats 4000000 in

open Classical in
theorem rational_even_extension_fiber_and_sum_bound
    (p : ℕ) [Fact p.Prime]
    (S M : Finset (ZMod p)) (a : ZMod p → ZMod p) (z₀ b c : ZMod p)
    (hz₀ : z₀ ∈ S) (ha : ∀ z ∈ S, a z ≠ 0) (hSM : S ⊆ M)
    (hs : S.card + (if b = 0 then 0 else 1) < p) :
    let s := S.card + if b = 0 then 0 else 1
    let C₀ := s * (p - 1) * p + 1
    let C₁ := p * C₀ + (p + 1) * (s - 1) + 1 + (M \ S).card
    ∀ m : ℕ, 3 ≤ m →
      ∀ (E : Type v) [Field E] [Fintype E] [Algebra (ZMod p) E],
        Module.finrank (ZMod p) E = 2 * m →
        let φ : ZMod p →+* E := algebraMap (ZMod p) E
        let DE := (mobiusDenominator S z₀ b).map φ
        let AE := (mobiusNumerator S a z₀ b c).map φ
        (∀ t : ZMod p,
          ((Finset.univ : Finset E).filter fun x =>
            DE.eval x ≠ 0 ∧
              Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t).card <
            p ^ (2 * m - 1) + C₀ * p ^ m) ∧
        (‖∑ x ∈ (Finset.univ : Finset E).filter (fun x => DE.eval x ≠ 0),
          ZMod.stdAddChar (Algebra.trace (ZMod p) E (AE.eval x / DE.eval x))‖ ≤
            ((p * C₀ * p ^ m + (p + 1) * (s - 1) : ℕ) : ℝ)) ∧
        ‖∑ x ∈ (Finset.univ : Finset E).filter (fun x => ∀ z ∈ M, x ≠ φ z),
          ZMod.stdAddChar (Algebra.trace (ZMod p) E
            (φ b * x + φ c + ∑ z ∈ S, φ (a z) / (x - φ z)))‖ ≤
              (C₁ : ℝ) * (p : ℝ) ^ m := by
  intro s C₀ C₁ m hm E _ _ _ hfinrank
  let φ : ZMod p →+* E := algebraMap (ZMod p) E
  let A := mobiusNumerator S a z₀ b c
  let D := mobiusDenominator S z₀ b
  let DE := D.map φ
  let AE := A.map φ
  let h := m - 3
  have hm3 : h + 3 = m := by omega
  rw [← hm3] at hfinrank ⊢
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hspos : 0 < s := by dsimp [s]; have := Finset.card_pos.mpr ⟨z₀, hz₀⟩; split_ifs <;> omega
  obtain ⟨_, hD, _, hDdeg, hAdeg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mobius_normalization φ S a z₀ b c hz₀ ha
  have hDE : DE ≠ 0 := Polynomial.map_ne_zero hD
  have hDEdeg : DE.natDegree = s - 1 := by
    rw [show DE.natDegree = D.natDegree from Polynomial.natDegree_map φ, hDdeg]
    by_cases hb : b = 0 <;> simp [hb, s]
  have hAEdeg : AE.natDegree = s := by
    by_cases hb : b = 0 <;> simpa [AE, A, s, hb] using (Polynomial.natDegree_map φ).trans hAdeg
  have hAD : AE.natDegree = DE.natDegree + 1 := by rw [hAEdeg, hDEdeg]; omega
  have hsE : DE.natDegree + 1 < p := by rw [← hAD, hAEdeg]; exact hs
  let Z := (Finset.univ : Finset E).filter fun x => DE.eval x = 0
  have hZ : Z.card ≤ s - 1 := (Polynomial.card_le_degree_of_subset_roots (by
    intro x hx
    apply (Polynomial.mem_roots hDE).2
    exact (Finset.mem_filter.mp hx).2)).trans_eq hDEdeg
  change
    (∀ t : ZMod p, ((Finset.univ : Finset E).filter fun x => DE.eval x ≠ 0 ∧
      Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t).card <
        p ^ (2 * (h + 3) - 1) + C₀ * p ^ (h + 3)) ∧ _
  have hfib (t : ZMod p) : ((Finset.univ : Finset E).filter fun x => DE.eval x ≠ 0 ∧
      Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t).card <
      p ^ (2 * (h + 3) - 1) + C₀ * p ^ (h + 3) := by
    obtain ⟨e, he, hnon, hred⟩ := exists_nonzero_clearedAuxiliaryCoefficients
      p h hp AE DE hDE hAD hsE (φ t)
    let Ψ := clearedAuxiliaryPolynomial p h AE DE e
    obtain ⟨_, hΨ, hdeg⟩ := clearedAuxiliaryPolynomial_ne_zero_and_degree.{v} p h hp AE DE
      hDE hAD e he hnon
    have hmult := (clearedAuxiliary_hasse_trace_and_multiplicity p h hfinrank A D e t).2 hΨ hred
    let points := (Finset.univ : Finset E).filter fun x => DE.eval x ≠ 0 ∧
      Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t
    let R₀ := p ^ (h + 1)
    have hr : 0 < R₀ := Nat.pow_pos hp0
    have hpts (x : E) (hx : x ∈ points) : R₀ ≤ Ψ.rootMultiplicity x := by
      obtain ⟨_, hx, ht⟩ := Finset.mem_filter.mp hx
      exact hmult x hx ht
    have hsubset : points ⊆ Ψ.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, Polynomial.count_roots]
      exact hr.trans_le (hpts x hx)
    have hcount : R₀ * points.card ≤ Ψ.natDegree := calc
      _ = ∑ x ∈ points, R₀ := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ points, Ψ.rootMultiplicity x := Finset.sum_le_sum hpts
      _ = ∑ x ∈ points, Ψ.roots.count x := by simp only [Polynomial.count_roots]
      _ ≤ ∑ x ∈ Ψ.roots.toFinset, Ψ.roots.count x := Finset.sum_le_sum_of_subset hsubset
      _ = Ψ.roots.card := Multiset.toFinset_sum_count_eq Ψ.roots
      _ ≤ Ψ.natDegree := Polynomial.card_roots' Ψ
    have hboundeq : p ^ (2 * h + 4) + s * (p - 1) * p ^ (2 * h + 5) +
          p ^ (2 * (h + 3)) * p ^ h = R₀ * (p ^ (2 * (h + 3) - 1) + C₀ * p ^ (h + 3)) := by
      have h1 : p ^ (2 * h + 4) = p ^ (h + 1) * p ^ (h + 3) := by rw [← pow_add]; congr 1; omega
      have h2 : p ^ (2 * h + 5) = p ^ (h + 1) * (p * p ^ (h + 3)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have h3 : p ^ (2 * (h + 3)) * p ^ h = p ^ (h + 1) * p ^ (2 * (h + 3) - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp only [R₀, C₀, h1, h2, h3]
      ring
    have hdeg' : Ψ.natDegree < R₀ * (p ^ (2 * (h + 3) - 1) + C₀ * p ^ (h + 3)) := by
      rw [hDEdeg, show s - 1 + 1 = s by omega, hboundeq] at hdeg
      exact hdeg
    change points.card < p ^ (2 * (h + 3) - 1) + C₀ * p ^ (h + 3)
    exact (Nat.mul_lt_mul_left hr).mp (hcount.trans_lt hdeg')
  let g (x : E) : ZMod p := if DE.eval x = 0 then 0 else
    Algebra.trace (ZMod p) E (AE.eval x / DE.eval x)
  let weight : ZMod p → ℂ := ZMod.stdAddChar
  have hweight (t : ZMod p) : ‖weight t‖ = 1 := Circle.norm_coe _
  have hmean : ∑ t : ZMod p, weight t = 0 := by
    simpa [weight] using AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar p (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hgcard : Fintype.card E = Fintype.card (ZMod p) * p ^ (2 * (h + 3) - 1) := calc
    Fintype.card E = p ^ (2 * (h + 3)) := by
      rw [← hfinrank]
      exact (FiniteField.pow_finrank_eq_card p E).symm
    _ = Fintype.card (ZMod p) * p ^ (2 * (h + 3) - 1) := by
      rw [ZMod.card, ← pow_succ']
      congr 1
  have hg (t : ZMod p) :
      ((Finset.univ : Finset E).filter fun x => g x = t).card ≤
        p ^ (2 * (h + 3) - 1) + (C₀ * p ^ (h + 3) + (s - 1)) := by
    let good := (Finset.univ : Finset E).filter fun x => DE.eval x ≠ 0 ∧
      Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) = t
    have hsub : (Finset.univ : Finset E).filter (fun x => g x = t) ⊆ Z ∪ good := by
      intro x hx
      by_cases hx0 : DE.eval x = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, hx0, ?_⟩
        simpa only [g, hx0, ↓reduceIte] using (Finset.mem_filter.mp hx).2
    have ht := hfib t
    have ht' : good.card ≤ p ^ (2 * (h + 3) - 1) + C₀ * p ^ (h + 3) := ht.le
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (by omega))
  have hfull := norm_fintype_sum_comp_le_of_card_fiber_le g weight
    (p ^ (2 * (h + 3) - 1)) (C₀ * p ^ (h + 3) + (s - 1)) hg hgcard hmean (fun t => (hweight t).le)
  simp only [ZMod.card] at hfull
  let regular := (Finset.univ : Finset E).filter fun x => DE.eval x ≠ 0
  have hsplit : (∑ x : E, weight (g x)) =
      (∑ x ∈ regular, weight (Algebra.trace (ZMod p) E (AE.eval x / DE.eval x))) +
      ∑ x ∈ Z, weight (g x) := by
    have heval (x : E) (hx : DE.eval x ≠ 0) : g x =
        Algebra.trace (ZMod p) E (AE.eval x / DE.eval x) := by simp [g, hx]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E)
      (fun x => DE.eval x ≠ 0) (fun x => weight (g x))]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      rw [heval x (Finset.mem_filter.mp hx).2]
    · congr 1
      ext x
      simp [Z]
  have hZn : ‖∑ x ∈ Z, weight (g x)‖ ≤ ((s - 1 : ℕ) : ℝ) := calc
    _ ≤ ∑ x ∈ Z, ‖weight (g x)‖ := norm_sum_le _ _
    _ = (Z.card : ℝ) := by simp only [hweight, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hZ
  have hregular : ‖∑ x ∈ regular, ZMod.stdAddChar
      (Algebra.trace (ZMod p) E (AE.eval x / DE.eval x))‖ ≤
      ((p * C₀ * p ^ (h + 3) + (p + 1) * (s - 1) : ℕ) : ℝ) := calc
    _ = ‖(∑ x : E, weight (g x)) - ∑ x ∈ Z, weight (g x)‖ := by rw [hsplit, add_sub_cancel_right]
    _ ≤ ‖∑ x : E, weight (g x)‖ + ‖∑ x ∈ Z, weight (g x)‖ := norm_sub_le _ _
    _ ≤ ((p * (C₀ * p ^ (h + 3) + (s - 1)) : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) := add_le_add hfull hZn
    _ = ((p * C₀ * p ^ (h + 3) + (p + 1) * (s - 1) : ℕ) : ℝ) := by push_cast; ring
  refine ⟨hfib, hregular, ?_⟩
  let H (x : E) : ℂ := ZMod.stdAddChar (Algebra.trace (ZMod p) E x)
  let f (x : E) : E := φ b * x + φ c + ∑ z ∈ S, φ (a z) / (x - φ z)
  have hmask := (mobius_masked_sum φ S M a z₀ b c hz₀ ha hSM H).2
  have hbterm : ‖(if b = 0 then H (φ c) else 0)‖ ≤ (1 : ℝ) := by
    split_ifs <;> simp [H]
  have hextra : ‖∑ z ∈ M \ S, H (f (φ z))‖ ≤ ((M \ S).card : ℝ) := calc
    _ ≤ ∑ z ∈ M \ S, ‖H (f (φ z))‖ := norm_sum_le _ _
    _ = ((M \ S).card : ℝ) := by simp [H, hweight, weight]
  change ‖∑ x ∈ (Finset.univ : Finset E).filter (fun x => ∀ z ∈ M, x ≠ φ z), H (f x)‖ ≤
    (C₁ : ℝ) * (p : ℝ) ^ (h + 3)
  have hmask' : (∑ x ∈ (Finset.univ : Finset E).filter (fun x => ∀ z ∈ M, x ≠ φ z), H (f x)) =
      (∑ u ∈ regular, H (AE.eval u / DE.eval u)) - (if b = 0 then H (φ c) else 0) -
        ∑ z ∈ M \ S, H (f (φ z)) := by
    convert hmask using 1
    · apply Finset.sum_congr
      · ext x; simp
      · intro x hx; rfl
    · congr 2
      · by_cases hb : b = 0 <;> simp [hb]
      · ext z; simp
  rw [hmask']
  calc
    _ ≤ ‖∑ u ∈ regular, H (AE.eval u / DE.eval u)‖ + 1 + ((M \ S).card : ℝ) :=
      (norm_sub_le _ _).trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr))
    _ ≤ ((p * C₀ * p ^ (h + 3) + (p + 1) * (s - 1) : ℕ) : ℝ) + 1 + ((M \ S).card : ℝ) := by
      gcongr
    _ ≤ (C₁ : ℝ) * (p : ℝ) ^ (h + 3) := by
      have hpPow : (1 : ℝ) ≤ (p : ℝ) ^ (h + 3) := by exact one_le_pow₀ (by exact_mod_cast hp.le)
      simp only [C₁, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow]
      have hfix : (0 : ℝ) ≤ ((p : ℝ) + 1) * (s - 1 : ℕ) + 1 + (M \ S).card :=
        (add_nonneg) (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (Nat.cast_nonneg _)) zero_le_one) (Nat.cast_nonneg _)
      have herr := le_mul_of_one_le_right hfix hpPow
      nlinarith

end PrimeGap186
end

section
open Polynomial

universe u v w

namespace PrimeGap186

noncomputable def maskedReciprocalMonicWeight {K : Type*} [Field K]
    (ψ : AddChar K ℂ) (M : Finset K) (a : K → K) (b c : K)
    (g : Polynomial K) : ℂ := by
  classical
  exact if ∃ z ∈ M, g.eval z = 0 then 0 else
    ψ (c * (g.natDegree : K) - b * g.nextCoeff -
      ∑ z ∈ M, a z * (g.derivative.eval z / g.eval z))

theorem maskedReciprocalMonicWeight_one {K : Type*} [Field K]
    (ψ : AddChar K ℂ) (M : Finset K) (a : K → K) (b c : K) :
    maskedReciprocalMonicWeight ψ M a b c 1 = 1 := by
  simp [maskedReciprocalMonicWeight, Polynomial.nextCoeff]

theorem maskedReciprocalMonicWeight_mul_of_monic {K : Type*} [Field K]
    (ψ : AddChar K ℂ) (M : Finset K) (a : K → K) (b c : K)
    (g h : Polynomial K) (hg : g.Monic) (hh : h.Monic) :
    maskedReciprocalMonicWeight ψ M a b c (g * h) =
      maskedReciprocalMonicWeight ψ M a b c g *
        maskedReciprocalMonicWeight ψ M a b c h := by
  classical
  have hbad_mul : (∃ z ∈ M, (g * h).eval z = 0) ↔
      (∃ z ∈ M, g.eval z = 0) ∨ ∃ z ∈ M, h.eval z = 0 := by
    simp only [eval_mul, mul_eq_zero, and_or_left, exists_or]
  by_cases hg0 : ∃ z ∈ M, g.eval z = 0
  · simp only [maskedReciprocalMonicWeight, hbad_mul, hg0, true_or, ↓reduceIte, zero_mul]
  by_cases hh0 : ∃ z ∈ M, h.eval z = 0
  · simp only [maskedReciprocalMonicWeight, hbad_mul, hh0, or_true, ↓reduceIte, mul_zero]
  have hgval (z : K) (hz : z ∈ M) : g.eval z ≠ 0 := by
    intro hzero
    exact hg0 ⟨z, hz, hzero⟩
  have hhval (z : K) (hz : z ∈ M) : h.eval z ≠ 0 := by
    intro hzero
    exact hh0 ⟨z, hz, hzero⟩
  simp only [maskedReciprocalMonicWeight, hbad_mul, hg0, hh0, or_self, ↓reduceIte]
  rw [← ψ.map_add_eq_mul]
  congr 1
  rw [hg.natDegree_mul hh, hg.nextCoeff_mul hh, Nat.cast_add]
  have hsum :
      (∑ z ∈ M, a z * ((g * h).derivative.eval z / (g * h).eval z)) =
        (∑ z ∈ M, a z * (g.derivative.eval z / g.eval z)) +
          ∑ z ∈ M, a z * (h.derivative.eval z / h.eval z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [derivative_mul, eval_add, eval_mul]
    field_simp [hgval z hz, hhval z hz]
  rw [hsum]
  ring

theorem finsum_maskedReciprocalMonicWeight_eq_zero
    (p : ℕ) [Fact p.Prime] (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (b c : ZMod p) (n : ℕ) (hactive : ∃ j ∈ M, a j ≠ 0)
    (hn : 2 * M.card + (if b = 0 then 0 else 1) ≤ n) :
    (∑ᶠ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
      maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1) = 0 := by
  classical
  let : Fintype {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n} :=
    Fintype.ofEquiv (Fin n → ZMod p)
      (((Polynomial.monicEquivDegreeLT n).trans
        (Polynomial.degreeLTEquiv (ZMod p) n).toEquiv).symm)
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨j, hj, haj⟩ := hactive
  have hMpos : 0 < M.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hn' : 2 * M.card ≤ n := by omega
  have hnpos : 0 < n := by omega
  let Q : Polynomial (ZMod p) := ∏ z ∈ M.erase j, (X - C z)
  let H : Polynomial (ZMod p) := (X - C j) * Q ^ 2
  let κ : ZMod p := (Q.eval j) ^ 2
  have hQmonic : Q.Monic := monic_prod_X_sub_C id _
  have hQdegree : Q.natDegree = (M.erase j).card := by simp [Q]
  have hHdegree : H.natDegree = 2 * M.card - 1 := by
    dsimp only [H]
    rw [(monic_X_sub_C j).natDegree_mul (hQmonic.pow 2), natDegree_X_sub_C,
      hQmonic.natDegree_pow 2, hQdegree, Finset.card_erase_of_mem hj]
    omega
  have hQeval (x : ZMod p) : Q.eval x = ∏ z ∈ M.erase j, (x - z) := by
    simp [Q, Polynomial.eval_prod]
  have hQj : Q.eval j ≠ 0 := by
    simp +contextual [hQeval, Finset.prod_ne_zero_iff, sub_ne_zero, ne_comm]
  have hQzero (z : ZMod p) (hz : z ∈ M) (hzj : z ≠ j) : Q.eval z = 0 := by
    rw [hQeval]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hzj, hz⟩) (by simp)
  have hHzero (z : ZMod p) (hz : z ∈ M) : H.eval z = 0 := by
    by_cases hzj : z = j
    · subst z
      simp [H]
    · simp [H, hQzero z hz hzj]
  have hHderivative (z : ZMod p) (hz : z ∈ M) :
      H.derivative.eval z = if z = j then κ else 0 := by
    by_cases hzj : z = j
    · subst z
      simp [H, κ, derivative_mul, derivative_sq]
    · simp [H, hzj, hQzero z hz hzj, derivative_mul, derivative_sq]
  have hκ : κ ≠ 0 := pow_ne_zero 2 hQj
  let T : ZMod p → Polynomial (ZMod p) → Polynomial (ZMod p) :=
    fun τ g => g + C (τ * g.eval j) * H
  have hTeval (τ : ZMod p) (g : Polynomial (ZMod p)) (z : ZMod p) (hz : z ∈ M) :
      (T τ g).eval z = g.eval z := by
    simp [T, hHzero z hz]
  have hTdegree (τ : ZMod p) (g : Polynomial (ZMod p))
      (hg : g.Monic) (hgn : g.natDegree = n) :
      (T τ g).Monic ∧ (T τ g).natDegree = n := by
    have hpert : (C (τ * g.eval j) * H).natDegree < g.natDegree := by
      calc
        _ ≤ H.natDegree := natDegree_C_mul_le _ _
        _ = 2 * M.card - 1 := hHdegree
        _ < g.natDegree := by rw [hgn]; omega
    exact ⟨hg.add_of_left (degree_lt_degree hpert),
      (natDegree_add_eq_left_of_natDegree_lt hpert).trans hgn⟩
  have hTinv (τ : ZMod p) (g : Polynomial (ZMod p)) : T (-τ) (T τ g) = g := by
    simp [T, hHzero j hj, neg_mul]
  have hTnext (τ : ZMod p) (g : Polynomial (ZMod p))
      (hg : g.Monic) (hgn : g.natDegree = n) (hb : b ≠ 0) :
      (T τ g).nextCoeff = g.nextCoeff := by
    have hdegree := (hTdegree τ g hg hgn).2
    have hnstrong : 2 * M.card + 1 ≤ n := by simpa [hb] using hn
    have hpert : (C (τ * g.eval j) * H).natDegree < n - 1 := by
      calc
        _ ≤ H.natDegree := natDegree_C_mul_le _ _
        _ = 2 * M.card - 1 := hHdegree
        _ < n - 1 := by omega
    simp only [Polynomial.nextCoeff, hdegree, hgn, ite_eq_right hnpos.ne']
    exact coeff_add_eq_left_of_lt hpert
  have hweight (τ : ZMod p) (g : Polynomial (ZMod p))
      (hg : g.Monic) (hgn : g.natDegree = n) :
      maskedReciprocalMonicWeight ZMod.stdAddChar M a b c (T τ g) =
        ZMod.stdAddChar (-a j * κ * τ) *
          maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g := by
    have hbadT : (∃ z ∈ M, (T τ g).eval z = 0) ↔ ∃ z ∈ M, g.eval z = 0 :=
      exists_congr fun z => and_congr_right fun hz => by rw [hTeval τ g z hz]
    by_cases hbad : ∃ z ∈ M, g.eval z = 0
    · simp [maskedReciprocalMonicWeight, hbadT, hbad]
    have hgood (z : ZMod p) (hz : z ∈ M) : g.eval z ≠ 0 := by
      intro hzero
      exact hbad ⟨z, hz, hzero⟩
    simp only [maskedReciprocalMonicWeight, hbadT, ite_eq_right hbad]
    rw [← (ZMod.stdAddChar (N := p)).map_add_eq_mul]
    congr 1
    rw [(hTdegree τ g hg hgn).2, hgn]
    have hbnext : b * (T τ g).nextCoeff = b * g.nextCoeff := by
      by_cases hb : b = 0
      · simp [hb]
      · rw [hTnext τ g hg hgn hb]
    have hsum :
        (∑ z ∈ M, a z * ((T τ g).derivative.eval z / (T τ g).eval z)) =
          (∑ z ∈ M, a z * (g.derivative.eval z / g.eval z)) + a j * τ * κ := by
      calc
        _ = ∑ z ∈ M,
            (a z * (g.derivative.eval z / g.eval z) +
              if z = j then a j * τ * κ else 0) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [hTeval τ g z hz]
          simp only [T, derivative_add, derivative_C_mul,
            eval_add, eval_mul, eval_C]
          rw [hHderivative z hz]
          by_cases hzj : z = j
          · subst z
            simp only [↓reduceIte]
            field_simp [hgood j hj]
          · simp [hzj]
        _ = _ := by rw [Finset.sum_add_distrib]; simp [hj]
    rw [hbnext, hsum]
    ring
  let τ : ZMod p := (-a j * κ)⁻¹
  have hα : -a j * κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr haj) hκ
  have heigen : ZMod.stdAddChar (-a j * κ * τ) = ZMod.stdAddChar (1 : ZMod p) := by
    congr 1
    exact mul_inv_cancel₀ hα
  let e : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n} ≃
      {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n} :=
    { toFun := fun g => ⟨T τ g.1, hTdegree τ g.1 g.2.1 g.2.2⟩
      invFun := fun g => ⟨T (-τ) g.1, hTdegree (-τ) g.1 g.2.1 g.2.2⟩
      left_inv := by
        intro g
        apply Subtype.ext
        exact hTinv τ g.1
      right_inv := by
        intro g
        apply Subtype.ext
        simpa only [neg_neg] using hTinv (-τ) g.1 }
  have heq : ZMod.stdAddChar (1 : ZMod p) *
      (∑ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
        maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1) =
      ∑ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
        maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
          maskedReciprocalMonicWeight ZMod.stdAddChar M a b c (T τ g.1) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [hweight τ g.1 g.2.1 g.2.2, heigen]
      _ = _ := e.sum_comp
        (fun g => maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1)
  exact eq_zero_of_mul_eq_self_left
    (by simpa using ZMod.injective_stdAddChar.ne (one_ne_zero : (1 : ZMod p) ≠ 0)) heq

noncomputable def maskedReciprocalEulerPolynomial
    (p : ℕ) [Fact p.Prime] (M : Finset (ZMod p))
    (a : ZMod p → ZMod p) (b c : ZMod p) : Polynomial ℂ := by
  classical
  exact ∑ n ∈ Finset.range (2 * M.card + (if b = 0 then 0 else 1)),
    Polynomial.monomial n
      (∑ᶠ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
        maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1)

theorem maskedReciprocalEulerPolynomial_spec
    (p : ℕ) [Fact p.Prime] (M : Finset (ZMod p))
    (a : ZMod p → ZMod p) (b c : ZMod p)
    (hactive : ∃ j ∈ M, a j ≠ 0) :
    let L := maskedReciprocalEulerPolynomial p M a b c
    L.coeff 0 = 1 ∧
    L.natDegree < 2 * M.card + (if b = 0 then 0 else 1) ∧
    (∀ n : ℕ, L.coeff n =
      ∑ᶠ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
        maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1) ∧
    L = (L.reverse.roots.map
      (fun α => (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ))).prod ∧
    L.reverse.roots.card = L.natDegree := by
  classical
  let L := maskedReciprocalEulerPolynomial p M a b c
  let N := 2 * M.card + (if b = 0 then 0 else 1)
  have htrunc (n : ℕ) : L.coeff n = if n < N then
      (∑ᶠ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
        maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1) else 0 := by
    dsimp only [L]
    delta maskedReciprocalEulerPolynomial
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq', Finset.mem_range, N]
  have hcoef (n : ℕ) : L.coeff n =
      ∑ᶠ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = n},
        maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1 := by
    rw [htrunc]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
    · rw [ite_eq_right hn]
      symm
      apply finsum_maskedReciprocalMonicWeight_eq_zero p M a b c n hactive
      exact Nat.le_of_not_gt hn
  have h0sum : (∑ᶠ g : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = 0},
      maskedReciprocalMonicWeight ZMod.stdAddChar M a b c g.1) = 1 := by
    let unit : {g : Polynomial (ZMod p) // g.Monic ∧ g.natDegree = 0} := ⟨1, by simp⟩
    rw [finsum_eq_single _ unit]
    · exact maskedReciprocalMonicWeight_one ZMod.stdAddChar M a b c
    · intro g hg
      exact (hg (Subtype.ext (Polynomial.eq_one_of_monic_natDegree_zero g.2.1 g.2.2))).elim
  have h0 : L.coeff 0 = 1 := (hcoef 0).trans h0sum
  have hne : L ≠ 0 := by intro he; simp [he] at h0
  have hdeg : L.natDegree < N := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    rw [htrunc i, ite_eq_right (Nat.not_lt_of_ge hi)]
  have htrail : L.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [h0]))
  have hdouble : L.reverse.reverse = L := by
    rw [Polynomial.reverse, Polynomial.reverse_natDegree, htrail, Nat.sub_zero]
    exact Polynomial.reflect_reflect
  have hmon : L.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff_eq_coeff_zero (by simp [h0]), h0]
  have hcard : L.reverse.roots.card = L.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits L.reverse),
      Polynomial.reverse_natDegree, htrail, Nat.sub_zero]
  have hlin (z : ℂ) : (Polynomial.X - Polynomial.C z : Polynomial ℂ).reverse =
      1 - Polynomial.C z * Polynomial.X := by
    rw [Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.reflect_sub,
      Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one]
  have hprod (s : Multiset (Polynomial ℂ)) : s.prod.reverse =
      (s.map Polynomial.reverse).prod := by
    induction s using Multiset.induction_on with
    | empty => simp [Polynomial.reverse]
    | cons F s ih => simp [Polynomial.reverse_mul_of_domain, ih]
  have hfact := (IsAlgClosed.splits L.reverse).eq_prod_roots_of_monic hmon
  have hrecip : L = (L.reverse.roots.map (fun α =>
      (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ))).prod := by
    calc
      L = L.reverse.reverse := hdouble.symm
      _ = ((L.reverse.roots.map (Polynomial.X - Polynomial.C ·)).prod).reverse :=
        congrArg Polynomial.reverse hfact
      _ = _ := by
        rw [hprod, Multiset.map_map]
        congr 1
        exact Multiset.map_congr rfl (fun z _ => hlin z)
  exact ⟨h0, hdeg, hcoef, hrecip, hcard⟩

theorem finite_masked_index {K : Type*} [Field K] [Finite K] (N : ℕ) :
    Finite {P : Polynomial K // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N} := by
  let _ : Finite (Polynomial.degreeLT K (N + 1)) := Module.finite_of_finite K
  let f (P : {P : Polynomial K // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N}) :
      Polynomial.degreeLT K (N + 1) :=
    ⟨P.1, by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree P.2.2.1.ne_zero]
      exact_mod_cast Nat.lt_succ_of_le P.2.2.2⟩
  apply Finite.of_injective f
  intro P Q h
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

theorem coeff_reciprocal_series {R : Type*} [CommRing R]
    (z : R) {e n : ℕ} (he : e ≠ 0) :
    PowerSeries.coeff n
      (PowerSeries.subst (PowerSeries.X ^ e)
        (PowerSeries.rescale z (PowerSeries.mk 1))) =
      if e ∣ n then z ^ (n / e) else 0 := by
  simp [PowerSeries.coeff_subst_X_pow he]

theorem coeff_finiteEuler_maskedReciprocalMonicWeight
    {K : Type*} [Field K] [Finite K]
    (ψ : AddChar K ℂ) (M : Finset K) (a : K → K) (b c : K)
    (N j : ℕ) (hj : j ≤ N) :
    let I := {P : Polynomial K //
      P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N}
    PowerSeries.coeff j
      (∏ᶠ P : I,
        PowerSeries.subst
          ((PowerSeries.X : PowerSeries ℂ) ^ P.1.natDegree)
          (PowerSeries.rescale
            (maskedReciprocalMonicWeight ψ M a b c P.1)
            (PowerSeries.mk 1))) =
      ∑ᶠ g : {g : Polynomial K // g.Monic ∧ g.natDegree = j},
        maskedReciprocalMonicWeight ψ M a b c g.1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let I := {P : Polynomial K // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N}
  let _ : Finite I := finite_masked_index N
  let _ : Fintype I := Fintype.ofFinite I
  let J := {g : Polynomial K // g.Monic ∧ g.natDegree = j}
  let _ : Fintype J := Fintype.ofEquiv (Fin j → K)
    (((Polynomial.monicEquivDegreeLT j).trans (Polynomial.degreeLTEquiv K j).toEquiv).symm)
  let e : I → ℕ := fun P => P.1.natDegree
  let w : I → ℂ := fun P => maskedReciprocalMonicWeight ψ M a b c P.1
  have he : ∀ P, e P ≠ 0 := fun P => P.2.2.1.natDegree_pos.ne'
  let weight : (I →₀ ℕ) →+ ℕ := Finsupp.weight e
  let _ : Fintype {m : I →₀ ℕ // weight m = j} := (Finsupp.finite_of_nat_weight_eq e he j).fintype
  let product (m : I →₀ ℕ) := (m.toMultiset.map Subtype.val).prod
  have hmonic (m : I →₀ ℕ) : (product m).Monic := by
    apply Polynomial.monic_multiset_prod_of_monic
    intro P hP
    exact P.2.1
  have hdeg (m : I →₀ ℕ) : (product m).natDegree = weight m := by
    rw [show product m = (m.toMultiset.map Subtype.val).prod from rfl,
      Polynomial.natDegree_multiset_prod_of_monic]
    · rw [Multiset.map_map, show (Polynomial.natDegree ∘ Subtype.val : I → ℕ) = e from rfl,
        Finsupp.toMultiset_map, Finsupp.sum_toMultiset, Finsupp.sum_mapDomain_index]
      · rfl
      · exact fun _ => zero_smul _ _
      · intro _ x y; exact add_nsmul _ _ _
    · intro g hg
      obtain ⟨P, hp, rfl⟩ := Multiset.mem_map.mp hg
      exact P.2.1
  have hfact (m : I →₀ ℕ) :
      UniqueFactorizationMonoid.normalizedFactors (product m) = m.toMultiset.map Subtype.val := by
    let s := m.toMultiset.map Subtype.val
    have hs : ∀ g ∈ s, Irreducible g := by
      intro g hg
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hg
      exact P.2.2.1
    change UniqueFactorizationMonoid.normalizedFactors s.prod = s
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s hs]
    rw [show s.map normalize = s.map id by
      apply Multiset.map_congr rfl
      intro g hg
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hg
      exact P.2.1.normalize_eq_self, Multiset.map_id]
  have hinj : Function.Injective product := by
    intro m r h
    have hmaps : m.toMultiset.map Subtype.val = r.toMultiset.map Subtype.val := by
      rw [← hfact m, ← hfact r, h]
    simpa only [Finsupp.toMultiset_toFinsupp] using congrArg Multiset.toFinsupp
      (Multiset.map_injective Subtype.val_injective hmaps)
  let factor (g : J) : I →₀ ℕ := Multiset.toFinsupp
    ((UniqueFactorizationMonoid.normalizedFactors g.1).attach.map fun P =>
      let facets := (Polynomial.mem_normalizedFactors_iff g.2.1.ne_zero).mp P.2
      (⟨P.1, facets.2.1, facets.1, (Polynomial.natDegree_le_of_dvd facets.2.2 g.2.1.ne_zero).trans
        (g.2.2.le.trans hj)⟩ : I))
  have hfmap (g : J) : (factor g).toMultiset.map Subtype.val =
      UniqueFactorizationMonoid.normalizedFactors g.1 := by
    dsimp only [factor]
    rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
    exact Multiset.attach_map_val _
  have hfprod (g : J) : product (factor g) = g.1 := by
    change (Multiset.map (fun P : I => P.1) (Finsupp.toMultiset (factor g))).prod = g.1
    rw [hfmap, UniqueFactorizationMonoid.prod_normalizedFactors_eq g.2.1.ne_zero,
      g.2.1.normalize_eq_self]
  let equiv : {m : I →₀ ℕ // weight m = j} ≃ J := Equiv.ofBijective
    (fun m => ⟨product m, hmonic m, (hdeg m).trans m.2⟩) ⟨by
      intro m n h
      apply Subtype.ext
      exact hinj (congrArg Subtype.val h), by
      intro g
      refine ⟨⟨factor g, ?_⟩, Subtype.ext (hfprod g)⟩
      rw [← hdeg, hfprod g, g.2.2]⟩
  have hwmult (s : Multiset (Polynomial K)) (h : ∀ P ∈ s, P.Monic) :
      maskedReciprocalMonicWeight ψ M a b c s.prod =
        (s.map (maskedReciprocalMonicWeight ψ M a b c)).prod := by
    induction s using Multiset.induction_on with
    | empty => simpa using maskedReciprocalMonicWeight_one ψ M a b c
    | @cons q s ih =>
      rw [Multiset.prod_cons, maskedReciprocalMonicWeight_mul_of_monic ψ M a b c q s.prod]
      · simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [ih (by intro g hg; exact h g (by simp [hg]))]
      · exact h q (by simp)
      · rw [← Multiset.map_id s]
        apply Polynomial.monic_multiset_prod_of_monic
        intro g hg
        exact h g (by simp [hg])
  change PowerSeries.coeff j (∏ᶠ P : I, _) = ∑ᶠ g : J, _
  rw [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
  change PowerSeries.coeff j (∏ P : I,
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ e P)
        (PowerSeries.rescale (w P) (PowerSeries.mk 1))) =
    ∑ g : J, maskedReciprocalMonicWeight ψ M a b c g.1
  rw [PowerSeries.coeff_prod]
  have hterm (l : I →₀ ℕ) :
      (∏ P : I, PowerSeries.coeff (l P) (PowerSeries.subst
          ((PowerSeries.X : PowerSeries ℂ) ^ e P) (PowerSeries.rescale (w P) (PowerSeries.mk 1)))) =
      if ∀ P, e P ∣ l P then (∏ P : I, w P ^ (l P / e P)) else 0 := by
    calc
      _ = ∏ P : I, if e P ∣ l P then w P ^ (l P / e P) else 0 :=
        Finset.prod_congr rfl fun P _ => coeff_reciprocal_series _ (he P)
      _ = _ := Fintype.prod_ite_zero
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  let good := (Finset.finsuppAntidiag Finset.univ j).filter (fun l : I →₀ ℕ => ∀ P, e P ∣ l P)
  let scale (m : I →₀ ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun P => e P * m P)
  let unscale (l : I →₀ ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun P => l P / e P)
  have huscale (m : I →₀ ℕ) : unscale (scale m) = m := by
    ext P
    simp only [unscale, scale, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (he P))]
  have hscaleu (l : I →₀ ℕ) (hl : ∀ P, e P ∣ l P) : scale (unscale l) = l := by
    ext P
    simp only [unscale, scale, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [mul_comm, Nat.div_mul_cancel (hl P)]
  have hsdeg (m : I →₀ ℕ) : (∑ P : I, (scale m) P) = weight m := by
    simp [weight, Finsupp.weight_eq_sum, scale, mul_comm]
  have hudeg (l : I →₀ ℕ) (hl : ∀ P, e P ∣ l P) : weight (unscale l) = ∑ P : I, l P := by
    rw [show weight = Finsupp.weight e from rfl, Finsupp.weight_eq_sum]
    apply Finset.sum_congr rfl
    intro P _
    simp only [unscale, Finsupp.equivFunOnFinite_symm_apply_apply, nsmul_eq_mul]
    exact Nat.div_mul_cancel (hl P)
  change (∑ l ∈ good, ∏ P, w P ^ (l P / e P)) = _
  have hrestrict : (∑ l ∈ good, ∏ P, w P ^ (l P / e P)) =
      ∑ m : {m : I →₀ ℕ // weight m = j}, ∏ P, w P ^ (m.1 P) := by
    symm
    apply Finset.sum_bij (fun m _ => scale m.1)
    · intro m _
      simp only [good, Finset.mem_filter, Finset.mem_finsuppAntidiag]
      refine ⟨⟨?_, Finset.subset_univ _⟩, ?_⟩
      · rw [hsdeg]; exact m.2
      · intro P
        exact dvd_mul_right _ _
    · intro m _ r _ eq
      apply Subtype.ext
      simpa only [huscale] using congrArg unscale eq
    · intro l hl
      simp only [good, Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      let m : I →₀ ℕ := unscale l
      refine ⟨⟨m, ?_⟩, Finset.mem_univ _, hscaleu l hl.2⟩
      rw [hudeg l hl.2]
      exact hl.1.1
    · intro m _
      simp [scale, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.mul_div_cancel_left _
        (Nat.pos_of_ne_zero <| he _)]
  rw [hrestrict]
  rw [← (equiv.sum_comp _)]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (equiv m).1 = product m.1 from rfl]
  have hmmon : ∀ g ∈ (m.1.toMultiset.map Subtype.val), Polynomial.Monic g := by
    intro g hg
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hg
    exact P.2.1
  dsimp only [product]
  rw [hwmult _ hmmon, Multiset.map_map]
  change (∏ P : I, w P ^ (m.1 P)) = (m.1.toMultiset.map w).prod
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index]
  · exact (Finsupp.prod_pow m.1 w).symm
  · exact fun _ => pow_zero _
  · intro _ l n
    rw [pow_add]

theorem reciprocal_mul_local {R : Type*} [CommRing R]
    (z : R) {e : ℕ} (he : e ≠ 0) :
    PowerSeries.subst (PowerSeries.X ^ e) (PowerSeries.rescale z (PowerSeries.mk 1)) *
      (1 - PowerSeries.C z * PowerSeries.X ^ e) = 1 := by
  have hbase := PowerSeries.mk_one_mul_one_sub_eq_one R
  have hscale := congrArg (PowerSeries.rescale z) hbase
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hscale
  let hs := PowerSeries.HasSubst.X_pow (R := R) he
  let f : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom hs
  have h := congrArg f hscale
  simp only [map_mul, map_sub, map_one, f, PowerSeries.substAlgHom_X] at h
  rw [PowerSeries.coe_substAlgHom hs, PowerSeries.subst_C] at h
  exact h

theorem X_mul_deriv_reciprocal {R : Type*} [CommRing R]
    (z : R) {e : ℕ} (he : e ≠ 0) :
    PowerSeries.X * PowerSeries.derivative
        (PowerSeries.subst (PowerSeries.X ^ e) (PowerSeries.rescale z (PowerSeries.mk 1))) =
      PowerSeries.C (e : R) *
        PowerSeries.subst (PowerSeries.X ^ e) (PowerSeries.rescale z (PowerSeries.mk 1)) *
          (PowerSeries.subst (PowerSeries.X ^ e) (PowerSeries.rescale z (PowerSeries.mk 1)) -
            1) := by
  let L : PowerSeries R := PowerSeries.subst (PowerSeries.X ^ e)
    (PowerSeries.rescale z (PowerSeries.mk 1))
  let Q : PowerSeries R := 1 - PowerSeries.C z * PowerSeries.X ^ e
  have hInv : L * Q = 1 := reciprocal_mul_local z he
  have hDer : L * PowerSeries.derivative Q + Q * PowerSeries.derivative L = 0 := by
    have h := congrArg (PowerSeries.derivative (R := R)) hInv
    rw [Derivation.leibniz, PowerSeries.derivative_one] at h
    simpa only [smul_eq_mul, add_comm] using h
  have hQDer : PowerSeries.derivative Q =
      -PowerSeries.C ((e : R) * z) * PowerSeries.X ^ (e - 1) := by
    simp [Q, Derivation.leibniz, smul_eq_mul]
    ring
  rw [hQDer] at hDer
  have hPow : (PowerSeries.X : PowerSeries R) * PowerSeries.X ^ (e - 1) = PowerSeries.X ^ e :=
    mul_pow_sub_one he _
  rw [map_mul] at hDer
  simp only [map_natCast] at hDer
  rw [map_natCast]
  linear_combination
    (PowerSeries.X * L) * hDer -
      (PowerSeries.X * PowerSeries.derivative L + (e : PowerSeries R) * L) * hInv +
      ((e : PowerSeries R) * PowerSeries.C z * L ^ 2) * hPow

theorem X_mul_deriv_product {I : Type*} [Fintype I] {R : Type*} [CommRing R]
    (e : I → ℕ) (he : ∀ i, e i ≠ 0) (z : I → R) :
    PowerSeries.X * PowerSeries.derivative (∏ i : I,
      PowerSeries.subst (PowerSeries.X ^ (e i)) (PowerSeries.rescale (z i) (PowerSeries.mk 1))) =
      (∏ i : I, PowerSeries.subst (PowerSeries.X ^ (e i))
        (PowerSeries.rescale (z i) (PowerSeries.mk 1))) *
      ∑ i : I, PowerSeries.C (e i : R) *
        (PowerSeries.subst (PowerSeries.X ^ (e i)) (PowerSeries.rescale (z i) (PowerSeries.mk 1)) -
        1) := by
  classical
  let L (i : I) : PowerSeries R := PowerSeries.subst (PowerSeries.X ^ (e i))
    (PowerSeries.rescale (z i) (PowerSeries.mk 1))
  let s : Finset I := Finset.univ
  change PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, L i) =
    (∏ i ∈ s, L i) * (∑ i ∈ s, PowerSeries.C (e i : R) * (L i - 1))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have hlocal := X_mul_deriv_reciprocal (z a) (he a)
    linear_combination (L a) * ih + (∏ i ∈ s, L i) * hlocal

theorem coeff_logderiv_of_coeff_eq {R : Type*} [CommSemiring R]
    [IsLeftCancelAdd R] {L A B C : PowerSeries R} {N : ℕ}
    (hLB : PowerSeries.X * PowerSeries.derivative L = L * B)
    (hAC : PowerSeries.X * PowerSeries.derivative A = A * C)
    (hB0 : PowerSeries.constantCoeff B = 0) (hC0 : PowerSeries.constantCoeff C = 0)
    (hL0 : PowerSeries.coeff 0 L = 1)
    (hcoeff : ∀ j, j ≤ N → PowerSeries.coeff j L = PowerSeries.coeff j A)
    {n : ℕ} (hnN : n ≤ N) : PowerSeries.coeff n B = PowerSeries.coeff n C := by
  have hrec (D E : PowerSeries R) (hDE : PowerSeries.X * PowerSeries.derivative D = D * E)
      (hE0 : PowerSeries.constantCoeff E = 0) (k : ℕ) : (k : R) * PowerSeries.coeff k D =
      ∑ i ∈ Finset.range k, PowerSeries.coeff (k - (i + 1)) D * PowerSeries.coeff (i + 1) E := by
    cases k with
    | zero => simp
    | succ k =>
      have h := congrArg (PowerSeries.coeff (k+1)) hDE
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        ← Finset.Nat.sum_antidiagonal_swap] at h
      simp only [Prod.fst_swap, Prod.snd_swap] at h
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [← mul_comm, Nat.cast_add, Nat.cast_one, h, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hE0, mul_zero, add_zero]
  have hA0 : PowerSeries.coeff 0 A = 1 := (hcoeff 0 (Nat.zero_le N)).symm.trans hL0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hB0, hC0]
    | succ k =>
      have hrecL := hrec L B hLB hB0 (k + 1)
      have hrecA := hrec A C hAC hC0 (k + 1)
      have hsums : (∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (k + 1 - (i + 1)) L *
        PowerSeries.coeff (i + 1) B) = ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff (k + 1 - (i + 1)) A * PowerSeries.coeff (i + 1) C := by
        rw [← hrecL, ← hrecA, hcoeff (k + 1) hnN]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsums
      have hprevious : (∑ i ∈ Finset.range k, PowerSeries.coeff (k + 1 - (i + 1)) L *
        PowerSeries.coeff (i + 1) B) = ∑ i ∈ Finset.range k, PowerSeries.coeff (k + 1 - (i + 1)) A *
        PowerSeries.coeff (i + 1) C := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff _ ((Nat.sub_le _ _).trans hnN)]
        rw [ih (i + 1) (by simp only [Finset.mem_range] at hi; omega)
          (by simp only [Finset.mem_range] at hi; omega)]
      rw [hprevious] at hsums
      simp only [Nat.sub_self, hL0, hA0, one_mul] at hsums
      exact add_left_cancel hsums

theorem sum_extension_monic_irred
    {K : Type*} [Field K] [Finite K] (p n : ℕ)
    [Fact p.Prime] [CharP K p] [NeZero n]
    [Fintype (FiniteField.Extension K p n)]
    [Fintype {P : Polynomial K // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n}]
    {V : Type*} [AddCommMonoid V] (f : Polynomial K → V) :
    (∑ x : FiniteField.Extension K p n, f (minpoly K x)) =
      ∑ P : { P : Polynomial K // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n },
        if P.1.natDegree ∣ n then P.1.natDegree • f P.1 else 0 := by
  classical
  let E := FiniteField.Extension K p n
  let I := { P : Polynomial K // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n }
  let J := { P : I // P.1.natDegree ∣ n }
  let _ : Finite (ConjRootClass K E) :=
    .of_surjective (ConjRootClass.mk K : E → _) Quotient.mk_surjective
  let _ := Fintype.ofFinite (ConjRootClass K E)
  let ccp (d : ConjRootClass K E) : J :=
    ⟨⟨d.minpoly, d.monic_minpoly, d.irreducible_minpoly,
      Nat.le_of_dvd (NeZero.pos n) (by
        simpa only [E, FiniteField.finrank_extension] using
          d.irreducible_minpoly.natDegree_dvd_finrank d.splits_minpoly)⟩, by
      simpa only [E, FiniteField.finrank_extension] using
        d.irreducible_minpoly.natDegree_dvd_finrank d.splits_minpoly⟩
  have hinj : Function.Injective ccp := by
    intro d c h
    exact ConjRootClass.minpoly_injective (congrArg (fun P : J => P.1.1) h)
  have hsurj : Function.Surjective ccp := by
    intro P
    let _ : Fact (Irreducible P.1.1) := ⟨P.1.2.2.1⟩
    have hfne := P.1.2.2.1.ne_zero
    have hdiv : Module.finrank K (AdjoinRoot P.1.1) ∣ Module.finrank K E := by
      rw [(AdjoinRoot.powerBasis hfne).finrank, AdjoinRoot.powerBasis_dim,
        FiniteField.finrank_extension]
      exact P.2
    let g : AdjoinRoot P.1.1 →ₐ[K] E := (FiniteField.nonempty_algHom_of_finrank_dvd hdiv).some
    have hmin : minpoly K (AdjoinRoot.root P.1.1) = P.1.1 := by
      simpa [P.1.2.1.leadingCoeff] using AdjoinRoot.minpoly_root hfne
    refine ⟨ConjRootClass.mk K (g (AdjoinRoot.root P.1.1)), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change minpoly K (g (AdjoinRoot.root P.1.1)) = P.1.1
    simpa [hmin] using minpoly.algHom_eq g g.injective (AdjoinRoot.root P.1.1)
  let equiv := Equiv.ofBijective ccp ⟨hinj, hsurj⟩
  change (∑ x : E, f (minpoly K x)) = _
  rw [← Fintype.sum_fiberwise (ConjRootClass.mk K) (fun x : E => f (minpoly K x))]
  have hc (d : ConjRootClass K E) :
      (∑ x : {x : E // ConjRootClass.mk K x = d}, f (minpoly K x.1)) =
        d.minpoly.natDegree • f d.minpoly := by
    let _ : Fintype d.carrier := Fintype.ofFinite _
    have hdcard : Fintype.card {x : E // ConjRootClass.mk K x = d} = d.minpoly.natDegree := calc
      _ = Fintype.card d.carrier := by
        apply Fintype.card_congr
        exact Equiv.refl _
      _ = Fintype.card (d.minpoly.rootSet E) := Fintype.card_congr
          (Set.equivOfEq d.rootSet_minpoly_eq_carrier).symm
      _ = d.minpoly.natDegree := Polynomial.card_rootSet_eq_natDegree d.separable_minpoly
        d.splits_minpoly
    calc
      _ = ∑ _x : {x : E // ConjRootClass.mk K x = d}, f d.minpoly := by
        apply Fintype.sum_congr
        intro x
        rw [← ConjRootClass.minpoly_mk (K := K) x.1, x.2]
      _ = Fintype.card {x : E // ConjRootClass.mk K x = d} • f d.minpoly := by simp
      _ = d.minpoly.natDegree • f d.minpoly := by rw [hdcard]
  simp_rw [hc]
  calc
    (∑ d : ConjRootClass K E, d.minpoly.natDegree • f d.minpoly) = ∑ P : J, P.1.1.natDegree •
        f P.1.1 :=
      equiv.sum_comp (fun P => P.1.1.natDegree • f P.1.1)
    _ = ∑ P ∈ (Finset.univ : Finset I).filter (fun P => P.1.natDegree ∣ n),
        P.1.natDegree • f P.1 := by
      symm
      apply Finset.sum_subtype
      intro P
      simp
    _ = _ := Finset.sum_filter _ _

theorem root_log_derivative (s : Multiset ℂ) :
    let A := (s.map fun z : ℂ => (1 - PowerSeries.C z * PowerSeries.X)).prod
    let B := (s.map fun z : ℂ => PowerSeries.C (-z) * PowerSeries.X *
      PowerSeries.subst (PowerSeries.X ^ 1) (PowerSeries.rescale z (PowerSeries.mk 1))).sum
    PowerSeries.X * PowerSeries.derivative A = A * B ∧ PowerSeries.constantCoeff B = 0 ∧
      ∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n B = -(s.map fun z : ℂ => z ^ n).sum := by
  let localE (z : ℂ) : PowerSeries ℂ := PowerSeries.subst (PowerSeries.X ^ 1)
    (PowerSeries.rescale z (PowerSeries.mk 1))
  let lt (z : ℂ) : PowerSeries ℂ := 1 - PowerSeries.C z * PowerSeries.X
  let term (z : ℂ) := PowerSeries.C (-z) * PowerSeries.X * localE z
  have hl (z : ℂ) : PowerSeries.X * PowerSeries.derivative (lt z) = lt z * term z := by
    have hi : localE z * lt z = 1 := by
      simpa only [localE, lt, pow_one] using reciprocal_mul_local z (e := 1) one_ne_zero
    have hd : PowerSeries.derivative (lt z) = PowerSeries.C (-z) := by
      simp [lt, Derivation.leibniz, smul_eq_mul]
    rw [hd]
    dsimp only [term]
    linear_combination -(PowerSeries.C (-z) * PowerSeries.X) * hi
  have hcoeff (z : ℂ) (k : ℕ) (hk : k ≠ 0) : PowerSeries.coeff k (term z) = -(z ^ k) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [term, localE, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ']
  change
    PowerSeries.X * PowerSeries.derivative (s.map lt).prod = (s.map lt).prod * (s.map term).sum ∧
      PowerSeries.constantCoeff (s.map term).sum = 0 ∧
        ∀ n, n ≠ 0 → PowerSeries.coeff n (s.map term).sum = -(s.map fun z : ℂ => z ^ n).sum
  refine ⟨?_, ?_, ?_⟩
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Derivation.leibniz]
      simp only [smul_eq_mul]
      have hh := hl a
      linear_combination lt a * ih + (s.map lt).prod * hh
  · simp [map_multiset_sum, Multiset.map_map, term]
  · intro n hn
    simp [map_multiset_sum, Multiset.map_map, hcoeff, hn]

theorem isolated_bases_le_one {N : ℕ} (z w : Fin N → ℂ)
    (hz : Function.Injective z) (hw : ∀ i, w i ≠ 0) (C : ℝ) (n0 : ℕ)
    (hb : ∀ n, n0 ≤ n → ‖∑ i, w i * z i ^ n‖ ≤ C) : ∀ i, ‖z i‖ ≤ 1 := by
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde z
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz
  intro i
  let D : ℝ := ∑ j : Fin N, C * ‖V.adjugate j i‖
  have hwin (n : ℕ) : (fun j : Fin N => ∑ k, w k * z k ^ (n + (j : ℕ))) =
      Matrix.vecMul (fun k => w k * z k ^ n) V := by
    funext j
    simp only [Matrix.vecMul_apply_eq_sum, V, Matrix.vandermonde_apply, pow_add, mul_assoc]
  have hisolate (n : ℕ) : Matrix.vecMul (fun j : Fin N => ∑ k, w k * z k ^ (n + (j : ℕ)))
      V.adjugate i = V.det * (w i * z i ^ n) := by
    rw [hwin, Matrix.vecMul_vecMul, Matrix.mul_adjugate]
    rw [Matrix.vecMul_smul, Matrix.vecMul_one]
    rfl
  have hu (n : ℕ) (hn : n0 ≤ n) : ‖V.det * (w i * z i ^ n)‖ ≤ D := by
    rw [← hisolate n]
    change ‖∑ j : Fin N, (∑ k, w k * z k ^ (n + (j : ℕ))) * V.adjugate j i‖ ≤ D
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb (n + (j : ℕ)) (by omega)) (norm_nonneg _)
  by_contra hi
  have hi1 : 1 < ‖z i‖ := lt_of_not_ge hi
  have hscale : 0 < ‖V.det‖ * ‖w i‖ := mul_pos (norm_pos_iff.mpr hdet) (norm_pos_iff.mpr (hw i))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D / (‖V.det‖ * ‖w i‖)) hi1
  have hmle : ‖z i‖ ^ m ≤ ‖z i‖ ^ (m + n0) := pow_le_pow_right₀ hi1.le (by omega)
  have hgrowth := (div_lt_iff₀' hscale).mp (hm.trans_le hmle)
  have ht := hu (m + n0) (by omega)
  rw [norm_mul, norm_mul, norm_pow] at ht
  nlinarith

theorem bounded_even_roots (s : Multiset ℂ) {q C : ℝ} (hq : 0 < q) (n0 : ℕ)
    (hbound : ∀ m, n0 ≤ m → ‖(s.map fun z => z ^ (2 * m)).sum‖ ≤ C * q ^ m) :
    ∀ z ∈ s, ‖z‖ ≤ Real.sqrt q := by
  classical
  let u : Multiset ℂ := s.map fun z => z ^ 2 / (q : ℂ)
  have hu : ∀ m, n0 ≤ m → ‖(u.map fun z => z ^ m).sum‖ ≤ C := by
    intro m hm
    have heval : (u.map fun z => z ^ m).sum = (s.map fun z => z ^ (2 * m)).sum / (q : ℂ) ^ m := by
      simp only [u, Multiset.map_map, Function.comp_def, div_pow, ← pow_mul,
        Multiset.sum_map_div]
    rw [heval, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le]
    rw [div_le_iff₀ (pow_pos hq m)]
    simpa [mul_comm] using hbound m hm
  let t := u.toFinset
  let w : t → ℂ := fun z => (u.count (z : ℂ) : ℂ)
  have hw : ∀ z : t, w z ≠ 0 := by
    intro z
    exact Nat.cast_ne_zero.mpr
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)).ne'
  have ht : ∀ m, n0 ≤ m → ‖∑ z : t, w z * (z : ℂ) ^ m‖ ≤ C := by
    intro m hm
    have hh : (∑ z : t, w z * (z : ℂ) ^ m) = (u.map fun z => z ^ m).sum := by
      calc
        _ = ∑ z ∈ u.toFinset, (u.count z : ℂ) * z ^ m := Finset.sum_coe_sort _ _
        _ = _ := by
          simpa only [nsmul_eq_mul] using
            (Finset.sum_multiset_map_count u (fun z : ℂ => z ^ m)).symm
    rw [hh]
    exact hu m hm
  let equiv : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  let z' : Fin (Fintype.card t) → ℂ := fun j => ((equiv.symm j : t) : ℂ)
  let w' := w ∘ equiv.symm
  have hb' : ∀ m, n0 ≤ m → ‖∑ j, w' j * z' j ^ m‖ ≤ C := by
    intro m hm
    rw [← equiv.sum_comp (fun j => w' j * z' j ^ m)]
    simpa [w', z'] using ht m hm
  have hnorm := isolated_bases_le_one z' w' (Subtype.val_injective.comp equiv.symm.injective)
    (fun j => hw (equiv.symm j)) C n0 hb'
  intro z hz
  have hzMem : z ^ 2 / (q : ℂ) ∈ u := Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  let i : t := ⟨z ^ 2 / (q : ℂ), Multiset.mem_toFinset.mpr hzMem⟩
  have hiNorm := hnorm (equiv i)
  simp only [z', Equiv.symm_apply_apply] at hiNorm
  change ‖z ^ 2 / (q : ℂ)‖ ≤ 1 at hiNorm
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le] at hiNorm
  exact Real.le_sqrt_of_sq_le ((div_le_one₀ hq).mp hiNorm)

open Classical in
theorem sum_active_poles {K E : Type*} [Field K] [Field E] (φ : K →+* E)
    (M : Finset K) (a : K → K) (x : E) :
    (∑ z ∈ M, φ (a z) / (x - φ z)) =
      ∑ z ∈ M.filter (fun z => a z ≠ 0), φ (a z) / (x - φ z) := by
  symm
  exact Finset.sum_filter_of_ne fun z _ hz ha => hz (by simp [ha])

noncomputable def maskedReciprocalLocal
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (x : ZMod p) : ℂ := by
  classical
  exact if x ∈ M then 0 else
    ZMod.stdAddChar (∑ z ∈ M, a z / (x - z))

theorem norm_maskedReciprocalLocal
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (x : ZMod p) :
    ‖maskedReciprocalLocal p M a x‖ =
      if x ∈ M then 0 else 1 := by
  simp [maskedReciprocalLocal, apply_ite, ZMod.stdAddChar_apply]

theorem maskedReciprocalLocal_of_two_terms
    (p : ℕ) [Fact p.Prime]
    (I : Finset (Fin 2)) (A ℓ : Fin 2 → ZMod p) :
    let M := I.image (fun i => -ℓ i)
    let a : ZMod p → ZMod p := fun z =>
      ∑ i ∈ I, if -ℓ i = z then A i else 0
    M.card ≤ 2 ∧
    ∀ x : ZMod p,
      (∏ i ∈ I,
        if x + ℓ i = 0 then (0 : ℂ) else
          ZMod.stdAddChar (A i / (x + ℓ i))) =
        maskedReciprocalLocal p M a x := by
  let M := I.image (fun i => -ℓ i)
  let a : ZMod p → ZMod p := fun z => ∑ i ∈ I, if -ℓ i = z then A i else 0
  refine ⟨(Finset.card_image_le.trans ?_), ?_⟩
  · simpa using Finset.card_le_univ I
  intro x
  by_cases hx : x ∈ M
  · obtain ⟨i, hi, hx'⟩ := Finset.mem_image.mp hx
    have hv : x + ℓ i = 0 := by rw [← hx', neg_add_cancel]
    rw [maskedReciprocalLocal, ite_eq_left hx]
    exact Finset.prod_eq_zero hi (by simp [hv])
  · have hb (i : Fin 2) (hi : i ∈ I) : x + ℓ i ≠ 0 := by
      intro hbad
      exact hx (Finset.mem_image.mpr ⟨i, hi, (eq_neg_of_add_eq_zero_left hbad).symm⟩)
    have heach : (∏ i ∈ I,
        if x + ℓ i = 0 then (0 : ℂ) else ZMod.stdAddChar (A i / (x + ℓ i))) =
        ∏ i ∈ I, ZMod.stdAddChar (A i / (x + ℓ i)) :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (hb i hi)
    have hsum : (∑ z ∈ M, a z / (x - z)) = ∑ i ∈ I, A i / (x + ℓ i) := by
      simp only [a, Finset.sum_div, ite_div, zero_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ hi)]
      simp
    have hp : ZMod.stdAddChar (∑ i ∈ I, A i / (x + ℓ i)) =
          ∏ i ∈ I, ZMod.stdAddChar (A i / (x + ℓ i)) :=
      map_sum (ZMod.stdAddChar (N := p)).toAddMonoidHom
        (fun i : Fin 2 => A i / (x + ℓ i)) I
    rw [heach, maskedReciprocalLocal, ite_eq_right hx, hsum, hp]

theorem maskedReciprocalLocal_inactive
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (hinactive : ∀ z ∈ M, a z = 0) :
    (∀ x : ZMod p,
      maskedReciprocalLocal p M a x =
        1 - ∑ z ∈ M, if x = z then (1 : ℂ) else 0) ∧
    (∀ ξ : ZMod p,
      ZMod.dft (maskedReciprocalLocal p M a) ξ =
        (if ξ = 0 then (p : ℂ) else 0) -
          ∑ z ∈ M, ZMod.stdAddChar (-(z * ξ))) ∧
    ((∑ x : ZMod p, maskedReciprocalLocal p M a x) =
      (p : ℂ) - (M.card : ℂ)) ∧
    (∀ ξ : ZMod p, ξ ≠ 0 →
      ‖ZMod.dft (maskedReciprocalLocal p M a) ξ‖ ≤
        (M.card : ℝ)) := by
  have hpind (x : ZMod p) : maskedReciprocalLocal p M a x =
      1 - ∑ z ∈ M, if x = z then (1 : ℂ) else 0 := by
    have hsum : (∑ z ∈ M, a z / (x - z)) = 0 :=
      Finset.sum_eq_zero fun z hz => by rw [hinactive z hz, zero_div]
    simp [maskedReciprocalLocal, hsum, sub_ite]
  have hdft (ξ : ZMod p) : ZMod.dft (maskedReciprocalLocal p M a) ξ =
      (if ξ = 0 then (p : ℂ) else 0) - ∑ z ∈ M, ZMod.stdAddChar (-(z * ξ)) := by
    rw [ZMod.dft_apply]
    simp only [hpind, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
    have horth : (∑ x : ZMod p, ZMod.stdAddChar (-(x * ξ))) =
        if ξ = 0 then (p : ℂ) else 0 := by
      simpa only [mul_neg, neg_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
        AddChar.sum_mulShift (-ξ) (ZMod.isPrimitive_stdAddChar p)
    have hswap : (∑ x : ZMod p, ZMod.stdAddChar (-(x * ξ)) *
          (∑ z ∈ M, if x = z then (1 : ℂ) else 0)) =
        ∑ z ∈ M, ZMod.stdAddChar (-(z * ξ)) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp
    rw [horth, hswap]
  refine ⟨hpind, hdft, ?_, ?_⟩
  · simpa [ZMod.dft_apply_zero] using hdft (0 : ZMod p)
  · intro ξ hξ
    rw [hdft ξ, ite_eq_right hξ, zero_sub, norm_neg]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [ZMod.stdAddChar_apply]

theorem maskedReciprocalLocal_singleton_mean
    (p : ℕ) [Fact p.Prime]
    (z : ZMod p) (a : ZMod p → ZMod p)
    (ha : a z ≠ 0) :
    (∑ x : ZMod p, maskedReciprocalLocal p {z} a x) = -1 := by
  let e : ZMod p ≃ ZMod p := ((Equiv.subRight z).trans (Equiv.inv (ZMod p))).trans
    (Equiv.mulLeft₀ (a z) ha)
  have he (x : ZMod p) : e x = a z / (x - z) := rfl
  have heq (x : ZMod p) : maskedReciprocalLocal p {z} a x =
        if e x = 0 then (0 : ℂ) else ZMod.stdAddChar (e x) := by
    simp [maskedReciprocalLocal, he, ha, sub_eq_zero]
  simp_rw [heq]
  rw [e.sum_comp (fun t : ZMod p => if t = 0 then 0 else ZMod.stdAddChar t)]
  have horth : (∑ t : ZMod p, ZMod.stdAddChar t) = 0 := by
    simpa using AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  calc
    _ = ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ZMod.stdAddChar t := by
      simp only [← Finset.filter_ne', Finset.sum_filter, ne_eq, ite_not]
    _ = -1 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), horth, AddChar.map_zero_eq_one,
        zero_sub]

theorem mem_translatedUnion
    {p : ℕ} [Fact p.Prime] (M : Finset (ZMod p)) (h x : ZMod p) :
    x ∈ M ∪ M.image (fun z => z - h) ↔ x ∈ M ∨ x + h ∈ M := by
  simp [Finset.mem_image, sub_eq_iff_eq_add]

theorem star_stdAddChar_zmod (p : ℕ) [Fact p.Prime] (s : ZMod p) :
    star (ZMod.stdAddChar s) = ZMod.stdAddChar (-s) := by
  rw [AddChar.map_neg_eq_inv,
    Complex.inv_eq_conj (by simp [ZMod.stdAddChar_apply]), starRingEnd_apply]

theorem maskedReciprocalLocal_translate
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (h : ZMod p) :
    let U := M ∪ M.image (fun z => z - h)
    let d : ZMod p → ZMod p := fun z =>
      (if z + h ∈ M then a (z + h) else 0) -
        (if z ∈ M then a z else 0)
    U.card ≤ 2 * M.card ∧
    ∀ x : ZMod p,
      maskedReciprocalLocal p M a (x + h) *
          star (maskedReciprocalLocal p M a x) =
        maskedReciprocalLocal p U d x := by
  intro U d
  let R := M.image (fun z => z - h)
  refine ⟨(Finset.card_union_le M R).trans ?_, ?_⟩
  · have him : R.card ≤ M.card := Finset.card_image_le
    omega
  intro x
  have hmem : x ∈ U ↔ x ∈ M ∨ x + h ∈ M := mem_translatedUnion M h x
  by_cases hx : x ∈ U
  · rcases hmem.mp hx with hxM | hxM <;> simp [maskedReciprocalLocal, hx, hxM]
  · obtain ⟨hxM, hxH⟩ := not_or.mp (hmem.not.mp hx)
    simp only [maskedReciprocalLocal, ite_eq_right hx, ite_eq_right hxM,
      ite_eq_right hxH, star_stdAddChar_zmod]
    rw [← (ZMod.stdAddChar (N := p)).map_add_eq_mul]
    congr 1
    have himg : (∑ z ∈ R, a (z + h) / (x - z)) = ∑ z ∈ M, a z / (x + h - z) := by
      rw [Finset.sum_image]
      · simp only [sub_add_cancel, sub_sub_eq_add_sub]
      · exact sub_left_injective.injOn
    have h1 : (∑ z ∈ U, (if z + h ∈ M then a (z + h) else 0) / (x - z)) =
        ∑ z ∈ R, a (z + h) / (x - z) := by
      simp only [ite_div, zero_div]
      rw [← Finset.sum_filter]
      congr 1
      ext z
      by_cases hz : z + h ∈ M <;>
        simp [U, R, Finset.mem_image, sub_eq_iff_eq_add, hz]
    have h2 : (∑ z ∈ U, (if z ∈ M then a z else 0) / (x - z)) =
        ∑ z ∈ M, a z / (x - z) := by
      simp only [ite_div, zero_div]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.subset_union_left]
    simp only [d, sub_div]
    rw [Finset.sum_sub_distrib, h1, h2, himg]
    simp only [sub_eq_add_neg]

theorem translatedReciprocalResidue_active
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (h : ZMod p)
    (hactive : ∃ z ∈ M, a z ≠ 0)
    (hsize : (M.filter (fun z => a z ≠ 0)).card < p)
    (hh : h ≠ 0) :
    let U := M ∪ M.image (fun z => z - h)
    let d : ZMod p → ZMod p := fun z =>
      (if z + h ∈ M then a (z + h) else 0) -
        (if z ∈ M then a z else 0)
    ∃ z ∈ U, d z ≠ 0 := by
  intro U d
  by_contra hd
  simp only [not_exists, not_and, not_not] at hd
  let a0 (x : ZMod p) := if x ∈ M then a x else 0
  have hper (x : ZMod p) : a0 (x + h) = a0 x := by
    rw [← sub_eq_zero]
    change d x = 0
    by_cases hx : x ∈ U
    · exact hd x hx
    · have hx' := not_or.mp ((mem_translatedUnion M h x).not.mp hx)
      simp [d, hx'.1, hx'.2]
  obtain ⟨j, hj, haj⟩ := hactive
  have hall (x : ZMod p) : x ∈ M ∧ a x ≠ 0 := by
    let k : ℕ := ((x - j) / h).val
    have himp : j + k • h = x := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hh]
      simp
    have hz : a0 x ≠ 0 := by
      rw [← himp, Function.Periodic.nsmul hper]
      simpa [a0, hj] using haj
    simpa only [a0, ite_ne_right_iff] using hz
  have huniv : M.filter (fun z => a z ≠ 0) = (Finset.univ : Finset (ZMod p)) := by
    ext x
    simpa using hall x
  simp [huniv] at hsize

theorem weighted_sum_sub_mean_le_dft
    (q : ℕ) [NeZero q]
    (w F : ZMod q → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ ξ : ZMod q, ξ ≠ 0 → ‖ZMod.dft F ξ‖ ≤ A) :
    let D : ℂ := (∑ x : ZMod q, w x * F x) -
      (∑ x : ZMod q, w x) * (∑ x : ZMod q, F x) / (q : ℂ)
    D = (q : ℂ)⁻¹ *
      ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ZMod.dft w ξ * ZMod.dft F (-ξ) ∧
    ‖D‖ ≤ A / (q : ℝ) *
      ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖ZMod.dft w ξ‖ := by
  intro D
  have hinv (x : ZMod q) : w x = (q : ℂ)⁻¹ * ∑ ξ : ZMod q,
      ZMod.stdAddChar (ξ * x) * ZMod.dft w ξ := by
    simpa only [LinearEquiv.symm_apply_apply, smul_eq_mul] using
      ZMod.invDFT_apply (ZMod.dft w) x
  have hpair (ξ : ZMod q) : ZMod.dft F (-ξ) = ∑ x : ZMod q,
      ZMod.stdAddChar (ξ * x) * F x := by
    simp [ZMod.dft_apply, mul_comm, smul_eq_mul]
  have hwhole : (∑ x : ZMod q, w x * F x) = (q : ℂ)⁻¹ *
      ∑ ξ : ZMod q, ZMod.dft w ξ * ZMod.dft F (-ξ) := by
    conv_lhs => enter [2, x]; rw [hinv x]
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hpair, Finset.mul_sum, mul_left_comm, mul_assoc]
  have hrep : D = (q : ℂ)⁻¹ *
      ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ZMod.dft w ξ * ZMod.dft F (-ξ) := by
    dsimp only [D]
    rw [hwhole, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
      neg_zero, ZMod.dft_apply_zero, ZMod.dft_apply_zero]
    rw [div_eq_mul_inv]
    ring
  refine ⟨hrep, ?_⟩
  rw [hrep]
  calc
    _ = (q : ℝ)⁻¹ * ‖∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ZMod.dft w ξ * ZMod.dft F (-ξ)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (q : ℝ)⁻¹ * (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖ZMod.dft w ξ‖ * A) := by
        gcongr
        apply norm_sum_le_of_le
        intro ξ hξ
        have hh : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
        rw [norm_mul, mul_comm]
        simpa only [mul_comm] using
          mul_le_mul (hF _ (neg_ne_zero.mpr hh)) (le_refl ‖ZMod.dft w ξ‖)
            (norm_nonneg _) hA
    _ = A / (q : ℝ) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft w ξ‖ := by
        rw [← Finset.sum_mul]
        ring

noncomputable def reciprocalUnitPhase
    (q : ℕ) [NeZero q] (c x : ZMod q) : ℂ := by
  classical
  exact if IsUnit x then ZMod.stdAddChar (c * x⁻¹) else 0

noncomputable def maskedReciprocalProduct
    (q : ℕ)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (x : ZMod q) : ℂ := by
  classical
  exact ∏ p : q.primeFactors,
    @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
      (M p) (a p) (x.val : ZMod p.1)

theorem zmod_castHom_apply_eq_natCast_val {p q : ℕ} [NeZero q] (hpq : p ∣ q) (x : ZMod q) :
    (ZMod.castHom hpq (ZMod p)) x = (x.val : ZMod p) :=
  ZMod.cast_eq_val x

theorem prod_primeFactors_subtype_eq_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (∏ p : q.primeFactors, p.1) = q :=
  (Finset.prod_coe_sort _ id).trans (Nat.prod_primeFactors_of_squarefree hq)

theorem stdAddChar_mul_cofactor {q p : ℕ} [NeZero q] [NeZero p]
    (hpq : p ∣ q) (k : ℕ) :
    ZMod.stdAddChar (((q / p) * k : ℕ) : ZMod q) =
      ZMod.stdAddChar (k : ZMod p) := by
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  rw [Nat.cast_mul, Nat.cast_div_charZero hpq]
  congr 1
  field_simp [NeZero.ne (q : ℂ)]

theorem isUnit_cofactor_of_squarefree {q p : ℕ} (hq : Squarefree q) (hpq : p ∈ q.primeFactors) :
    IsUnit ((q / p : ℕ) : ZMod p) := by
  apply (ZMod.isUnit_iff_coprime _ _).2
  apply Nat.coprime_of_squarefree_mul
  rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hpq)]

theorem prime_dvd_cofactor_of_ne {q p r : ℕ} (hpq : p ∈ q.primeFactors)
    (hrq : r ∈ q.primeFactors) (hne : p ≠ r) : r ∣ q / p := by
  apply Nat.dvd_div_of_mul_dvd
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpq)
    (Nat.prime_of_mem_primeFactors hrq)).mpr hne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hpq) (Nat.dvd_of_mem_primeFactors hrq)

theorem squarefree_proj_bijective
    (q : ℕ) [NeZero q] (hq : Squarefree q) :
    Function.Bijective (fun t : ZMod q => (fun i : q.primeFactors => (t.val : ZMod i.1))) := by
  have hprod : (∏ i : q.primeFactors, i.val) = q := prod_primeFactors_subtype_eq_of_squarefree hq
  let v (i : q.primeFactors) : ℕ := i.val
  have cop : Pairwise (fun i j : q.primeFactors => Nat.Coprime (v i) (v j)) := by
    intro i j hij
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (Subtype.val_injective.ne hij)
  let e : ZMod q ≃+* ((i : q.primeFactors) → ZMod (v i)) :=
    ((ZMod.ringEquivCongr hprod).symm).trans (ZMod.prodEquivPi v cop)
  have : NeZero (∏ i : q.primeFactors, v i) :=
    ⟨by simpa only [v, hprod] using (NeZero.ne q)⟩
  convert e.bijective using 1
  ext x i
  rw [RingEquiv.trans_apply, ZMod.prodEquivPi_apply, zmod_castHom_apply_eq_natCast_val,
    ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]

theorem squarefree_character (q : ℕ) [NeZero q] (hq : Squarefree q) (x : ZMod q) :
    ZMod.stdAddChar x = ∏ p : q.primeFactors,
      letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      ZMod.stdAddChar (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (x.val : ZMod p.1)) := by
  let v (i : q.primeFactors) : ℕ := i.val
  have (i : q.primeFactors) : Fact (v i).Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have repr : x = ∑ i : q.primeFactors,
        ((q / v i : ℕ) : ZMod q) *
          ((((q / v i : ℕ) : ZMod (v i))⁻¹ * (x.val : ZMod (v i))).val : ZMod q) := by
    apply (squarefree_proj_bijective q hq).1
    ext j
    dsimp only
    conv_rhs => rw [← zmod_castHom_apply_eq_natCast_val (Nat.dvd_of_mem_primeFactors j.property)]
    rw [map_sum]
    simp_rw [map_mul, map_natCast]
    rw [Finset.sum_eq_single j]
    · rw [ZMod.natCast_zmod_val]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ (isUnit_cofactor_of_squarefree hq j.property),
        one_mul]
    · intro i _ hij
      rw [((ZMod.natCast_eq_zero_iff (q / v i) (v j)).mpr
        (prime_dvd_cofactor_of_ne i.property j.property (Subtype.val_injective.ne hij))),
          zero_mul]
    · simp
  let y (i : q.primeFactors) : ZMod (v i) :=
      ((q / v i : ℕ) : ZMod (v i))⁻¹ * (x.val : ZMod (v i))
  let term (i : q.primeFactors) : ZMod q := ((q / v i : ℕ) : ZMod q) * (y i).val
  calc
    ZMod.stdAddChar x = ZMod.stdAddChar (∑ i : q.primeFactors, term i) :=
      congrArg ZMod.stdAddChar repr
    _ = ∏ i : q.primeFactors, ZMod.stdAddChar (term i) := by
      simpa only [toMul_sum, AddChar.toAddMonoidHom_apply, toMul_ofMul] using
        congrArg Additive.toMul
          (map_sum (ZMod.stdAddChar (N := q)).toAddMonoidHom term Finset.univ)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [term, ← Nat.cast_mul]
      rw [stdAddChar_mul_cofactor (Nat.dvd_of_mem_primeFactors i.property) ((y i).val),
        ZMod.natCast_zmod_val]

theorem squarefree_coordinate_sum (q : ℕ) [NeZero q] (hq : Squarefree q)
    [∀ p : q.primeFactors, NeZero p.1]
    (f : (p : q.primeFactors) → ZMod p.1 → ℂ) :
    (∑ x : ZMod q, ∏ i : q.primeFactors, f i (x.val : ZMod i.1)) =
      ∏ i : q.primeFactors, ∑ u : ZMod i.1, f i u := by
  rw [Fintype.prod_sum]
  exact (squarefree_proj_bijective q hq).sum_comp (fun z => ∏ i, f i (z i))

theorem squarefree_crt_character_dft_mean
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (F : (p : q.primeFactors) → ZMod p.1 → ℂ) :
    (∀ x : ZMod q,
      ZMod.stdAddChar x = ∏ p : q.primeFactors,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        ZMod.stdAddChar
          (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (x.val : ZMod p.1))) ∧
    (∀ ξ : ZMod q,
      ZMod.dft (fun x : ZMod q =>
        ∏ p : q.primeFactors, F p (x.val : ZMod p.1)) ξ =
          ∏ p : q.primeFactors,
            letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
            ZMod.dft (F p)
              (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1))) ∧
    ((∑ x : ZMod q, ∏ p : q.primeFactors, F p (x.val : ZMod p.1)) /
      (q : ℂ) = ∏ p : q.primeFactors,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        (∑ u : ZMod p.1, F p u) / (p.1 : ℂ)) := by
  have (i : q.primeFactors) : Fact (i.val).Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  refine ⟨squarefree_character q hq, ?_, ?_⟩
  · intro ξ
    have hfactor (x : ZMod q) : ZMod.stdAddChar (-(x * ξ)) *
          (∏ i : q.primeFactors, F i (x.val : ZMod i.1)) = ∏ i : q.primeFactors,
          ZMod.stdAddChar (-((x.val : ZMod i.1) * (((q / i.1 : ℕ) : ZMod i.1)⁻¹ *
            (ξ.val : ZMod i.1)))) * F i (x.val : ZMod i.1) := by
      rw [squarefree_character q hq (-(x * ξ)), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hpdiv := Nat.dvd_of_mem_primeFactors i.property
      let pi := ZMod.castHom hpdiv (ZMod i.1)
      rw [← zmod_castHom_apply_eq_natCast_val hpdiv (-(x * ξ)), map_neg pi, map_mul pi,
        zmod_castHom_apply_eq_natCast_val hpdiv, zmod_castHom_apply_eq_natCast_val hpdiv]
      congr 2
      ring
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul]
    simp_rw [hfactor]
    rw [squarefree_coordinate_sum q hq (fun i u =>
      ZMod.stdAddChar (-(u * (((q / i.1 : ℕ) : ZMod i.1)⁻¹ * (ξ.val : ZMod i.1)))) * F i u)]
    rfl
  · rw [squarefree_coordinate_sum q hq F, Finset.prod_div_distrib,
      ← Nat.cast_prod, prod_primeFactors_subtype_eq_of_squarefree hq]

theorem unit_iff_prime_samples (d : ℕ) [NeZero d] (y : ZMod d) :
    IsUnit y ↔ ∀ p : d.primeFactors, (y.val : ZMod p.1) ≠ 0 := by
  conv_lhs => rw [← y.natCast_zmod_val, ZMod.isUnit_iff_coprime]
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  simp only [not_forall, not_not, Subtype.exists,
    Nat.mem_primeFactors_of_ne_zero (NeZero.ne d), ZMod.natCast_eq_zero_iff,
    exists_prop, and_comm, and_left_comm, and_assoc]

theorem unit_phase_factors (d : ℕ) [NeZero d] (hd : Squarefree d)
    (c y : ZMod d) :
    reciprocalUnitPhase d c y = ∏ p : d.primeFactors,
      letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      let u : ZMod p.1 := (y.val : ZMod p.1)
      if u = 0 then (0 : ℂ) else
        ZMod.stdAddChar ((((d/p.1 : ℕ) : ZMod p.1)⁻¹ * (c.val : ZMod p.1)) / u) := by
  have (p : d.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  delta reciprocalUnitPhase
  by_cases hu : IsUnit y
  · simp only [ite_eq_left hu]
    rw [squarefree_character d hd (c * y⁻¹)]
    apply Finset.prod_congr rfl
    intro i _
    have hle := Nat.dvd_of_mem_primeFactors i.property
    let pi := ZMod.castHom hle (ZMod i.1)
    have hyproj : pi (y⁻¹) = (pi y)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ZMod.inv_mul_of_unit y hu, map_one]
    rw [ite_eq_right ((unit_iff_prime_samples d y).1 hu i),
      ← zmod_castHom_apply_eq_natCast_val hle (c * y⁻¹), map_mul pi, hyproj,
      zmod_castHom_apply_eq_natCast_val hle c, zmod_castHom_apply_eq_natCast_val hle y]
    congr 1
    rw [div_eq_mul_inv, mul_assoc]
  · rw [ite_eq_right hu]
    obtain ⟨t, ht⟩ : ∃ t : d.primeFactors, (y.val : ZMod t.1) = 0 := by
      simpa using (not_forall.mp ((unit_iff_prime_samples d y).not.mp hu))
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp only [ht, ite_true])).symm

theorem restrict_divisor_primes {α : Type*} [CommMonoid α]
    (q d : ℕ) [NeZero q] [NeZero d] (hdq : d ∣ q)
    (g : (i : q.primeFactors) → α) :
    (∏ i : q.primeFactors, if i.val ∣ d then g i else 1) =
      (∏ i : d.primeFactors, g ⟨i.1, Nat.primeFactors_mono hdq (NeZero.ne q) i.2⟩) := by
  rw [← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun (i : d.primeFactors) (_ : i ∈ Finset.univ) =>
    (⟨i.1, Nat.primeFactors_mono hdq (NeZero.ne q) i.2⟩ : q.primeFactors))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors i.2⟩
  · intro i hi j hj h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro i hi
    exact ⟨⟨i.val, (Nat.prime_of_mem_primeFactors i.2).mem_primeFactors'
      (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intros; rfl

theorem lifted_unit_phase (d q : ℕ) [NeZero d] [NeZero q]
    (hds : Squarefree d) (hdq : d ∣ q) (c y : ZMod d) :
    reciprocalUnitPhase d c y = ∏ p : q.primeFactors,
      if p.1 ∣ d then
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        if (y.val : ZMod p.1) = 0 then (0 : ℂ) else
          ZMod.stdAddChar ((((d/p.1 : ℕ) : ZMod p.1)⁻¹ * (c.val : ZMod p.1)) / (y.val : ZMod p.1))
      else (1 : ℂ) := by
  rw [unit_phase_factors d hds, restrict_divisor_primes q d hdq]

theorem reciprocalUnitPhase_pair_eq_maskedReciprocalProduct
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (d : Fin 2 → ℕ) (hd : ∀ i, d i ∣ q) (c ℓ : Fin 2 → ℤ) :
    let I : (p : q.primeFactors) → Finset (Fin 2) := fun p =>
      Finset.univ.filter (fun i => p.1 ∣ d i)
    let M : (p : q.primeFactors) → Finset (ZMod p.1) := fun p =>
      (I p).image (fun i => -(ℓ i : ZMod p.1))
    let a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1 := fun p z =>
      ∑ i ∈ I p, if -(ℓ i : ZMod p.1) = z then
        (c i : ZMod p.1) * (((d i / p.1 : ℕ) : ZMod p.1)⁻¹) else 0
    (∀ p : q.primeFactors, (M p).card ≤ 2) ∧
    (∀ x : ZMod q,
      (∏ i : Fin 2,
        letI : NeZero (d i) :=
          ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) (hd i)⟩
        reciprocalUnitPhase (d i) (c i : ZMod (d i))
          ((x.val : ZMod (d i)) + (ℓ i : ZMod (d i)))) =
        maskedReciprocalProduct q M a x) := by
  intro I M a
  have (i : Fin 2) : NeZero (d i) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) (hd i)⟩
  have (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  refine ⟨fun p => ?_, ?_⟩
  · simpa only [M] using (Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (by simp)))
  intro x
  delta maskedReciprocalProduct
  symm
  calc
    _ = ∏ p : q.primeFactors,
        ∏ i ∈ I p, if (x.val : ZMod p.1) + (ℓ i : ZMod p.1) = 0 then (0 : ℂ) else
          ZMod.stdAddChar (((c i : ZMod p.1) * (((d i / p.1 : ℕ) : ZMod p.1)⁻¹)) /
              ((x.val : ZMod p.1) + (ℓ i : ZMod p.1))) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact ((maskedReciprocalLocal_of_two_terms p.1 (I p)
        (fun i => (c i : ZMod p.1) * (((d i / p.1 : ℕ) : ZMod p.1)⁻¹))
        (fun i => (ℓ i : ZMod p.1))).2 (x.val : ZMod p.1)).symm
    _ = ∏ i : Fin 2,
      reciprocalUnitPhase (d i) (c i : ZMod (d i)) ((x.val : ZMod (d i)) + (ℓ i : ZMod (d i))) := by
      simp only [I, Finset.prod_filter]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i hi
      rw [lifted_unit_phase (d i) q (hq.squarefree_of_dvd (hd i)) (hd i)]
      apply Finset.prod_congr rfl
      intro p hp
      by_cases hpd : p.1 ∣ d i
      · rw [ite_eq_left hpd, ite_eq_left hpd]
        simp only [← zmod_castHom_apply_eq_natCast_val hpd, map_add, map_natCast, map_intCast]
        split_ifs with hz
        · rfl
        · congr 1
          ring
      · simp [hpd]

theorem local_mean_norm_le (p : ℕ) [Fact p.Prime]
    (S : Finset (ZMod p)) (a : ZMod p → ZMod p) :
    ‖(∑ x : ZMod p, maskedReciprocalLocal p S a x) / (p : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, div_le_one₀ (Nat.cast_pos.mpr (NeZero.pos p))]
  calc
    _ ≤ ∑ _ : ZMod p, (1 : ℝ) := norm_sum_le_of_le _ (by
      intro x _
      rw [norm_maskedReciprocalLocal]
      split_ifs <;> norm_num)
    _ = p := by simp [ZMod.card]

theorem maskedReciprocalProduct_exclusive_mean
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (E : Finset q.primeFactors) (z : (p : q.primeFactors) → ZMod p.1)
    (hE : ∀ p ∈ E, M p = {z p} ∧ a p (z p) ≠ 0) :
    ((∑ x : ZMod q, maskedReciprocalProduct q M a x) / (q : ℂ) =
      (∏ p ∈ E, -(p.1 : ℂ)⁻¹) *
        ∏ p ∈ (Finset.univ : Finset q.primeFactors) \ E,
          letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
          (∑ u : ZMod p.1, maskedReciprocalLocal p.1 (M p) (a p) u) /
            (p.1 : ℂ)) ∧
    (‖(∑ x : ZMod q, maskedReciprocalProduct q M a x) / (q : ℂ)‖ ≤
      ∏ p ∈ E, (p.1 : ℝ)⁻¹) := by
  have (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hmean := (squarefree_crt_character_dft_mean q hq
    (fun p => maskedReciprocalLocal p.1 (M p) (a p))).2.2
  have hspecial (p : q.primeFactors) (hp : p ∈ E) :
      (∑ x : ZMod p.1, maskedReciprocalLocal p.1 (M p) (a p) x) /
        (p.1 : ℂ) = -(p.1 : ℂ)⁻¹ := by
    have he := hE p hp
    rw [he.1, maskedReciprocalLocal_singleton_mean p.1 (z p) (a p) he.2]
    simp [div_eq_mul_inv]
  delta maskedReciprocalProduct
  constructor
  · rw [hmean, ← Finset.prod_sdiff (Finset.subset_univ E), mul_comm]
    congr 1
    exact Finset.prod_congr rfl hspecial
  · rw [hmean, norm_prod]
    calc
      _ ≤ ∏ p : q.primeFactors, if p ∈ E then (p.1 : ℝ)⁻¹ else 1 := by
        apply Finset.prod_le_prod₀ (by intros; positivity)
        intro p _
        split_ifs with h
        · rw [hspecial p h, norm_neg, norm_inv, Complex.norm_natCast]
        · exact local_mean_norm_le p.1 (M p) (a p)
      _ = ∏ p ∈ E, (p.1 : ℝ)⁻¹ := by
        rw [← Finset.prod_filter, Finset.filter_univ_mem]

theorem gcd_filter {k n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.filter (fun t => t ∣ k) = (Nat.gcd n k).primeFactors := by
  ext p
  simp [Nat.mem_primeFactors_of_ne_zero hn,
    Nat.mem_primeFactors_of_ne_zero (Nat.gcd_ne_zero_left hn), Nat.dvd_gcd_iff, and_assoc]

theorem inv_primes_not_dvd (u : ℕ) (hu : Squarefree u) (n : ℕ) :
    (∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ n), (p : ℝ)⁻¹) =
      (Nat.gcd n u : ℝ) / (u : ℝ) := by
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Finset.filter_not, gcd_filter hu.ne_zero,
    Nat.prod_primeFactors_sdiff_of_squarefree hu
      (Nat.primeFactors_mono (Nat.gcd_dvd_left u n) hu.ne_zero),
    Nat.prod_primeFactors_of_squarefree (hu.squarefree_of_dvd (Nat.gcd_dvd_left u n)),
    Nat.cast_div_charZero (Nat.gcd_dvd_left u n), inv_div, Nat.gcd_comm]

theorem diag_dft_local (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p) (ξ : ZMod p) :
    ZMod.dft (fun x => maskedReciprocalLocal p M a (x) * star (maskedReciprocalLocal p M a x)) ξ =
      (if ξ = 0 then (p : ℂ) else 0) - ∑ z ∈ M, ZMod.stdAddChar (-(z * ξ)) := by
  have hdiag : (fun x => maskedReciprocalLocal p M a x *
        star (maskedReciprocalLocal p M a x)) = maskedReciprocalLocal p M (fun _ => 0) := by
    funext x
    have ht := (maskedReciprocalLocal_translate p M a 0).2 x
    rw [add_zero] at ht
    convert ht using 1
    congr 1
    · simp only [sub_zero, Finset.image_id', Finset.union_self]
    · funext z
      simp only [add_zero, sub_self]
  rw [hdiag]
  exact (maskedReciprocalLocal_inactive p M (fun _ => 0) (by simp)).2.1 ξ

theorem cofactor_twist_zero (q : ℕ) (hq : Squarefree q) (p : q.primeFactors)
    (ξ : ZMod q) :
    let α : ZMod p.1 := ((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)
    α = 0 ↔ p.1 ∣ ξ.val := by
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  simpa only [mul_eq_zero, inv_eq_zero,
    or_iff_right (isUnit_cofactor_of_squarefree hq p.property).ne_zero] using
    (ZMod.natCast_eq_zero_iff ξ.val p.val)

theorem filtered_factor_prod {R : Type*} [CommMonoid R] (n : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → R) :
    (∏ j ∈ (Finset.univ : Finset n.primeFactors).filter (fun j => P j.1), f j.1) =
      ∏ p ∈ n.primeFactors.filter P, f p := by
  simpa only [Finset.prod_filter] using
    Finset.prod_coe_sort n.primeFactors (fun j => if P j then f j else 1)

theorem filter_dvd_gcd (n k : ℕ) (hn : Squarefree n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ∣ k), p) = Nat.gcd n k := by
  rw [gcd_filter hn.ne_zero]
  exact Nat.prod_primeFactors_of_squarefree
    (Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left n k) hn)

theorem maskedReciprocalProduct_inactive_expansion
    (q : ℕ)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (J : Finset q.primeFactors)
    (hM : ∀ p ∈ J, (M p).card ≤ 2)
    (hinactive : ∀ p ∈ J, ∀ z ∈ M p, a p z = 0) :
    (∀ x : ZMod q,
      maskedReciprocalProduct q M a x =
        (∏ p ∈ (Finset.univ : Finset q.primeFactors) \ J,
          @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
            (M p) (a p) (x.val : ZMod p.1)) *
          ∑ σ : ((p : J) → Option (M p.1)),
            ∏ p : J,
              match σ p with
              | none => (1 : ℂ)
              | some z => -(if (x.val : ZMod p.1.1) = z.1 then (1 : ℂ) else 0)) ∧
    (Fintype.card ((p : J) → Option (M p.1)) =
      ∏ p : J, (1 + (M p.1).card)) ∧
    (Fintype.card ((p : J) → Option (M p.1)) ≤ 3 ^ J.card) := by
  classical
  have (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  constructor
  · intro x
    delta maskedReciprocalProduct
    have hchoice := (Fintype.prod_sum (fun (p : J) (z : Option (M p.1)) =>
      match z with
      | none => (1 : ℂ)
      | some z' => -(if (x.val : ZMod p.1.1) = z'.1 then (1 : ℂ) else 0))).symm
    rw [hchoice, ← Finset.prod_sdiff (Finset.subset_univ J)]
    congr 1
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p hp
    rw [(maskedReciprocalLocal_inactive p.1.1 (M p.1) (a p.1)
      (hinactive _ p.property)).1 _]
    simp only [Fintype.sum_option, Finset.sum_neg_distrib,
      Finset.sum_coe_sort (M p.1) (fun z : ZMod p.1.1 =>
        if (x.val : ZMod p.1.1) = z then (1 : ℂ) else 0), sub_eq_add_neg]
  · constructor
    · simp only [Fintype.card_pi, Fintype.card_option, Fintype.card_coe, add_comm]
    · rw [Fintype.card_pi]
      calc
        _ ≤ ∏ p : J, (3 : ℕ) := by
          apply Finset.prod_le_prod
          intro p hp
          rw [Fintype.card_option, Fintype.card_coe]
          exact Nat.add_le_add_right (hM p.1 p.2) 1
        _ = 3 ^ J.card := by simp

open Classical in
theorem maskedReciprocalProduct_coprime_split
    (r s : ℕ) [NeZero r] [NeZero s] (hrs : Nat.Coprime r s)
    (M : (p : (r * s).primeFactors) → Finset (ZMod p.1))
    (a : (p : (r * s).primeFactors) → ZMod p.1 → ZMod p.1) :
    let ιr : r.primeFactors → (r * s).primeFactors := fun p =>
      ⟨p.1, Nat.primeFactors_mono (dvd_mul_right r s) (NeZero.ne (r * s)) p.2⟩
    let ιs : s.primeFactors → (r * s).primeFactors := fun p =>
      ⟨p.1, Nat.primeFactors_mono (dvd_mul_left s r) (NeZero.ne (r * s)) p.2⟩
    let Mr := fun p : r.primeFactors => M (ιr p)
    let aR := fun p : r.primeFactors => a (ιr p)
    let Ms := fun p : s.primeFactors => M (ιs p)
    let aS := fun p : s.primeFactors => a (ιs p)
    let R := fun n : ℤ => maskedReciprocalProduct r Mr aR (n : ZMod r)
    let S := fun n : ℤ => maskedReciprocalProduct s Ms aS (n : ZMod s)
    (∀ n : ℤ, maskedReciprocalProduct (r * s) M a (n : ZMod (r * s)) = R n * S n) ∧
      Function.Periodic R (r : ℤ) ∧ (∀ n, ‖R n‖ ≤ 1) ∧ (∀ n, ‖S n‖ ≤ 1) := by
  have hproj (q : ℕ) [NeZero q] (p : q.primeFactors) (n : ℤ) :
      ((n : ZMod q).val : ZMod p.1) = (n : ZMod p.1) := by
    simpa only [ZMod.cast_eq_val] using
      ZMod.cast_intCast (R := ZMod p.1) (Nat.dvd_of_mem_primeFactors p.2) n
  have hn (q : ℕ) [NeZero q]
      (B : (p : q.primeFactors) → Finset (ZMod p.1))
      (b : (p : q.primeFactors) → ZMod p.1 → ZMod p.1) (n : ℤ) :
      ‖maskedReciprocalProduct q B b (n : ZMod q)‖ ≤ 1 := by
    delta maskedReciprocalProduct
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · intro p hp
      exact norm_nonneg _
    · intro p hp
      rw [norm_maskedReciprocalLocal]
      split_ifs <;> norm_num
  dsimp only
  refine ⟨?_, ?_, hn r _ _, hn s _ _⟩
  · intro n
    delta maskedReciprocalProduct
    conv_lhs => enter [2, p]; rw [hproj]
    conv_rhs =>
      congr
      · enter [2, p]; rw [hproj]
      · enter [2, p]; rw [hproj]
    let g : (r * s).primeFactors → ℂ := fun p =>
      @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
        (M p) (a p) (n : ZMod p.1)
    rw [← restrict_divisor_primes (r * s) r (dvd_mul_right r s) g,
      ← restrict_divisor_primes (r * s) s (dvd_mul_left s r) g, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors p.2
    have hor := hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors p.2)
    have hnot : ¬ (p.1 ∣ r ∧ p.1 ∣ s) := fun h =>
      hprime.ne_one (Nat.eq_one_of_dvd_coprimes hrs h.1 h.2)
    rcases hor with hr | hs <;>
      simp_all only [and_true, true_and, ite_true, ite_false, mul_one, one_mul] <;> rfl
  · intro n
    dsimp only
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

theorem norm_le_four_mul_sqrt_of_sq_le
    (r s N L : ℝ) (hr : 0 ≤ r) (hN : 0 ≤ N) (hL : 1 ≤ L)
    (T : ℂ) (hbound : ‖T‖ ^ 2 ≤ 4 * N * r + 8 * L * N * Real.sqrt s) :
    ‖T‖ ≤ 4 * L * Real.sqrt N * (Real.sqrt r + Real.sqrt (Real.sqrt s)) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine le_of_sq_le_sq (hbound.trans ?_) (by positivity)
  calc
    _ = 4 * (N * r) + (8 * L) * (N * Real.sqrt s) := by ring
    _ ≤ (16 * L ^ 2) * (N * r) + (16 * L ^ 2) * (N * Real.sqrt s) := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (by positivity) <;>
        nlinarith only [hL, sq_nonneg (L - 1)]
    _ = 16 * L ^ 2 * N * (r + Real.sqrt s) := by ring
    _ ≤ 16 * L ^ 2 * N * (Real.sqrt r + Real.sqrt (Real.sqrt s)) ^ 2 := by
      gcongr
      nlinarith only [Real.sq_sqrt hr, Real.sq_sqrt (Real.sqrt_nonneg s),
        mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg (Real.sqrt s))]
    _ = (4 * L * Real.sqrt N * (Real.sqrt r + Real.sqrt (Real.sqrt s))) ^ 2 := by
      norm_num [mul_pow, Real.sq_sqrt hN]

theorem reciprocal_differencing_numeric
    (r s N K : ℕ) (hr : 0 < r) (hs : 0 < s) (hrN : r ≤ N) (hNs : N < s)
    (hK : K = N / r) (C τ ell : ℝ) (hC : 1 ≤ C) (hτ : 1 ≤ τ) (hell : 1 ≤ ell)
    (T : ℂ) (H : ℕ → ℝ)
    (hG : 2 * ∑ h ∈ Finset.Icc 1 (K - 1),
      (K - h : ℝ) * Real.sqrt (Nat.gcd s h : ℝ) ≤ 2 * (K : ℝ) ^ 2 * τ)
    (hCor : ∀ h ∈ Finset.Icc 1 (K - 1),
      H h ≤ 2 * (C * τ * ell) * Real.sqrt (s : ℝ) +
        C * (N : ℝ) * Real.sqrt (Nat.gcd s h : ℝ) / Real.sqrt (s : ℝ))
    (hvdc : ‖T‖ ^ 2 ≤ (((N + (K - 1) * r : ℕ) : ℝ) / (K : ℝ) ^ 2) *
      ((K : ℝ) * (N : ℝ) +
        2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) * H h)) :
    ‖T‖ ^ 2 ≤ 4 * (N : ℝ) * r + 8 * (C * τ * ell) * N * Real.sqrt (s : ℝ) ∧
    ‖T‖ ≤ 4 * (C * τ * ell) * Real.sqrt (N : ℝ) *
      (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) := by
  have hKpos : 0 < K := hK ▸ Nat.div_pos hrN hr
  have hKposR : 0 < (K : ℝ) := Nat.cast_pos.2 hKpos
  have hKR : (K : ℝ) * r ≤ N := by
    exact_mod_cast (hK ▸ Nat.div_mul_le_self N r)
  have hNKR : (N : ℝ) ≤ 2 * K * r := by
    have h := Nat.lt_mul_div_succ N hr
    rw [← hK] at h
    exact_mod_cast (show N ≤ 2 * K * r by nlinarith only [h, hKpos])
  have hC0 : 0 ≤ C := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hL := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hτ) hell
  have hL0 : 0 ≤ C * τ * ell := zero_le_one.trans hL
  have hweights : 2 * (∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ)) ≤ (K : ℝ) ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ K),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have hsum : (∑ h ∈ Finset.Ico 1 K, (h : ℝ)) =
        ∑ h ∈ Finset.range K, (h : ℝ) := by
      simpa using (Finset.sum_range_eq_add_Ico (fun h : ℕ => (h : ℝ)) hKpos).symm
    rw [hsum, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    have hsumR := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two K)
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at hsumR
    nlinarith only [hsumR, hKposR]
  have hsumCor : (2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) * H h) ≤
      4 * (C * τ * ell) * Real.sqrt (s : ℝ) * (K : ℝ) ^ 2 := by
    have hsum := Finset.sum_le_sum fun h hh =>
      mul_le_mul_of_nonneg_left (hCor h hh) (sub_nonneg.2
        (Nat.cast_le.2 ((Finset.mem_Icc.1 hh).2.trans (Nat.sub_le _ _))))
    simp_rw [mul_add, ← div_mul_eq_mul_div₀ (C * (N : ℝ)) _ (Real.sqrt (s : ℝ)),
      mul_left_comm _ (C * (N : ℝ) / Real.sqrt (s : ℝ)),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hmean : C * (N : ℝ) / Real.sqrt (s : ℝ) * τ ≤
        (C * τ * ell) * Real.sqrt (s : ℝ) := by
      calc
        _ = C * τ * ((N : ℝ) / Real.sqrt s) := by ring
        _ ≤ C * τ * ell * ((s : ℝ) / Real.sqrt s) :=
          mul_le_mul (le_mul_of_one_le_right (mul_nonneg hC0 hτ0) hell)
            (div_le_div_of_nonneg_right (Nat.cast_le.2 hNs.le) (Real.sqrt_nonneg _))
            (by positivity) hL0
        _ = _ := by rw [Real.div_sqrt]
    have hm := mul_le_mul_of_nonneg_left hG (show 0 ≤ C * (N : ℝ) / Real.sqrt (s : ℝ) by positivity)
    have hc := mul_le_mul_of_nonneg_left hweights
      (show 0 ≤ 2 * (C * τ * ell) * Real.sqrt (s : ℝ) by positivity)
    have hn := mul_le_mul_of_nonneg_right hmean (show 0 ≤ 2 * (K : ℝ) ^ 2 by positivity)
    nlinarith only [hsum, hm, hc, hn]
  have hsquare : ‖T‖ ^ 2 ≤
      4 * (N : ℝ) * r + 8 * (C * τ * ell) * N * Real.sqrt (s : ℝ) := by
    calc
      ‖T‖ ^ 2 ≤ (((N + (K - 1) * r : ℕ) : ℝ) / (K : ℝ) ^ 2) *
          ((K : ℝ) * N + 4 * (C * τ * ell) * Real.sqrt (s : ℝ) * (K : ℝ) ^ 2) :=
        hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsumCor _) (by positivity))
      _ ≤ (2 * (N : ℝ) / (K : ℝ) ^ 2) *
          ((K : ℝ) * N + 4 * (C * τ * ell) * Real.sqrt (s : ℝ) * (K : ℝ) ^ 2) := by
        gcongr
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K)]
        norm_num
        nlinarith only [hKR, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      _ = 2 * (N : ℝ) ^ 2 / K + 8 * (C * τ * ell) * N * Real.sqrt (s : ℝ) := by
        field_simp [ne_of_gt hKposR]
        ring
      _ ≤ 4 * (N : ℝ) * r + 8 * (C * τ * ell) * N * Real.sqrt (s : ℝ) := by
        gcongr
        apply (div_le_iff₀ hKposR).2
        nlinarith only [mul_le_mul_of_nonneg_left hNKR (Nat.cast_nonneg N)]
  exact ⟨hsquare, norm_le_four_mul_sqrt_of_sq_le r s N (C * τ * ell)
    (by positivity) (by positivity) hL T hsquare⟩

theorem rs_weighted_prefix_bound
    (N : ℕ) (f w : ℕ → ℂ) (B : ℝ)
    (hbound : ∀ m ≤ N, ‖∑ n ∈ Finset.range m, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, w n * f n‖ ≤
      (‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖) * B := by
  have hparts := Finset.sum_range_by_parts w f N
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  calc
    _ ≤ ‖w (N - 1) * (∑ n ∈ Finset.range N, f n)‖ +
        ‖∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) * (∑ n ∈ Finset.range (i + 1), f n)‖ := norm_sub_le _ _
    _ ≤ ‖w (N - 1)‖ * B +
        ∑ i ∈ Finset.range (N - 1), ‖w (i + 1) - w i‖ * B := by
      apply add_le_add
      · exact norm_mul_le_of_le le_rfl (hbound N le_rfl)
      · apply norm_sum_le_of_le
        intro i hi
        exact norm_mul_le_of_le le_rfl
          (hbound (i + 1) (by have := Finset.mem_range.mp hi; omega))
    _ = _ := by rw [← Finset.sum_mul, add_mul]

theorem finset_prime_residue_crt
    {ι : Type*} (P : ι → ℕ) (hP : ∀ i, Nat.Prime (P i))
    (hPinj : Function.Injective P) (S : Finset ι) (z : (i : ι) → ZMod (P i)) :
    let d := ∏ i ∈ S, P i
    0 < d ∧ ∃ b : ℕ, b < d ∧ ∀ x : ℤ,
      (∏ i ∈ S, if (x : ZMod (P i)) = z i then (1 : ℂ) else 0) =
        if Int.ModEq (d : ℤ) x (b : ℤ) then 1 else 0 := by
  dsimp only
  have hnz (i : ι) (_hi : i ∈ S) : P i ≠ 0 := (hP i).ne_zero
  have hpair : Set.Pairwise (S : Set ι) (fun i j => Nat.Coprime (P i) (P j)) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hP i) (hP j)).2 (hPinj.ne hij)
  let b := Nat.chineseRemainderOfFinset (fun i => (z i).val) P S hnz hpair
  refine ⟨Finset.prod_pos (fun i _ => (hP i).pos), b.val,
    Nat.chineseRemainderOfFinset_lt_prod (fun i => (z i).val) P hnz hpair, ?_⟩
  intro x
  have hb (i : ι) (hi : i ∈ S) : (b.val : ZMod (P i)) = z i := by
    let : NeZero (P i) := ⟨(hP i).ne_zero⟩
    rw [← ZMod.natCast_zmod_val (z i)]
    exact (ZMod.natCast_eq_natCast_iff b.val (z i).val (P i)).2 (b.property i hi)
  have hlocal : (∀ i ∈ S, (x : ZMod (P i)) = z i) ↔
      ∀ i ∈ S, Int.ModEq (P i : ℤ) x (b.val : ℤ) := by
    apply forall₂_congr
    intro i hi
    rw [← hb i hi]
    simpa only [Int.cast_natCast] using
      ZMod.intCast_eq_intCast_iff x (b.val : ℤ) (P i)
  have hprod :
      (∀ i ∈ S, Int.ModEq (P i : ℤ) x (b.val : ℤ)) ↔
        Int.ModEq ((∏ i ∈ S, P i : ℕ) : ℤ) x (b.val : ℤ) := by
    simp only [Int.modEq_iff_dvd, Nat.cast_prod]
    refine ⟨fun h => Finset.prod_dvd_of_coprime ?_ h,
      fun h i hi => (Finset.dvd_prod_of_mem _ hi).trans h⟩
    intro i hi j hj hij
    exact (hpair hi hj hij).isCoprime
  simp only [Finset.prod_boole, hlocal, hprod]

open Classical in
theorem finite_option_selection_coefficients
    {ι : Type*} [Fintype ι] (α : ι → Type*) (M : (i : ι) → Finset (α i)) (P : ι → ℕ) :
    let D : ((i : ι) → Option (M i)) → Finset ι :=
      fun σ => Finset.univ.filter (fun i => (σ i).isSome)
    ((∑ σ : ((i : ι) → Option (M i)),
        (-1 : ℂ) ^ (D σ).card / ((∏ i ∈ D σ, P i : ℕ) : ℂ)) =
      ∏ i : ι, (1 - ((M i).card : ℂ) / (P i : ℂ))) ∧
    (∀ (σ : (i : ι) → Option (M i)) (B : ι → ℂ),
      (∏ i : ι, match σ i with | none => (1 : ℂ) | some _ => -B i) =
        (-1 : ℂ) ^ (D σ).card * ∏ i ∈ D σ, B i) := by
  intro D
  have hsign (σ : (i : ι) → Option (M i)) (B : ι → ℂ) :
      (∏ i : ι, match σ i with | none => (1 : ℂ) | some _ => -B i) =
        (-1 : ℂ) ^ (D σ).card * ∏ i ∈ D σ, B i := by
    rw [← Finset.prod_neg B, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    cases σ i <;> simp
  refine ⟨?_, hsign⟩
  simp_rw [Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← hsign]
  refine (Fintype.prod_sum (fun (i : ι) (o : Option (M i)) =>
      match o with | none => (1 : ℂ) | some _ => -(P i : ℂ)⁻¹)).symm.trans ?_
  simp [Fintype.sum_option, sub_eq_add_neg]

open Classical in
theorem maskedReciprocalProduct_inactive_crt_expansion
    (q : ℕ) [NeZero q]
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (J : Finset q.primeFactors)
    (hM : ∀ p ∈ J, (M p).card ≤ 2)
    (hinactive : ∀ p ∈ J, ∀ z ∈ M p, a p z = 0) :
    let κ := (p : J) → Option (M p.1)
    let D : κ → Finset J := fun σ => Finset.univ.filter (fun p => (σ p).isSome)
    let d : κ → ℕ := fun σ => ∏ p ∈ D σ, p.1.1
    let ε : κ → ℂ := fun σ => (-1 : ℂ) ^ (D σ).card
    (∀ σ, d σ ∣ ∏ p : J, p.1.1) ∧
    ∃ b : κ → ℕ, (∀ σ, 0 < d σ ∧ b σ < d σ) ∧
      (∀ n : ℤ, maskedReciprocalProduct q M a (n : ZMod q) =
        (∏ p ∈ (Finset.univ : Finset q.primeFactors) \ J,
          @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
            (M p) (a p) (n : ZMod p.1)) *
        ∑ σ, ε σ * (if Int.ModEq (d σ : ℤ) n (b σ : ℤ) then 1 else 0)) ∧
      (∑ σ, ε σ / (d σ : ℂ)) =
        ∏ p : J, (1 - ((M p.1).card : ℂ) / (p.1.1 : ℂ)) ∧
      Fintype.card κ ≤ 3 ^ J.card := by
  intro κ D d ε
  let z : (σ : κ) → (p : J) → ZMod p.1.1 := fun σ p =>
    match σ p with | none => 0 | some z => z.1
  have hP (p : J) : Nat.Prime p.1.1 := Nat.prime_of_mem_primeFactors p.1.2
  have hPi : Function.Injective (fun p : J => p.1.1) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hcrt (σ : κ) := finset_prime_residue_crt
    (fun p : J => p.1.1) hP hPi (D σ) (z σ)
  choose b hb using fun σ : κ => (hcrt σ).2
  have hc := finite_option_selection_coefficients
    (fun p : J => ZMod p.1.1) (fun p : J => M p.1) (fun p : J => p.1.1)
  have hexp := maskedReciprocalProduct_inactive_expansion q M a J hM hinactive
  refine ⟨?_, b, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact Finset.prod_dvd_prod_of_subset (D σ) Finset.univ (fun p : J => p.1.1)
      (Finset.subset_univ _)
  · intro σ
    exact ⟨(hcrt σ).1, (hb σ).1⟩
  · intro n
    have he := hexp.1 (n : ZMod q)
    have hproj (p : q.primeFactors) :
        (((n : ZMod q).val : ℕ) : ZMod p.1) = (n : ZMod p.1) := by
      simpa only [ZMod.cast_eq_val] using
        ZMod.cast_intCast (R := ZMod p.1) (Nat.dvd_of_mem_primeFactors p.2) n
    simp_rw [hproj] at he
    rw [he]
    congr 1
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [← (hb σ).2 n]
    convert! hc.2 σ (fun p => if (n : ZMod p.1.1) = z σ p then 1 else 0) using 1
    apply Finset.prod_congr rfl
    intro p hp
    cases hsp : σ p <;> simp [hsp, z]
  · convert! hc.1
  · exact hexp.2.2

open Classical in
theorem maskedReciprocalLocal_affine_transport
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (A d : ZMod p) (hd : d ≠ 0) :
    let M' := M.image (fun z => (z - A) / d)
    let a' := fun y => a (A + d * y) / d
    M'.card = M.card ∧
      ((∃ z ∈ M', a' z ≠ 0) ↔ (∃ z ∈ M, a z ≠ 0)) ∧
      ∀ x : ZMod p, maskedReciprocalLocal p M a (A + d * x) =
        maskedReciprocalLocal p M' a' x := by
  have hinj : Function.Injective (fun z : ZMod p => (z - A) / d) :=
    fun _ _ h => sub_left_injective ((div_left_inj₀ hd).mp h)
  have hcancel (z : ZMod p) : A + d * ((z - A) / d) = z := by
    simp [mul_div_cancel₀ _ hd]
  have hmem (x : ZMod p) :
      x ∈ M.image (fun z => (z - A) / d) ↔ A + d * x ∈ M := by
    simp [Finset.mem_image, div_eq_iff hd, sub_eq_iff_eq_add, mul_comm, add_comm]
  dsimp only
  refine ⟨Finset.card_image_of_injective M hinj, ?_, ?_⟩
  · simp [hcancel, hd]
  · intro x
    simp only [maskedReciprocalLocal, ← hmem x]
    split_ifs
    · rfl
    · congr 1
      rw [Finset.sum_image hinj.injOn]
      apply Finset.sum_congr rfl
      intro z hz
      rw [hcancel]
      have hden : A + d * x - z = d * (x - (z - A) / d) := by
        linear_combination hcancel z
      rw [hden, div_mul_eq_div_div]

open Classical in
theorem maskedReciprocalProduct_affine_transport
    (t d : ℕ) [NeZero t] (hdt : Nat.Coprime d t)
    (M : (p : t.primeFactors) → Finset (ZMod p.1))
    (a : (p : t.primeFactors) → ZMod p.1 → ZMod p.1)
    (A : ℤ) :
    letI (p : t.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let M' : (p : t.primeFactors) → Finset (ZMod p.1) := fun p =>
      (M p).image (fun z => (z - (A : ZMod p.1)) / (d : ZMod p.1))
    let a' : (p : t.primeFactors) → ZMod p.1 → ZMod p.1 := fun p y =>
      a p ((A : ZMod p.1) + (d : ZMod p.1) * y) / (d : ZMod p.1)
    (∀ p : t.primeFactors, (M' p).card = (M p).card) ∧
    (∀ p : t.primeFactors,
      (∃ z ∈ M' p, a' p z ≠ 0) ↔ (∃ z ∈ M p, a p z ≠ 0)) ∧
    (∀ x : ZMod t,
      maskedReciprocalProduct t M a ((A : ZMod t) + (d : ZMod t) * x) =
        maskedReciprocalProduct t M' a' x) ∧
    ((∑ x : ZMod t, maskedReciprocalProduct t M' a' x) / (t : ℂ) =
      (∑ x : ZMod t, maskedReciprocalProduct t M a x) / (t : ℂ)) := by
  intro M' a'
  have (p : t.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hd (p : t.primeFactors) : (d : ZMod p.1) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime d p.1).mpr
      (hdt.of_dvd_right (Nat.dvd_of_mem_primeFactors p.2))).ne_zero
  have hlocal (p : t.primeFactors) :=
    maskedReciprocalLocal_affine_transport p.1 (M p) (a p) (A : ZMod p.1)
      (d : ZMod p.1) (hd p)
  refine ⟨fun p => (hlocal p).1, fun p => (hlocal p).2.1, ?_⟩
  have hphase (x : ZMod t) :
      maskedReciprocalProduct t M a ((A : ZMod t) + (d : ZMod t) * x) =
        maskedReciprocalProduct t M' a' x := by
    rw [maskedReciprocalProduct, maskedReciprocalProduct]
    apply Finset.prod_congr rfl
    intro p hp
    have hpq := Nat.dvd_of_mem_primeFactors p.2
    rw [← ZMod.cast_eq_val, ZMod.cast_add hpq, ZMod.cast_mul hpq,
      ZMod.cast_intCast hpq, ZMod.cast_natCast hpq, ZMod.cast_eq_val]
    exact (hlocal p).2.2 _
  refine ⟨hphase, ?_⟩
  have hb : Function.Bijective (fun x : ZMod t =>
      (A : ZMod t) + (d : ZMod t) * x) :=
    (Equiv.addLeft (A : ZMod t)).bijective.comp
      (IsUnit.isUnit_iff_mulLeft_bijective.mp ((ZMod.isUnit_iff_coprime d t).mpr hdt))
  congr 1
  simp_rw [← hphase]
  exact hb.sum_comp _

theorem integer_interval_modEq_reindex_count
    (A : ℤ) (N d : ℕ) (hd : 0 < d) (b : ℤ) :
    let l : ℤ := ⌈((A - b : ℤ) : ℚ) / (d : ℚ)⌉
    let u : ℤ := ⌈((A + (N : ℤ) - b : ℤ) : ℚ) / (d : ℚ)⌉
    let m : ℕ := (u - l).toNat
    let β : ℤ := b + (d : ℤ) * l
    (∀ f : ℤ → ℂ,
      (∑ n ∈ Finset.range N,
        if Int.ModEq (d : ℤ) (A + n) b then f (A + n) else 0) =
      ∑ j ∈ Finset.range m, f (β + (d : ℤ) * (j : ℤ))) ∧
    m ≤ N ∧ |(m : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  classical
  intro l u m β
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  let I : Finset ℤ := (Finset.Ico A (A + N)).filter (fun x => Int.ModEq (d : ℤ) x b)
  have hmap : I = ((Finset.Ico l u).map
      ⟨(· * (d : ℤ)), mul_left_injective₀ hdZ.ne'⟩).map
      ⟨(· + b), add_left_injective b⟩ := by
    dsimp [I, l, u]
    rw [Int.Ico_filter_modEq_eq, Int.Ico_filter_dvd_eq _ _ hdZ]
    simp
  have hlu : l ≤ u := by
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_right _ hdQ.le
    exact_mod_cast (show A - b ≤ A + (N : ℤ) - b by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro f
    calc
      (∑ n ∈ Finset.range N,
          if Int.ModEq (d : ℤ) (A + n) b then f (A + n) else 0) =
          ∑ x ∈ Finset.Ico A (A + N),
            if Int.ModEq (d : ℤ) x b then f x else 0 := by
        rw [Int.Ico_eq_finset_map, Finset.sum_map]
        simp
      _ = ∑ x ∈ I, f x := (Finset.sum_filter _ _).symm
      _ = ∑ z ∈ Finset.Ico l u, f (z * (d : ℤ) + b) := by
        rw [hmap, Finset.sum_map, Finset.sum_map]
        rfl
      _ = ∑ j ∈ Finset.range m, f (β + (d : ℤ) * (j : ℤ)) := by
        rw [Int.Ico_eq_finset_map, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
        dsimp [β]
        ring
  · calc
      m = I.card := by rw [hmap, Finset.card_map, Finset.card_map, Int.card_Ico]
      _ ≤ (Finset.Ico A (A + (N : ℤ))).card := Finset.card_filter_le _ _
      _ = N := by simp
  · have hmQ : (m : ℚ) = (u : ℚ) - (l : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hlu)
    have hl_le := Int.le_ceil (((A - b : ℤ) : ℚ) / (d : ℚ))
    have hl_lt := Int.ceil_lt_add_one (((A - b : ℤ) : ℚ) / (d : ℚ))
    have hu_le := Int.le_ceil (((A + (N : ℤ) - b : ℤ) : ℚ) / (d : ℚ))
    have hu_lt := Int.ceil_lt_add_one (((A + (N : ℤ) - b : ℤ) : ℚ) / (d : ℚ))
    have hquot : ((A + (N : ℤ) - b : ℤ) : ℚ) / (d : ℚ) -
        ((A - b : ℤ) : ℚ) / (d : ℚ) = (N : ℚ) / (d : ℚ) := by
      push_cast
      ring
    have herror : |(m : ℚ) - (N : ℚ) / (d : ℚ)| ≤ 1 := by
      rw [hmQ, abs_le]
      dsimp [l, u]
      constructor <;> linarith only [hl_le, hl_lt, hu_le, hu_lt, hquot]
    simpa using (Rat.cast_le (K := ℝ)).2 herror

open Classical in
theorem maskedReciprocalProduct_divisor_restriction
    (q d : ℕ) [NeZero q] [NeZero d] (hdq : d ∣ q) (hd : Squarefree d)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1) :
    let ι : d.primeFactors → q.primeFactors := fun p =>
      ⟨p.1, Nat.primeFactors_mono hdq (NeZero.ne q) p.2⟩
    let Md := fun p : d.primeFactors => M (ι p)
    let ad := fun p : d.primeFactors => a (ι p)
    (∀ n : ℤ, maskedReciprocalProduct d Md ad (n : ZMod d) =
      ∏ p : q.primeFactors, if p.1 ∣ d then
        @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
          (M p) (a p) (n : ZMod p.1)
        else 1) ∧
    ((∑ x : ZMod d, maskedReciprocalProduct d Md ad x) / (d : ℂ) =
      ∏ p : q.primeFactors, if p.1 ∣ d then
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        (∑ x : ZMod p.1, maskedReciprocalLocal p.1 (M p) (a p) x) / (p.1 : ℂ)
        else 1) := by
  intro ι Md ad
  constructor
  · intro n
    rw [restrict_divisor_primes q d hdq, maskedReciprocalProduct]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← ZMod.cast_eq_val, ZMod.cast_intCast (Nat.dvd_of_mem_primeFactors p.2)]
  · rw [restrict_divisor_primes q d hdq]
    exact (squarefree_crt_character_dft_mean d hd (fun p =>
      @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
        (Md p) (ad p))).2.2

open Classical in
theorem inactive_product_mean_split
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (J : Finset q.primeFactors)
    (hinactive : ∀ p ∈ J, ∀ z ∈ M p, a p z = 0) :
    (∑ x : ZMod q, maskedReciprocalProduct q M a x) / (q : ℂ) =
      (∏ p ∈ (Finset.univ : Finset q.primeFactors) \ J,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        (∑ x : ZMod p.1,
          @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
            (M p) (a p) x) / (p.1 : ℂ)) *
      ∏ p ∈ J, ((1 : ℂ) - ((M p).card : ℂ) / (p.1 : ℂ)) := by
  unfold maskedReciprocalProduct
  rw [(squarefree_crt_character_dft_mean q hq (fun p =>
    @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
      (M p) (a p))).2.2, ← Finset.prod_sdiff (Finset.subset_univ J)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  rw [(maskedReciprocalLocal_inactive p.1 (M p) (a p) (hinactive p hp)).2.2.1,
    sub_div, div_self]
  exact_mod_cast (NeZero.ne p.1)

theorem prime_subtype_product_spec (q : ℕ) (hq : Squarefree q)
    (S : Finset q.primeFactors) :
    let d : ℕ := ∏ p ∈ S, p.1
    d ≠ 0 ∧ d ∣ q ∧ d.primeFactors = S.image Subtype.val := by
  classical
  dsimp only
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p hp =>
    (Nat.prime_of_mem_primeFactors p.2).ne_zero), ?_, ?_⟩
  · exact (Finset.prod_dvd_prod_of_subset S Finset.univ (fun p => p.1)
      (Finset.subset_univ _)).trans (prod_primeFactors_subtype_eq_of_squarefree hq).dvd
  · rw [← Finset.prod_image (f := fun p : ℕ => p) Subtype.val_injective.injOn]
    apply Nat.primeFactors_prod
    simpa only [Finset.forall_mem_image] using
      fun (p : q.primeFactors) (_ : p ∈ S) => Nat.prime_of_mem_primeFactors p.2

theorem prime_subtype_partition (q : ℕ) (hq : Squarefree q)
    (J : Finset q.primeFactors) :
    let t : ℕ := ∏ p ∈ Finset.univ \ J, p.1
    let u : ℕ := ∏ p ∈ J, p.1
    t * u = q ∧ Nat.Coprime t u ∧
      t.primeFactors.card + u.primeFactors.card = q.primeFactors.card ∧
      u.primeFactors.card = J.card := by
  classical
  dsimp only
  have htu : (∏ p ∈ Finset.univ \ J, p.1) * (∏ p ∈ J, p.1) = q := by
    rw [Finset.prod_sdiff (Finset.subset_univ J)]
    exact prod_primeFactors_subtype_eq_of_squarefree hq
  have ht := prime_subtype_product_spec q hq (Finset.univ \ J)
  have hu := prime_subtype_product_spec q hq J
  have hcard (S : Finset q.primeFactors) : (S.image Subtype.val).card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  refine ⟨htu, Nat.coprime_of_squarefree_mul (htu.symm ▸ hq), ?_, ?_⟩
  · rw [ht.2.2, hu.2.2, hcard, hcard,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J),
      Finset.card_univ, Fintype.card_coe]
  · rw [hu.2.2, hcard]

theorem inactive_ambient_loss_bounds
    (q v R S r s N K j : ℕ) [NeZero q] [NeZero v] [NeZero R]
    (hvq : v ∣ q) (hω : v.primeFactors.card + j = q.primeFactors.card)
    (hK : K ≤ 3 ^ j) (hR : R ≤ r) (hS : S ≤ s) (hN : 0 < N) :
    let Hq : ℝ := 1 + Real.log (q : ℝ)
    let Hv : ℝ := 1 + Real.log (v : ℝ)
    let Cq : ℝ := (6 : ℝ) ^ q.primeFactors.card
    let Cv : ℝ := (6 : ℝ) ^ v.primeFactors.card
    let Lq : ℝ := (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * Hq
    let Lv : ℝ := (12 : ℝ) ^ v.primeFactors.card * (v.divisors.card : ℝ) * Hv
    ((K : ℝ) * (2 * Cv * Real.sqrt (v : ℝ) * Hv + 1) ≤
      3 * Cq * Real.sqrt (q : ℝ) * Hq) ∧
    ((K : ℝ) *
        (6 * Lv * Real.sqrt (N : ℝ) *
          (Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ))) + 1) ≤
      7 * Lq * Real.sqrt (N : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))) := by
  intro Hq Hv Cq Cv Lq Lv
  have hvqR : (v : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hvq
  have hHv1 : 1 ≤ Hv := le_add_of_nonneg_right (Real.log_natCast_nonneg v)
  have hHq0 : 0 ≤ Hq := by dsimp [Hq]; positivity
  have hHvq : Hv ≤ Hq :=
    (add_le_add_right) (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos v)) hvqR) 1
  have hdiv : (v.divisors.card : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hvq)
  have hdiv1 : (1 : ℝ) ≤ v.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne v)⟩
  have hpower (c : ℝ) (hc : 3 ≤ c) :
      (K : ℝ) * c ^ v.primeFactors.card ≤ c ^ q.primeFactors.card := by
    have hc0 : 0 ≤ c := by linarith only [hc]
    calc
      (K : ℝ) * c ^ v.primeFactors.card ≤
          (3 : ℝ) ^ j * c ^ v.primeFactors.card := by
        gcongr
        exact_mod_cast hK
      _ ≤ c ^ j * c ^ v.primeFactors.card := by gcongr
      _ = c ^ q.primeFactors.card := by rw [← hω, pow_add]; ring
  have hC : (K : ℝ) * Cv ≤ Cq := hpower 6 (by norm_num)
  have hL : (K : ℝ) * Lv ≤ Lq := by
    calc
      (K : ℝ) * Lv =
          ((K : ℝ) * (12 : ℝ) ^ v.primeFactors.card) * v.divisors.card * Hv := by
        dsimp [Lv]
        ring
      _ ≤ (12 : ℝ) ^ q.primeFactors.card * q.divisors.card * Hq := by
        gcongr
        exact hpower 12 (by norm_num)
      _ = Lq := rfl
  have hLv1 : 1 ≤ Lv :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hdiv1) hHv1
  have hbaseC : 1 ≤ Cv * Real.sqrt (v : ℝ) * Hv :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos v)))) hHv1
  have hroot1 : 1 ≤ Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ)) :=
    (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos R))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hbaseL : 1 ≤ Lv * Real.sqrt (N : ℝ) *
      (Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ))) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hLv1
        (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))) hroot1
  have hroots : Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ)) ≤
      Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)) :=
    (add_le_add) (Real.sqrt_le_sqrt (by exact_mod_cast hR))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hS)))
  constructor
  · calc
      (K : ℝ) * (2 * Cv * Real.sqrt (v : ℝ) * Hv + 1) ≤
          (K : ℝ) * (3 * (Cv * Real.sqrt (v : ℝ) * Hv)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hbaseC]) (by positivity)
      _ = 3 * ((K : ℝ) * Cv) * Real.sqrt (v : ℝ) * Hv := by ring
      _ ≤ 3 * Cq * Real.sqrt (q : ℝ) * Hq := by gcongr
  · calc
      (K : ℝ) * (6 * Lv * Real.sqrt (N : ℝ) *
          (Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ))) + 1) ≤
          (K : ℝ) * (7 * (Lv * Real.sqrt (N : ℝ) *
            (Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ))))) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hbaseL]) (by positivity)
      _ = 7 * ((K : ℝ) * Lv) * Real.sqrt (N : ℝ) *
          (Real.sqrt (R : ℝ) + Real.sqrt (Real.sqrt (S : ℝ))) := by ring
      _ ≤ 7 * Lq * Real.sqrt (N : ℝ) *
          (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) := by gcongr

theorem squarefree_lcm_pair {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
    Squarefree (Nat.lcm u v) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hu.ne_zero hv.ne_zero)
  intro p
  rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero, Finsupp.sup_apply]
  exact max_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)

theorem residual_exclusive_inv_product (d t m n k : ℕ)
    [NeZero d] [NeZero t] [NeZero m] [NeZero n]
    (hdt : Nat.Coprime d t) (hmq : m ∣ d * t) (hm : Squarefree m) :
    (∏ p : t.primeFactors,
      if p.1 ∣ m ∧ ¬p.1 ∣ n ∧ ¬p.1 ∣ k then (p.1 : ℝ)⁻¹ else 1) =
        (Nat.gcd k (m / Nat.gcd m n / Nat.gcd d (m / Nat.gcd m n)) : ℝ) /
        (m / Nat.gcd m n / Nat.gcd d (m / Nat.gcd m n) : ℕ) := by
  classical
  let e := m / Nat.gcd m n
  let u := e / Nat.gcd d e
  have heS : Squarefree e := hm.squarefree_of_dvd
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n))
  let _ : NeZero e := ⟨heS.ne_zero⟩
  have huS : Squarefree u := heS.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d e))
  let _ : NeZero u := ⟨huS.ne_zero⟩
  have huq : u ∣ d * t := ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d e)).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n))).trans hmq
  have hut : u ∣ t :=
    (show Nat.Coprime u d by
      simpa only [u, Nat.gcd_comm] using
        Nat.coprime_div_gcd_of_squarefree heS).dvd_of_dvd_mul_left huq
  have hchar (p : t.primeFactors) : p.1 ∣ u ↔ p.1 ∣ m ∧ ¬p.1 ∣ n := by
    have hp := Nat.prime_of_mem_primeFactors p.2
    have hpnd : ¬p.1 ∣ d := hp.coprime_iff_not_dvd.mp
      (hdt.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors p.2))
    calc
      p.1 ∣ u ↔ p.1 ∈ u.primeFactors := by
        simp only [Nat.mem_primeFactors_of_ne_zero (NeZero.ne u), hp, true_and]
      _ ↔ p.1 ∈ m.primeFactors ∧ p.1 ∉ n.primeFactors ∧ p.1 ∉ d.primeFactors := by
        rw [show u = e / e.gcd d by simp [u, Nat.gcd_comm],
          Nat.primeFactors_div_gcd heS (NeZero.ne d),
          Nat.primeFactors_div_gcd hm (NeZero.ne n)]
        simp only [Finset.mem_sdiff]
        tauto
      _ ↔ p.1 ∣ m ∧ ¬p.1 ∣ n := by
        simp only [Nat.mem_primeFactors_of_ne_zero (NeZero.ne m),
          Nat.mem_primeFactors_of_ne_zero (NeZero.ne n),
          Nat.mem_primeFactors_of_ne_zero (NeZero.ne d), hp, true_and, hpnd,
          not_false_eq_true, and_true]
  calc
    _ = ∏ p : t.primeFactors, if p.1 ∣ u then
        (if ¬p.1 ∣ k then (p.1 : ℝ)⁻¹ else 1) else 1 := by
      apply Finset.prod_congr rfl
      intro p hp
      simp only [hchar p, ← ite_and, and_assoc]
    _ = ∏ p : u.primeFactors, if ¬p.1 ∣ k then (p.1 : ℝ)⁻¹ else 1 :=
      restrict_divisor_primes t u hut _
    _ = (Nat.gcd k u : ℝ) / (u : ℝ) := by
      rw [Finset.prod_coe_sort u.primeFactors
        (fun p : ℕ => if ¬p ∣ k then (p : ℝ)⁻¹ else 1)]
      simpa only [Finset.prod_filter] using inv_primes_not_dvd u huS k
    _ = _ := rfl

theorem residual_pair_mean
    (q d t : ℕ) [NeZero q] [NeZero d] [NeZero t]
    (hmul : d * t = q) (hdt : Nat.Coprime d t) (hq : Squarefree q) (hhs : Squarefree t)
    (m : Fin 2 → ℕ) (hmi : ∀ i, m i ∣ q)
    (c ℓ : Fin 2 → ℤ) :
    let ι : t.primeFactors → q.primeFactors := fun p =>
      ⟨p.1, Nat.primeFactors_mono (hmul ▸ dvd_mul_left t d) (NeZero.ne q) p.2⟩
    let I : (p : q.primeFactors) → Finset (Fin 2) := fun p =>
      Finset.univ.filter (fun i => p.1 ∣ m i)
    let M : (p : q.primeFactors) → Finset (ZMod p.1) := fun p =>
      (I p).image (fun i => -(ℓ i : ZMod p.1))
    let a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1 := fun p z =>
      ∑ i ∈ I p, if -(ℓ i : ZMod p.1) = z then
        (c i : ZMod p.1) * (((m i / p.1 : ℕ) : ZMod p.1)⁻¹) else 0
    let Mt := fun p : t.primeFactors => M (ι p)
    let aT : (p : t.primeFactors) → ZMod p.1 → ZMod p.1 := fun p => a (ι p)
    let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
    let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
    ‖(∑ x : ZMod t, maskedReciprocalProduct t Mt aT x) / (t : ℂ)‖ ≤
      ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ) := by
  classical
  intro ι I M a Mt aT δ δ'
  have (p : t.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hm (i : Fin 2) : Squarefree (m i) := hq.squarefree_of_dvd (hmi i)
  have (i : Fin 2) : NeZero (m i) := ⟨(hm i).ne_zero⟩
  let U0 : Finset t.primeFactors := Finset.univ.filter
    (fun p => p.val ∣ m 0 ∧ ¬p.val ∣ m 1 ∧ ¬p.val ∣ (c 0).natAbs)
  let U1 : Finset t.primeFactors := Finset.univ.filter
    (fun p => p.val ∣ m 1 ∧ ¬p.val ∣ m 0 ∧ ¬p.val ∣ (c 1).natAbs)
  let E := U0 ∪ U1
  have hdis : Disjoint U0 U1 := by
    simp only [Finset.disjoint_left, U0, U1, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have honly (p : t.primeFactors) (i j : Fin 2)
      (hp : p.1 ∣ m i) (hn : ¬p.1 ∣ m j) (hnc : ¬p.1 ∣ (c i).natAbs) (hne : j ≠ i) :
      Mt p = {-(ℓ i : ZMod p.1)} ∧ aT p (-(ℓ i : ZMod p.1)) ≠ 0 := by
    have heq : I (ι p) = {i} := by
      change Finset.univ.filter (fun x : Fin 2 => p.1 ∣ m x) = {i}
      fin_cases i <;> fin_cases j <;>
        simp_all [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]
    have hc : (c i : ZMod p.1) ≠ 0 := fun hz => hnc (Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p.1).mp hz))
    have hw := inv_ne_zero (isUnit_cofactor_of_squarefree (hm i)
      ((Fact.out : Nat.Prime p.1).mem_primeFactors hp (hm i).ne_zero)).ne_zero
    refine ⟨by simp [Mt, M, heq], ?_⟩
    simp [aT, a, heq, ι, hc, hw]
  let z : (p : t.primeFactors) → ZMod p.1 :=
    fun p => if p ∈ U0 then -(ℓ 0 : ZMod p.1) else -(ℓ 1 : ZMod p.1)
  have hE (p : t.primeFactors) (hp : p ∈ E) : Mt p = {z p} ∧ aT p (z p) ≠ 0 := by
    by_cases hp0 : p ∈ U0
    · have hf := (Finset.mem_filter.mp hp0).2
      simpa only [z, hp0, ↓reduceIte] using honly p 0 1 hf.1 hf.2.1 hf.2.2 (by decide)
    · have hp1 : p ∈ U1 := (Finset.mem_union.mp hp).resolve_left hp0
      have hf := (Finset.mem_filter.mp hp1).2
      simpa only [z, hp0, ↓reduceIte] using honly p 1 0 hf.1 hf.2.1 hf.2.2 (by decide)
  calc
    _ ≤ ∏ p ∈ E, (p.1 : ℝ)⁻¹ :=
      (maskedReciprocalProduct_exclusive_mean t hhs Mt aT E z hE).2
    _ = _ := by
      rw [Finset.prod_union hdis]
      have hg (i j : Fin 2) :=
        residual_exclusive_inv_product d t (m i) (m j) (c i).natAbs
          hdt (hmul.symm ▸ hmi i) (hm i)
      dsimp only [δ', δ]
      rw [Fin.prod_univ_two]
      simp only [U0, U1, Finset.prod_filter, Nat.gcd_comm (m 1) (m 0), hg 0 1, hg 1 0]

theorem restrict_masked_constants
    (q d t : ℕ) [NeZero q] [NeZero t] (htq : t ∣ q) (hhs : Squarefree t)
    (hchoice : ∀ p : q.primeFactors, p.1 ∣ t ↔ ¬p.1 ∣ d)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1) (A u : ℤ) :
    let ι : t.primeFactors → q.primeFactors := fun p =>
      ⟨p.1, Nat.primeFactors_mono htq (NeZero.ne q) p.2⟩
    let Mt := fun p : t.primeFactors => M (ι p)
    let aT : (p : t.primeFactors) → ZMod p.1 → ZMod p.1 := fun p => a (ι p)
    let sign : ℂ := ∏ p : q.primeFactors, if p.1 ∣ d then
      @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (M p) (a p) (A : ZMod p.1)
      else 1
    maskedReciprocalProduct q M a ((A + (d : ℤ) * u : ℤ) : ZMod q) =
      sign * maskedReciprocalProduct t Mt aT ((A + (d : ℤ) * u : ℤ) : ZMod t) := by
  classical
  dsimp only
  rw [(maskedReciprocalProduct_divisor_restriction q t htq hhs M a).1
    (A + (d : ℤ) * u), maskedReciprocalProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← ZMod.cast_eq_val, ZMod.cast_intCast (Nat.dvd_of_mem_primeFactors p.2)]
  by_cases hpd : p.1 ∣ d
  · simp [hchoice p, hpd, Int.cast_add, Int.cast_mul,
      (ZMod.natCast_eq_zero_iff d p.1).2 hpd]
  · simp [hchoice p, hpd, Int.cast_add, Int.cast_mul]

theorem residual_to_ambient_losses (t q : ℕ) [NeZero t] [NeZero q] (htq : t ∣ q) :
    (1 + Real.log (t : ℝ) ≤ 1 + Real.log (q : ℝ)) ∧
    ((6 : ℝ) ^ t.primeFactors.card ≤ (6 : ℝ) ^ q.primeFactors.card) ∧
    ((12 : ℝ) ^ t.primeFactors.card * (t.divisors.card : ℝ) * (1 + Real.log (t : ℝ)) ≤
      (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hprime := Finset.card_le_card (Nat.primeFactors_mono htq (NeZero.ne q))
  have hdiv : (t.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) htq)
  have hlog : 1 + Real.log (t : ℝ) ≤ 1 + Real.log (q : ℝ) :=
    (add_le_add_right) (Real.log_le_log (by exact_mod_cast (NeZero.pos t))
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) htq)) 1
  refine ⟨hlog, ?_, ?_⟩ <;> gcongr <;> norm_num

end PrimeGap186
end

section
open Polynomial

universe u v w

namespace PrimeGap186

open IntermediateField

theorem trace_reciprocal_adjoin
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (hsep : IsSeparable K x) (z : K) (hz : x ≠ algebraMap K L z) :
    Algebra.trace K K⟮x⟯
        (1 / (AdjoinSimple.gen K x - algebraMap K K⟮x⟯ z)) =
      -((minpoly K x).derivative.eval z / (minpoly K x).eval z) := by
  classical
  let E := AlgebraicClosure K
  let P := minpoly K x
  let ι := algebraMap K E
  have hx := hsep.isIntegral
  let : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  let : Algebra.IsSeparable K K⟮x⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 hsep
  have hp : P.eval z ≠ 0 := fun h ↦ hz (minpoly.root hx h).symm
  have hpE : (P.map ι).eval (ι z) ≠ 0 := by
    simpa only [Polynomial.eval_map_apply, gap186MapNeZero] using hp
  have hlog := ((IsAlgClosed.splits (P.map ι)).eval_derivative_div_eval_of_ne_zero hpE).symm
  simp only [Polynomial.derivative_map, Polynomial.eval_map_apply, ← map_div₀] at hlog
  have hnodup : (P.aroots E).Nodup :=
    Polynomial.nodup_roots ((Polynomial.separable_map _).mpr hsep)
  apply ι.injective
  rw [trace_eq_sum_embeddings E, map_neg, ← hlog]
  trans ∑ y : {y // y ∈ P.aroots E}, -(1 / (ι z - (y : E)))
  · let e := IntermediateField.algHomAdjoinIntegralEquiv K (K := E) hx
    apply Fintype.sum_equiv e
    intro σ
    rw [map_div₀, map_one, map_sub, σ.commutes]
    change 1 / ((e σ : E) - ι z) = -(1 / (ι z - (e σ : E)))
    rw [← neg_sub (ι z) (e σ : E), div_neg]
  · rw [Finset.sum_mem_multiset (P.aroots E)
        (fun y ↦ -(1 / (ι z - (y : E))))
        (fun y ↦ -(1 / (ι z - y))) (fun _ ↦ rfl),
      Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup, Multiset.sum_map_neg]

theorem trace_reciprocal_phase_eq_minpoly_nsmul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (M : Finset K) (a : K → K) (b c : K) (x : L)
    (hsep : IsSeparable K x)
    (hgood : ∀ z ∈ M, x ≠ algebraMap K L z) :
    Algebra.trace K L
        (algebraMap K L b * x + algebraMap K L c +
          ∑ z ∈ M, algebraMap K L (a z) / (x - algebraMap K L z)) =
      (Module.finrank K L / (minpoly K x).natDegree) •
        (c * ((minpoly K x).natDegree : K) -
          b * (minpoly K x).nextCoeff -
          ∑ z ∈ M, a z *
            ((minpoly K x).derivative.eval z / (minpoly K x).eval z)) := by
  let y : K⟮x⟯ :=
    b • AdjoinSimple.gen K x + algebraMap K K⟮x⟯ c +
      ∑ z ∈ M, a z • (1 / (AdjoinSimple.gen K x - algebraMap K K⟮x⟯ z))
  have hpoint : algebraMap K⟮x⟯ L y =
      algebraMap K L b * x + algebraMap K L c +
        ∑ z ∈ M, algebraMap K L (a z) / (x - algebraMap K L z) := by
    simp [y, Algebra.smul_def, div_eq_mul_inv]
  have hsum := Finset.sum_congr (s₁ := M) rfl fun z hz ↦
    congrArg (a z * ·) (trace_reciprocal_adjoin x hsep z (hgood z hz))
  simp only [mul_neg, Finset.sum_neg_distrib] at hsum
  have hsimple : Algebra.trace K K⟮x⟯ y =
      c * ((minpoly K x).natDegree : K) - b * (minpoly K x).nextCoeff -
        ∑ z ∈ M, a z *
          ((minpoly K x).derivative.eval z / (minpoly K x).eval z) := by
    simp only [y, map_add, map_sum, map_smul, smul_eq_mul]
    rw [trace_adjoinSimpleGen hsep.isIntegral,
      Algebra.trace_algebraMap, IntermediateField.adjoin.finrank hsep.isIntegral,
      hsum, nsmul_eq_mul]
    ring
  rw [← hpoint, ← hsimple, ← IntermediateField.adjoin.finrank hsep.isIntegral,
    Module.finrank_div_finrank_cancel_left_of_nontrivial K K⟮x⟯ L,
    ← Algebra.trace_trace (S := K⟮x⟯), Algebra.trace_algebraMap, map_nsmul]

open scoped Classical in
theorem maskedReciprocalMonicWeight_minpoly_pow_eq_masked_trace
    {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (ψ : AddChar K ℂ) (M : Finset K) (a : K → K) (b c : K) (x : L) :
    maskedReciprocalMonicWeight ψ M a b c (minpoly K x) ^
        (Module.finrank K L / (minpoly K x).natDegree) =
      if ∃ z ∈ M, x = algebraMap K L z then 0 else
        ψ (Algebra.trace K L
          (algebraMap K L b * x + algebraMap K L c +
            ∑ z ∈ M, algebraMap K L (a z) / (x - algebraMap K L z))) := by
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have hbad : (∃ z ∈ M, (minpoly K x).eval z = 0) ↔
      ∃ z ∈ M, x = algebraMap K L z := by
    constructor
    · rintro ⟨z, hz, hp⟩
      exact ⟨z, hz, (minpoly.root hx hp).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by simp [minpoly.eq_X_sub_C]⟩
  unfold maskedReciprocalMonicWeight
  simp only [hbad]
  split_ifs with hb
  · obtain ⟨z, _, rfl⟩ := hb
    simp [minpoly.eq_X_sub_C, zero_pow (Module.finrank_pos.ne')]
  · rw [trace_reciprocal_phase_eq_minpoly_nsmul M a b c x
      (Algebra.IsSeparable.isSeparable K x) (fun z hz h ↦ hb ⟨z, hz, h⟩),
      AddChar.map_nsmul_eq_pow]

end PrimeGap186
end

section
open Polynomial

universe u v w

namespace PrimeGap186

open scoped Classical in
theorem masked_extensionTraceSum_eq_neg_reciprocalRootPowerSum
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p) (b c : ZMod p)
    (hactive : ∃ j ∈ M, a j ≠ 0) :
    let E := FiniteField.Extension (ZMod p) p n
    let L := maskedReciprocalEulerPolynomial p M a b c
    (∑ᶠ x : E,
      if ∃ z ∈ M, x = algebraMap (ZMod p) E z then 0 else
        ZMod.stdAddChar (Algebra.trace (ZMod p) E
          (algebraMap (ZMod p) E b * x + algebraMap (ZMod p) E c +
            ∑ z ∈ M, algebraMap (ZMod p) E (a z) /
              (x - algebraMap (ZMod p) E z)))) =
      -(L.reverse.roots.map (fun α => α ^ n)).sum := by
  classical
  intro E L
  let _ := Fintype.ofFinite E
  let I := {P : Polynomial (ZMod p) // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n}
  let _ : Finite I := finite_masked_index n
  let _ := Fintype.ofFinite I
  let s := L.reverse.roots
  have hn : n ≠ 0 := NeZero.ne n
  let d : I → ℕ := fun P => P.1.natDegree
  let w : I → ℂ := fun P => maskedReciprocalMonicWeight ZMod.stdAddChar M a b c P.1
  have hd : ∀ P, d P ≠ 0 := fun P => P.2.2.1.natDegree_pos.ne'
  let ser (P : I) : PowerSeries ℂ := PowerSeries.subst (PowerSeries.X ^ (d P))
    (PowerSeries.rescale (w P) (PowerSeries.mk 1))
  let F := ∏ P : I, ser P
  let B := ∑ P : I, PowerSeries.C (d P : ℂ) * (ser P - 1)
  let A := (s.map fun z : ℂ => (1 - PowerSeries.C z * PowerSeries.X)).prod
  let T := (s.map fun z : ℂ => PowerSeries.C (-z) * PowerSeries.X *
    PowerSeries.subst (PowerSeries.X ^ 1) (PowerSeries.rescale z (PowerSeries.mk 1))).sum
  have hF : PowerSeries.X * PowerSeries.derivative F = F * B :=
    X_mul_deriv_product d hd w
  obtain ⟨hA, hT0, hTn⟩ := root_log_derivative s
  have hB0 : PowerSeries.constantCoeff B = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [B, map_sum, PowerSeries.coeff_C_mul, map_sub]
    simp [ser, hd, PowerSeries.coeff_rescale, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hBn : PowerSeries.coeff n B = ∑ P : I,
      if d P ∣ n then (d P : ℂ) * w P ^ (n / d P) else 0 := by
    simp only [B, map_sum, PowerSeries.coeff_C_mul, map_sub]
    simp [ser, hd, hn, mul_ite, PowerSeries.coeff_rescale]
  obtain ⟨hL0, _, hLcoeff, hLprod, _⟩ := maskedReciprocalEulerPolynomial_spec p M a b c hactive
  have hLA : (L : PowerSeries ℂ) = A := by
    simpa [A, map_multiset_prod, Multiset.map_map, Function.comp_def] using
      congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ →+* PowerSeries ℂ) hLprod
  have heq (j : ℕ) (hj : j ≤ n) : PowerSeries.coeff j F = PowerSeries.coeff j A := by
    have hcoeff := coeff_finiteEuler_maskedReciprocalMonicWeight ZMod.stdAddChar M a b c n j hj
    change PowerSeries.coeff j (∏ᶠ P : I, _) = _ at hcoeff
    rw [finprod_eq_prod_of_fintype] at hcoeff
    rw [← hLA, Polynomial.coeff_coe]
    exact hcoeff.trans (hLcoeff j).symm
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    rw [heq 0 (Nat.zero_le n), ← hLA, Polynomial.coeff_coe]
    exact hL0
  have hcomp := (coeff_logderiv_of_coeff_eq hF hA hB0 hT0 hF0 heq (by rfl)).trans
    (hTn n hn)
  rw [hBn] at hcomp
  rw [finsum_eq_sum_of_fintype]
  have hfinrank : Module.finrank (ZMod p) E = n := by
    simpa using FiniteField.finrank_zmod_extension (ZMod p) p n
  have hclosed := sum_extension_monic_irred p n
    (fun P : Polynomial (ZMod p) =>
      maskedReciprocalMonicWeight ZMod.stdAddChar M a b c P ^ (n / P.natDegree))
  calc
    _ = ∑ x : E, maskedReciprocalMonicWeight ZMod.stdAddChar M a b c (minpoly (ZMod p) x) ^
        (n / (minpoly (ZMod p) x).natDegree) := by
          apply Finset.sum_congr rfl
          intro x hx
          symm
          simpa only [hfinrank] using
            maskedReciprocalMonicWeight_minpoly_pow_eq_masked_trace ZMod.stdAddChar M a b c x
    _ = ∑ P : I, if d P ∣ n then d P • (w P ^ (n / d P)) else 0 := by
      rw [Subsingleton.elim (FiniteField.instAlgebraExtension (ZMod p) p n)
        (FiniteField.instAlgebraZModExtension (ZMod p) p n)] at hclosed
      simpa only [E, d, w] using hclosed
    _ = -(s.map fun α : ℂ => α ^ n).sum := by
      simpa only [nsmul_eq_mul] using hcomp

open Classical in
theorem maskedReciprocalEulerPolynomial_roots_norm_le_sqrt
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p) (b c : ZMod p)
    (hactive : ∃ z ∈ M, a z ≠ 0)
    (hs : (M.filter (fun z => a z ≠ 0)).card +
      (if b = 0 then 0 else 1) < p) :
    ∀ α ∈ (maskedReciprocalEulerPolynomial p M a b c).reverse.roots,
      ‖α‖ ≤ Real.sqrt (p : ℝ) := by
  let S := M.filter (fun z => a z ≠ 0)
  let L := maskedReciprocalEulerPolynomial p M a b c
  obtain ⟨j, hj, haj⟩ := hactive
  let s := S.card + if b = 0 then 0 else 1
  let C₁ := p * (s * (p - 1) * p + 1) + (p + 1) * (s - 1) + 1 + (M \ S).card
  have hbound : ∀ m : ℕ, 3 ≤ m → ‖(L.reverse.roots.map fun α => α ^ (2 * m)).sum‖ ≤
      (C₁ : ℝ) * (p : ℝ) ^ m := by
    intro m hm
    let _ : NeZero (2 * m) := NeZero.of_pos (by omega)
    let F := FiniteField.Extension (ZMod p) p (2 * m)
    let _ := Fintype.ofFinite F
    have heven : Module.finrank (ZMod p) F = 2 * m := by
      simpa using FiniteField.finrank_zmod_extension (ZMod p) p (2 * m)
    have hR := (rational_even_extension_fiber_and_sum_bound p S M a j b c
      (by simp [S, hj, haj]) (fun z hz => (Finset.mem_filter.mp hz).2)
      (Finset.filter_subset _ _) (show s < p from hs) m hm F heven).2.2
    have hC := masked_extensionTraceSum_eq_neg_reciprocalRootPowerSum p (2 * m) M a b c ⟨j, hj, haj⟩
    dsimp only at hC
    rw [finsum_eq_sum_of_fintype] at hC
    have hsplit : (∑ x : F,
      if ∃ z ∈ M, x = algebraMap (ZMod p) F z then 0 else
        ZMod.stdAddChar (Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F b * x + algebraMap (ZMod p) F c +
            ∑ z ∈ M, algebraMap (ZMod p) F (a z) / (x - algebraMap (ZMod p) F z)))) =
      ∑ x ∈ (Finset.univ : Finset F).filter (fun x => ∀ z ∈ M, x ≠ algebraMap (ZMod p) F z),
        ZMod.stdAddChar (Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F b * x + algebraMap (ZMod p) F c +
            ∑ z ∈ S, algebraMap (ZMod p) F (a z) / (x - algebraMap (ZMod p) F z))) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      rw [sum_active_poles (algebraMap (ZMod p) F) M a x]
      by_cases he : ∃ z ∈ M, x = algebraMap (ZMod p) F z <;> simp_all [S]
    rw [hsplit] at hC
    simpa only [hC, norm_neg] using hR
  exact bounded_even_roots _ (by exact_mod_cast (Fact.out : Nat.Prime p).pos) 3 hbound

open Classical in
theorem masked_reciprocal_primeField_sum_norm_le
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p) (b c : ZMod p)
    (hactive : ∃ z ∈ M, a z ≠ 0) :
    let S := M.filter (fun z => a z ≠ 0)
    let δ : ℕ := if b = 0 then 0 else 1
    let T : ℂ := ∑ x : ZMod p,
      if x ∈ M then 0 else
        ZMod.stdAddChar (b * x + c + ∑ z ∈ M, a z / (x - z))
    ‖T‖ ≤ ((2 * S.card - 1 + δ : ℕ) : ℝ) * Real.sqrt (p : ℝ) +
      ((M \ S).card : ℝ) := by
  let S := M.filter (fun z => a z ≠ 0)
  let δ : ℕ := if b = 0 then 0 else 1
  let Q := 2 * S.card - 1 + δ
  let phase (x : ZMod p) := b * x + c + ∑ z ∈ S, a z / (x - z)
  let T : ℂ := ∑ x : ZMod p, if x ∈ M then 0 else ZMod.stdAddChar (phase x)
  obtain ⟨j, hjM, hj⟩ := hactive
  have hact : j ∈ S ∧ a j ≠ 0 := by simp [S, hjM, hj]
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hact.1⟩
  have hSM : S ⊆ M := Finset.filter_subset _ _
  have hactiveS : ∃ z ∈ S, a z ≠ 0 := ⟨j, hact⟩
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fact.out : Nat.Prime p).one_le)
  have hnorm (t : ZMod p) : ‖ZMod.stdAddChar t‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hphase (x : ZMod p) : b * x + c + ∑ z ∈ M, a z / (x - z) = phase x := by
    dsimp [phase]
    simpa using congrArg (b * x + c + ·) (sum_active_poles (RingHom.id (ZMod p)) M a x)
  change _ ≤ (Q : ℝ) * Real.sqrt (p : ℝ) + ((M \ S).card : ℝ)
  simp_rw [hphase]
  change ‖T‖ ≤ (Q : ℝ) * Real.sqrt (p : ℝ) + ((M \ S).card : ℝ)
  by_cases hs : S.card + δ < p
  swap
  · have hPQ : p ≤ Q := by
      have hbad : p ≤ S.card + δ := Nat.le_of_not_gt hs
      dsimp [Q]
      omega
    have ht : ‖T‖ ≤ (p : ℝ) := calc
      _ ≤ ∑ x : ZMod p, (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro x hx
        by_cases hxM : x ∈ M <;> simp [hxM, hnorm]
      _ = p := by simp [ZMod.card]
    have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    have hz : (0 : ℝ) ≤ ((M \ S).card : ℕ) := Nat.cast_nonneg _
    nlinarith [show (p : ℝ) ≤ (Q : ℝ) by exact_mod_cast hPQ,
      mul_le_mul_of_nonneg_left hsqrt hQ]
  let LS := maskedReciprocalEulerPolynomial p S a b c
  let roots := LS.reverse.roots
  have hSS : S.filter (fun z => a z ≠ 0) = S := by
    ext z
    simp [S]
  obtain ⟨_, hdegLS, _, _, hcard⟩ := maskedReciprocalEulerPolynomial_spec p S a b c hactiveS
  have hrootsCard : roots.card ≤ Q := by
    rw [hcard]
    dsimp only [δ, Q] at *
    omega
  have hrootsNorm (z : ℂ) (hz : z ∈ roots) : ‖z‖ ≤ Real.sqrt (p : ℝ) := by
    apply maskedReciprocalEulerPolynomial_roots_norm_le_sqrt p S a b c hactiveS
      (show (S.filter fun z => a z ≠ 0).card + (if b = 0 then 0 else 1) < p from by
        rw [hSS]
        exact hs) z hz
  let F := FiniteField.Extension (ZMod p) p 1
  let _ := Fintype.ofFinite F
  have hfinrank : Module.finrank (ZMod p) F = 1 := by
    simpa using FiniteField.finrank_zmod_extension (ZMod p) p 1
  let φ : ZMod p →+* F := algebraMap (ZMod p) F
  have hbij := Module.Free.bijective_algebraMap_of_finrank_eq_one hfinrank
  have hsum : (∑ x : ZMod p, if x ∈ S then 0 else ZMod.stdAddChar (phase x)) =
      -(roots.map fun z : ℂ => z ^ 1).sum := by
    have hext := masked_extensionTraceSum_eq_neg_reciprocalRootPowerSum p 1 S a b c hactiveS
    change (∑ᶠ x : F, if ∃ z ∈ S, x = φ z then 0 else
      ZMod.stdAddChar (Algebra.trace (ZMod p) F (φ b * x + φ c +
        ∑ z ∈ S, φ (a z) / (x - φ z)))) = -(roots.map (fun α : ℂ => α ^ 1)).sum at hext
    rw [finsum_eq_sum_of_fintype] at hext
    rw [← hext]
    apply Fintype.sum_bijective φ hbij
    · intro x
      have hxmask : (∃ z ∈ S, φ x = φ z) ↔ x ∈ S := by
        simp [φ.injective.eq_iff]
      have hxphase : (Algebra.trace (ZMod p) F) (φ b * φ x + φ c +
          ∑ z ∈ S, φ (a z) / (φ x - φ z)) = phase x := by
        have heq : φ b * φ x + φ c + (∑ z ∈ S, φ (a z) / (φ x - φ z)) = φ (phase x) := by
          simp [phase, map_sum, map_div₀]
        rw [heq, Algebra.trace_algebraMap, hfinrank, one_nsmul]
      by_cases hx : x ∈ S
      · simp [hxmask, hx]
      · simp [hxmask, hx, hxphase]
  have hactiveBound : ‖∑ x : ZMod p, if x ∈ S then 0 else ZMod.stdAddChar (phase x)‖ ≤
      (Q : ℝ) * Real.sqrt (p : ℝ) := calc
    _ = ‖roots.sum‖ := by rw [hsum, norm_neg]; simp
    _ ≤ (roots.map fun z => ‖z‖).sum := norm_multiset_sum_le roots
    _ ≤ (Q : ℝ) * Real.sqrt (p : ℝ) := by
      calc
        _ ≤ (roots.map fun z => ‖z‖).card • Real.sqrt (p : ℝ) := by
          apply Multiset.sum_le_card_nsmul
          intro x hx
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          exact hrootsNorm z hz
        _ = (roots.card : ℝ) * Real.sqrt (p : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ (Q : ℝ) * Real.sqrt (p : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrootsCard)
            (le_trans (by norm_num) hsqrt)
  let H : ZMod p → ℂ := fun x => ZMod.stdAddChar (phase x)
  let old := (Finset.univ : Finset (ZMod p)).filter (fun x => x ∉ S)
  let extra := M \ S
  have hex : extra ⊆ old := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
  have hset : old \ extra = (Finset.univ : Finset (ZMod p)).filter (fun x => x ∉ M) := by
    ext x
    simp only [old, extra, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : x ∈ M
    · by_cases hss : x ∈ S
      · simp [hm, hss]
      · simp [hm, hss]
    · have hn : x ∉ S := by intro ht; exact hm (hSM ht)
      simp [hm, hn]
  have heqM : T = (∑ x : ZMod p, if x ∈ S then 0 else H x) - ∑ z ∈ extra, H z := by
    dsimp only [T]
    have heq := Finset.sum_sdiff_eq_sub (f := H) hex
    rw [hset, Finset.sum_filter] at heq
    symm
    simpa [H, old, Finset.sum_filter] using heq.symm
  have hexbound : ‖∑ z ∈ extra, H z‖ ≤ ((M \ S).card : ℝ) := calc
    _ ≤ ∑ z ∈ extra, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro x hx
      exact (hnorm _).le
    _ = ((M \ S).card : ℝ) := by simp [extra]
  rw [heqM]
  calc
    _ ≤ ‖(∑ x : ZMod p, if x ∈ S then 0 else H x)‖ + ‖∑ z ∈ extra, H z‖ := norm_sub_le _ _
    _ ≤ (Q : ℝ) * Real.sqrt (p : ℝ) + ((M \ S).card : ℝ) := add_le_add hactiveBound hexbound

theorem norm_dft_maskedReciprocalLocal_le_three_card_mul_sqrt
    (p : ℕ) [Fact p.Prime] (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (hactive : ∃ z ∈ M, a z ≠ 0) (ξ : ZMod p) :
    ‖ZMod.dft (maskedReciprocalLocal p M a) ξ‖ ≤
      ((3 * M.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  classical
  have hdft : ZMod.dft (maskedReciprocalLocal p M a) ξ =
      ∑ x : ZMod p, if x ∈ M then (0 : ℂ) else
        ZMod.stdAddChar (-ξ * x + 0 + ∑ z ∈ M, a z / (x - z)) := by
    rw [ZMod.dft_apply]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hh : x ∈ M
    · simp [hh, maskedReciprocalLocal]
    · simp only [maskedReciprocalLocal, ite_eq_right hh]
      rw [smul_eq_mul, ← (ZMod.stdAddChar (N := p)).map_add_eq_mul]
      simp [mul_comm]
  let S := M.filter (fun z => a z ≠ 0)
  let δ : ℕ := if -ξ = 0 then 0 else 1
  have hSpos : 1 ≤ S.card :=
    Finset.card_pos.mpr (by obtain ⟨z, hz, haz⟩ := hactive; exact ⟨z, by simp [S, hz, haz]⟩)
  have hSle : S.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hδ : δ ≤ 1 := by dsimp [δ]; split_ifs <;> omega
  have hcoeff : 2 * S.card - 1 + δ ≤ 2 * M.card := by omega
  have hext : (M \ S).card ≤ M.card := Finset.card_le_card Finset.sdiff_subset
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fact.out : Nat.Prime p).one_le)
  rw [hdft]
  have hb := masked_reciprocal_primeField_sum_norm_le p M a (-ξ) 0 hactive
  change ‖(∑ x : ZMod p, if x ∈ M then (0 : ℂ) else
    ZMod.stdAddChar (-ξ * x + 0 + ∑ z ∈ M, a z / (x - z)))‖ ≤ _
  calc
    _ ≤ ((2 * S.card - 1 + δ : ℕ) : ℝ) * Real.sqrt (p : ℝ) + ((M \ S).card : ℝ) := hb
    _ ≤ ((3 * M.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
      have : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
      have hc : (0 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
      have hcast : ((2 * S.card - 1 + δ : ℕ) : ℝ) ≤ ((2 * M.card : ℕ) : ℝ) := by
        exact_mod_cast hcoeff
      have hcast' : (((M \ S).card : ℕ) : ℝ) ≤ (M.card : ℝ) := by
        exact_mod_cast hext
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast ⊢
      nlinarith

theorem maskedReciprocalLocal_dft_norm_le
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (hM : M.card ≤ 2)
    (hactive : ∃ z ∈ M, a z ≠ 0)
    (ξ : ZMod p) :
    ‖ZMod.dft (maskedReciprocalLocal p M a) ξ‖ ≤
      6 * Real.sqrt (p : ℝ) := by
  refine (norm_dft_maskedReciprocalLocal_le_three_card_mul_sqrt p M a hactive ξ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast (show 3 * M.card ≤ 6 by omega)

theorem maskedReciprocalLocal_correlation_dft
    (p : ℕ) [Fact p.Prime]
    (M : Finset (ZMod p)) (a : ZMod p → ZMod p)
    (hM : M.card ≤ 2)
    (hactive : ∃ z ∈ M, a z ≠ 0) :
    ∀ h ξ : ZMod p,
      let C : ZMod p → ℂ := fun x =>
        maskedReciprocalLocal p M a (x + h) *
          star (maskedReciprocalLocal p M a x)
      (h = 0 →
        ZMod.dft C ξ =
          (if ξ = 0 then (p : ℂ) else 0) -
            ∑ z ∈ M, ZMod.stdAddChar (-(z * ξ))) ∧
      (h ≠ 0 →
        ‖ZMod.dft C ξ‖ ≤ 12 * Real.sqrt (p : ℝ)) := by
  classical
  intro h ξ C
  have htriv : ‖ZMod.dft C ξ‖ ≤ (p : ℝ) := by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ x : ZMod p, (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro x _
        rw [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
        dsimp only [C]
        rw [norm_mul, norm_star]
        simp_rw [norm_maskedReciprocalLocal]
        split_ifs <;> norm_num
      _ = p := by simp [ZMod.card]
  constructor
  · intro h0
    subst h
    let zeroRes : ZMod p → ZMod p := 0
    have hdiag : C = maskedReciprocalLocal p M zeroRes := by
      funext x
      dsimp [C]
      simp only [add_zero]
      by_cases hm : x ∈ M
      · simp [maskedReciprocalLocal, hm]
      · simp only [maskedReciprocalLocal, ite_eq_right hm]
        change ZMod.stdAddChar _ * star (ZMod.stdAddChar _) = _
        rw [star_stdAddChar_zmod, ← (ZMod.stdAddChar (N := p)).map_add_eq_mul]
        simp [AddChar.map_zero_eq_one, zeroRes]
    rw [hdiag]
    exact (maskedReciprocalLocal_inactive p M zeroRes (by intro; simp [zeroRes])).2.1 ξ
  · intro hh
    by_cases htwo : p ≤ 2
    · have hp2 : p = 2 := by have hp0 := (Fact.out : Nat.Prime p).two_le; omega
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
        exact_mod_cast (Fact.out : Nat.Prime p).one_le)
      have hp2' : (p : ℝ) = 2 := by exact_mod_cast hp2
      exact htriv.trans (by linarith)
    · have hsize : (M.filter (fun z => a z ≠ 0)).card < p :=
        (Finset.card_filter_le M _).trans_lt (lt_of_le_of_lt hM (by omega))
      let U := M ∪ M.image (fun z => z - h)
      let d : ZMod p → ZMod p := fun z => (if z + h ∈ M then a (z + h) else 0) -
        (if z ∈ M then a z else 0)
      obtain ⟨hUle, hU⟩ := maskedReciprocalLocal_translate p M a h
      have hUactive : ∃ z ∈ U, d z ≠ 0 :=
        translatedReciprocalResidue_active p M a h hactive hsize hh
      have hfun : C = maskedReciprocalLocal p U d := funext hU
      rw [hfun]
      calc
        _ ≤ ((3 * U.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
          norm_dft_maskedReciprocalLocal_le_three_card_mul_sqrt p U d hUactive ξ
        _ ≤ 12 * Real.sqrt (p : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          have hcard : U.card ≤ 4 := by
            have hle : U.card ≤ 2 * M.card := hUle
            omega
          exact_mod_cast (show 3 * U.card ≤ 12 by omega)

theorem maskedReciprocalProduct_dft_norm_le
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : q.primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : q.primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (ξ : ZMod q) :
    ‖ZMod.dft (maskedReciprocalProduct q M a) ξ‖ ≤
      (6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) := by
  classical
  have (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have ht := (squarefree_crt_character_dft_mean q hq
    (fun p => maskedReciprocalLocal p.1 (M p) (a p))).2.1 ξ
  change ZMod.dft (maskedReciprocalProduct q M a) ξ = _ at ht
  rw [ht, norm_prod]
  calc
    _ ≤ ∏ p : q.primeFactors, (6 * Real.sqrt (p.1 : ℝ)) := by
      apply Finset.prod_le_prod₀ (by intro i hi; exact norm_nonneg _)
      intro p hp
      apply maskedReciprocalLocal_dft_norm_le p.1 (M p) (a p) (hM p) (hactive p)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp only [Finset.card_univ, Fintype.card_coe]
      have hs : (∏ p : q.primeFactors, Real.sqrt (p.1 : ℝ)) = Real.sqrt (q : ℝ) := by
        rw [← Real.sqrt_prod _ (by intro i hi; positivity)]
        have hh : (∏ p : q.primeFactors, (p.1 : ℝ)) = (q : ℝ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast prod_primeFactors_subtype_eq_of_squarefree hq
        rw [hh]
      rw [hs]

theorem maskedReciprocalProduct_correlation_dft_norm_le
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : q.primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : q.primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (h : ZMod q) :
    let g : ℕ := Nat.gcd q h.val
    let C : ZMod q → ℂ := fun x =>
      maskedReciprocalProduct q M a (x + h) *
        star (maskedReciprocalProduct q M a x)
    ((∏ p ∈ q.primeFactors.filter (fun p => p ∣ h.val), p) = g) ∧
    (∀ ξ : ZMod q,
      (∏ p ∈ q.primeFactors.filter (fun p => p ∣ h.val ∧ p ∣ ξ.val), p) =
        Nat.gcd g ξ.val) ∧
    (∀ ξ : ZMod q,
      ‖ZMod.dft C ξ‖ ≤ (12 : ℝ) ^ q.primeFactors.card *
        Real.sqrt ((q / g : ℕ) : ℝ) * (Nat.gcd g ξ.val : ℝ)) ∧
    (∀ ξ : ZMod q,
      ‖ZMod.dft C ξ‖ ≤ (12 : ℝ) ^ q.primeFactors.card *
        Real.sqrt (q : ℝ) * Real.sqrt (g : ℝ)) := by
  classical
  let g := Nat.gcd q h.val
  let C : ZMod q → ℂ := fun x => maskedReciprocalProduct q M a (x + h) *
        star (maskedReciprocalProduct q M a x)
  have hs (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hg : g ∣ q := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := (Nat.gcd_ne_zero_left (NeZero.ne q)).bot_lt
  have hsq : Squarefree g := Squarefree.squarefree_of_dvd hg hq
  have hprod : (∏ p ∈ q.primeFactors.filter (fun p => p ∣ h.val), p) = g :=
    filter_dvd_gcd q h.val hq
  have hfilt : q.primeFactors.filter (fun p => p ∣ h.val) = g.primeFactors := by
    simpa [g] using gcd_filter (k := h.val) (NeZero.ne q)
  have hpξ (ξ : ZMod q) : (∏ p ∈ q.primeFactors.filter (fun p => p ∣ h.val ∧ p ∣ ξ.val), p) =
        Nat.gcd g ξ.val := by
    rw [← Finset.filter_filter, hfilt]
    exact filter_dvd_gcd g ξ.val hsq
  have hb (ξ : ZMod q) : ‖ZMod.dft C ξ‖ ≤
       (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ) * (Nat.gcd g ξ.val : ℝ) := by
    have (p : q.primeFactors) : Fact p.1.Prime := hs p
    have hident : ZMod.dft C ξ = ∏ p : q.primeFactors,
      ZMod.dft (fun u : ZMod p.1 => maskedReciprocalLocal p.1 (M p) (a p)
          (u + (h.val : ZMod p.1)) * star (maskedReciprocalLocal p.1 (M p) (a p) u))
        (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)) := by
      have ht := (squarefree_crt_character_dft_mean q hq (fun p u =>
        maskedReciprocalLocal p.1 (M p) (a p) (u + (h.val : ZMod p.1)) *
          star (maskedReciprocalLocal p.1 (M p) (a p) u))).2.1 ξ
      have heq : C = (fun x : ZMod q => ∏ p : q.primeFactors,
          maskedReciprocalLocal p.1 (M p) (a p) ((x.val : ZMod p.1) + (h.val : ZMod p.1)) *
            star (maskedReciprocalLocal p.1 (M p) (a p) (x.val : ZMod p.1))) := by
        funext x
        dsimp [C, maskedReciprocalProduct]
        simp only [map_prod]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have hdv := Nat.dvd_of_mem_primeFactors i.property
        congr 2
        rw [← zmod_castHom_apply_eq_natCast_val hdv, map_add,
          zmod_castHom_apply_eq_natCast_val hdv, zmod_castHom_apply_eq_natCast_val hdv]
      rw [heq]
      exact ht
    rw [hident, norm_prod]
    have hoff (p : q.primeFactors) (hph : ¬p.1 ∣ h.val) :
        ‖ZMod.dft (fun u : ZMod p.1 => maskedReciprocalLocal p.1 (M p) (a p)
          (u + (h.val : ZMod p.1)) * star (maskedReciprocalLocal p.1 (M p) (a p) u))
            (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1))‖ ≤ 12 * Real.sqrt (p.1 : ℝ) := by
      have hhph : (h.val : ZMod p.1) ≠ 0 := (ZMod.natCast_eq_zero_iff h.val p.1).not.mpr hph
      exact (maskedReciprocalLocal_correlation_dft p.1 (M p) (a p) (hM p) (hactive p)
        (h.val : ZMod p.1) (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1))).2 hhph
    have hon (p : q.primeFactors) (hph : p.1 ∣ h.val) :
        ‖ZMod.dft (fun u : ZMod p.1 => maskedReciprocalLocal p.1 (M p) (a p)
          (u + (h.val : ZMod p.1)) * star (maskedReciprocalLocal p.1 (M p) (a p) u))
            (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1))‖ ≤
           12 * (if p.1 ∣ ξ.val then (p.1 : ℝ) else 1) := by
      have hhph : (h.val : ZMod p.1) = 0 := (ZMod.natCast_eq_zero_iff h.val p.1).mpr hph
      simp only [hhph, add_zero]
      rw [diag_dft_local]
      by_cases hpη : ((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1) = 0
      · have hpq : p.1 ∣ ξ.val := ((cofactor_twist_zero q hq p ξ).mp hpη)
        rw [ite_eq_left hpη, ite_eq_left hpq]
        calc
          _ ≤ ‖(p.1 : ℂ)‖ + ‖(∑ z ∈ M p, ZMod.stdAddChar
            (-(z * (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)))))‖ := norm_sub_le _ _
          _ ≤ (p.1 : ℝ) + (M p).card := by
            rw [Complex.norm_natCast]
            have hz : ‖(∑ z ∈ M p, ZMod.stdAddChar
            (-(z * (((q / p.1 : ℕ) : ZMod p.1)⁻¹ * (ξ.val : ZMod p.1)))))‖ ≤ (M p).card :=
              (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply])
            exact add_le_add (le_refl _) hz
          _ ≤ 12 * (p.1 : ℝ) := by
            have hMs := hM p
            exact_mod_cast (show p.1 + (M p).card ≤ 12 * p.1 by
              have ht0 := (Fact.out : Nat.Prime p.1).two_le
              omega)
      · have hpq : ¬p.1 ∣ ξ.val := (cofactor_twist_zero q hq p ξ).not.mp hpη
        rw [ite_eq_right hpη, ite_eq_right hpq, zero_sub, norm_neg]
        calc
          _ ≤ ((M p).card : ℝ) := (norm_sum_le _ _).trans (by
            simp [ZMod.stdAddChar_apply])
          _ ≤ 12 * (1 : ℝ) := by
            have hMs := hM p
            exact_mod_cast (show (M p).card ≤ 12 by omega)
    calc
      _ ≤ ∏ t : q.primeFactors, (12 : ℝ) *
          (if t.1 ∣ h.val then (if t.1 ∣ ξ.val then (t.1 : ℝ) else 1)
             else Real.sqrt (t.1 : ℝ)) := by
        apply Finset.prod_le_prod₀ (by intros; exact norm_nonneg _)
        intro j hj
        by_cases hph : j.1 ∣ h.val <;> simp only [hph, ite_true, ite_false]
        · exact hon j hph
        · exact hoff j hph
      _ = (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ) * (Nat.gcd g ξ.val : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        simp only [Finset.card_univ, Fintype.card_coe]
        rw [Finset.prod_ite]
        rw [← Finset.prod_filter]
        have hs1 := hpξ ξ
        have htprod : (∏ i ∈ (Finset.univ : Finset q.primeFactors).filter
             (fun i : q.primeFactors => i.val ∣ h.val ∧ i.val ∣ ξ.val), (i.val : ℝ)) =
            Nat.gcd g ξ.val := by
          have hh' : (∏ i ∈ (Finset.univ : Finset q.primeFactors).filter
             (fun i : q.primeFactors => i.val ∣ h.val ∧ i.val ∣ ξ.val), i.val) =
              Nat.gcd g ξ.val :=
            (filtered_factor_prod q (fun s : ℕ => s ∣ h.val ∧ s ∣ ξ.val) id).trans hs1
          exact_mod_cast hh'
        have haS := Nat.prod_primeFactors_sdiff_of_squarefree hq
          (show q.primeFactors.filter (fun p => p ∣ h.val) ⊆ q.primeFactors from
            Finset.filter_subset _ _)
        have haSs : (∏ i ∈ (Finset.univ : Finset q.primeFactors).filter
             (fun i : q.primeFactors => ¬ i.val ∣ h.val), Real.sqrt (i.val : ℝ)) =
              Real.sqrt ((q / g : ℕ) : ℝ) := by
          rw [← Real.sqrt_prod _ (by intro i hi; exact Nat.cast_nonneg i.1)]
          have hraw : (∏ i ∈ (Finset.univ : Finset q.primeFactors).filter
             (fun i : q.primeFactors => ¬ i.val ∣ h.val), i.val) = q / g := by
            rw [show (∏ i ∈ (Finset.univ : Finset q.primeFactors).filter
                (fun i : q.primeFactors => ¬ i.val ∣ h.val), i.val) = _ from
                filtered_factor_prod q (fun t : ℕ => ¬ t ∣ h.val) (fun t => t)]
            rw [Finset.filter_not, haS, hprod]
          have hreal : (∏ i ∈ (Finset.univ : Finset q.primeFactors).filter
             (fun i : q.primeFactors => ¬ i.val ∣ h.val), (i.val : ℝ)) = (q / g : ℕ) := by
            exact_mod_cast hraw
          rw [hreal]
        rw [Finset.filter_filter]
        rw [haSs, htprod]
        ring
  refine ⟨hprod, hpξ, hb, ?_⟩
  intro ξ
  calc
    _ ≤ (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ) * (Nat.gcd g ξ.val : ℝ) := hb ξ
    _ ≤ (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ) * (g : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (Nat.gcd_le_left _ hg0)
    _ = _ := by
      have hp : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
      have ha : (0 : ℝ) ≤ ((q / g : ℕ) : ℝ) := Nat.cast_nonneg _
      nth_rw 1 [← Real.mul_self_sqrt hp]
      rw [mul_assoc ((12 : ℝ) ^ q.primeFactors.card),
        ← mul_assoc (Real.sqrt ((q / g : ℕ) : ℝ)), ← Real.sqrt_mul ha]
      rw [← Nat.cast_mul, Nat.div_mul_cancel hg]
      simp only [g, mul_assoc]

theorem maskedReciprocalProduct_weighted_completion
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : q.primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : q.primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (w : ZMod q → ℂ) :
    let F : ZMod q → ℂ := maskedReciprocalProduct q M a
    (‖(∑ x : ZMod q, w x * F x) -
        (∑ x : ZMod q, w x) * (∑ x : ZMod q, F x) / (q : ℂ)‖ ≤
      ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) / (q : ℝ) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft w ξ‖) ∧
    (∀ h : ZMod q,
      let g : ℕ := Nat.gcd q h.val
      let C : ZMod q → ℂ := fun x => F (x + h) * star (F x)
      ‖(∑ x : ZMod q, w x * C x) -
          (∑ x : ZMod q, w x) * (∑ x : ZMod q, C x) / (q : ℂ)‖ ≤
        ((12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ)) /
          (q : ℝ) *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ‖ZMod.dft w ξ‖ * (Nat.gcd g ξ.val : ℝ)) := by
  classical
  let F : ZMod q → ℂ := maskedReciprocalProduct q M a
  refine ⟨?_, ?_⟩
  · apply (weighted_sum_sub_mean_le_dft q w F ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt q)
        (by positivity) (by
          intro i hi
          exact maskedReciprocalProduct_dft_norm_le q hq M a hM hactive i)).2
  intro h
  let g := Nat.gcd q h.val
  let C (x : ZMod q) : ℂ := F (x + h) * star (F x)
  have hb := maskedReciprocalProduct_correlation_dft_norm_le q hq M a hM hactive h
  have hfilter : ∀ ξ : ZMod q,
      (∏ p ∈ q.primeFactors.filter (fun p => p ∣ h.val ∧ p ∣ ξ.val), p) = g.gcd ξ.val := hb.2.1
  have hcong (p : q.primeFactors) (u : ZMod q) : p.val ∣ (-u).val ↔ p.val ∣ u.val := by
    have hpd := Nat.dvd_of_mem_primeFactors p.2
    simp only [← ZMod.natCast_eq_zero_iff, ← zmod_castHom_apply_eq_natCast_val hpd, map_neg,
      neg_eq_zero]
  have hgn (ξ : ZMod q) : g.gcd (-ξ).val = g.gcd ξ.val := by
    rw [← hfilter ξ, ← hfilter (-ξ)]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    have hp (hmem : p ∈ q.primeFactors) := hcong ⟨p, hmem⟩ ξ
    aesop
  have hunif : ∀ ξ : ZMod q, ξ ≠ 0 → ‖ZMod.dft C ξ‖ ≤
      (12 : ℝ) ^ q.primeFactors.card * Real.sqrt q * Real.sqrt g := by
    intro k hk
    exact hb.2.2.2 k
  have hid := (weighted_sum_sub_mean_le_dft q w C
      ((12 : ℝ) ^ q.primeFactors.card * Real.sqrt q * Real.sqrt g) (by positivity) hunif).1
  change ‖(∑ x : ZMod q, w x * C x) -
      (∑ x : ZMod q, w x) * (∑ x : ZMod q, C x) / (q : ℂ)‖ ≤
      ((12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ)) / (q : ℝ) *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft w ξ‖ * (Nat.gcd g ξ.val : ℝ)
  rw [hid, norm_mul, norm_inv, Complex.norm_natCast]
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ :=
    inv_nonneg.mpr (mod_cast (NeZero.one_le : 1 ≤ q).trans' (by simp))
  calc
    _ ≤ (q : ℝ)⁻¹ * (∑ i ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖ZMod.dft w i‖ * (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ) *
          (g.gcd i.val : ℝ)) := by
      gcongr
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul]
      have hg0 := hb.2.2.1 (-i)
      rw [hgn i] at hg0
      nlinarith [mul_le_mul_of_nonneg_left hg0 (norm_nonneg (ZMod.dft w i))]
    _ = ((12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ)) / (q : ℝ) *
        ∑ i ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft w i‖ * (g.gcd i.val : ℝ) := by
      rw [div_eq_mul_inv]
      conv => rhs; rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end PrimeGap186
end

namespace PrimeGap186

theorem sum_zeta_pow_factoredNumbers_le_rankin
    (j X : ℕ) (S : Finset ℕ) (σ : ℝ) (hj : 0 < j) (hσ : 0 < σ) :
    (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers S,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ)) ≤
      (X : ℝ) ^ σ *
        ∏ p ∈ S with p.Prime, ((1 - (p : ℝ) ^ (-σ))⁻¹) ^ j := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hprime (p : ℕ) (hp : p.Prime) : ∀ k a : ℕ,
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) (p ^ a) =
        (a + k).choose k := by
    intro k
    induction k with
    | zero => intro a; simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
    | succ k ih =>
      intro a
      rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
      simpa only [ih, Nat.add_assoc] using Nat.sum_range_add_choose a k
  let f : ℕ → ℝ := fun n ↦
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) *
      (n : ℝ) ^ (-σ)
  have hf_nonneg (n : ℕ) : 0 ≤ f n := by positivity
  have hmult : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have hf_one : f 1 = 1 := by simp [f, hmult.map_one]
  have hf_mul {m n : ℕ} (hmn : m.Coprime n) : f (m * n) = f m * f n := by
    dsimp [f]
    rw [hmult.map_mul_of_coprime hmn, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hprime_f (p : ℕ) (hp : p.Prime) (a : ℕ) :
      f (p ^ a) = ((a + k).choose k : ℝ) * ((p : ℝ) ^ (-σ)) ^ a := by
    dsimp [f]
    rw [hprime p hp, Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (a : ℝ),
      Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  have hseries (p : ℕ) (hp : p.Prime) :
      HasSum (fun a : ℕ ↦ f (p ^ a)) (((1 - (p : ℝ) ^ (-σ))⁻¹) ^ (k + 1)) := by
    have hr : ‖(p : ℝ) ^ (-σ)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
    simpa only [hprime_f p hp, one_div, inv_pow] using
      hasSum_choose_mul_geometric_of_norm_lt_one k hr
  have heuler :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hf_one hf_mul (fun {p} hp ↦ (hseries p hp).summable.norm) S).2
  have hweighted : (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers S, f n) ≤
      ∏ p ∈ S with p.Prime, ((1 - (p : ℝ) ^ (-σ))⁻¹) ^ (k + 1) := by
    have hfinite := sum_le_hasSum ((Finset.Icc 1 X).subtype (· ∈ Nat.factoredNumbers S))
      (fun n _ ↦ hf_nonneg n) heuler
    rw [Finset.sum_subtype_eq_sum_filter] at hfinite
    refine hfinite.trans_eq ?_
    exact Finset.prod_congr rfl fun p hp ↦ (hseries p (Finset.mem_filter.mp hp).2).tsum_eq
  calc
    (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers S,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers S, (X : ℝ) ^ σ * f n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnX, _⟩ := Finset.mem_filter.mp hn
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnX).1
      have hnle : (n : ℝ) ^ σ ≤ (X : ℝ) ^ σ :=
        Real.rpow_le_rpow hnpos.le (by exact_mod_cast (Finset.mem_Icc.mp hnX).2) hσ.le
      calc
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) =
            (n : ℝ) ^ σ * f n := by
          dsimp [f]
          rw [mul_left_comm, ← Real.rpow_add hnpos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (X : ℝ) ^ σ * f n := mul_le_mul_of_nonneg_right hnle (hf_nonneg n)
    _ = (X : ℝ) ^ σ *
        ∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers S, f n := by
      rw [Finset.mul_sum]
    _ ≤ (X : ℝ) ^ σ *
        ∏ p ∈ S with p.Prime, ((1 - (p : ℝ) ^ (-σ))⁻¹) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hweighted (Real.rpow_nonneg (Nat.cast_nonneg X) σ)

theorem prod_prime_rankin_factor_le_exp_reciprocal_sum
    (j : ℕ) (Y : ℝ) (hY : 0 < Y) (hlogY : 2 ≤ Real.log Y) :
    (∏ p ∈ Nat.primesLE ⌊Y⌋₊,
      ((1 - (p : ℝ) ^ (-(1 - 1 / Real.log Y)))⁻¹) ^ j) ≤
      Real.exp
        ((Real.exp 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) *
          (j : ℝ) * (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹)) := by
  let Q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let C : ℝ := Real.exp 1 / (1 - Q)
  have hQ : Q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hden : 0 < 1 - Q := sub_pos.mpr hQ
  have hC : 0 ≤ C := div_nonneg (Real.exp_nonneg 1) hden.le
  have hlog : 0 < Real.log Y := lt_of_lt_of_le (by norm_num) hlogY
  have hinv : 1 / Real.log Y ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hlogY
  have hfactor (p : ℕ) (hp : p ∈ Nat.primesLE ⌊Y⌋₊) :
      0 ≤ (1 - (p : ℝ) ^ (-(1 - 1 / Real.log Y)))⁻¹ ∧
        (1 - (p : ℝ) ^ (-(1 - 1 / Real.log Y)))⁻¹ ≤
          1 + C * (p : ℝ)⁻¹ := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp2
    have hpY : (p : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hY.le)
    let u : ℝ := (p : ℝ) ^ (-(1 - 1 / Real.log Y))
    have hu0 : 0 ≤ u := Real.rpow_nonneg hp0.le _
    have huQ : u ≤ Q :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p)
        (by linarith : -(1 - 1 / Real.log Y) ≤ -(1 / 2 : ℝ))).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num))
    have hdu : 0 < 1 - u := sub_pos.mpr (huQ.trans_lt hQ)
    have hue : u ≤ Real.exp 1 * (p : ℝ)⁻¹ := by
      have he : Real.exp (Real.log (p : ℝ) * (1 / Real.log Y)) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        simpa [div_eq_mul_inv] using
          (div_le_one hlog).mpr (Real.log_le_log hp0 hpY)
      dsimp [u]
      rw [show -(1 - 1 / Real.log Y) = (-1 : ℝ) + 1 / Real.log Y by ring,
        Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp0.le)
    refine ⟨inv_nonneg.mpr hdu.le, ?_⟩
    change (1 - u)⁻¹ ≤ 1 + C * (p : ℝ)⁻¹
    calc
      (1 - u)⁻¹ = 1 + u / (1 - u) := by field_simp; ring
      _ ≤ 1 + u / (1 - Q) :=
        (add_le_add_right)
          (div_le_div_of_nonneg_left hu0 hden (sub_le_sub_left huQ 1)) 1
      _ ≤ 1 + (Real.exp 1 * (p : ℝ)⁻¹) / (1 - Q) :=
        (add_le_add_right) (div_le_div_of_nonneg_right hue hden.le) 1
      _ = 1 + C * (p : ℝ)⁻¹ := by dsimp [C]; ring
  have hprod :
      (∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ (-(1 - 1 / Real.log Y)))⁻¹) ≤
        Real.exp (C * ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹) := by
    calc
      _ ≤ ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 + C * (p : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun p hp ↦ (hfactor p hp).1)
          (fun p hp ↦ (hfactor p hp).2)
      _ ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊Y⌋₊, C * (p : ℝ)⁻¹) :=
        Real.prod_one_add_le_exp_sum _ (fun p ↦ mul_nonneg hC (by positivity))
      _ = _ := by rw [Finset.mul_sum]
  rw [Finset.prod_pow]
  calc
    _ ≤ (Real.exp (C * ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹)) ^ j :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦ (hfactor p hp).1) hprod j
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [C, Q]; ring

open Classical in
theorem sum_card_divisors_pow_large_square_le
    (K X Y : ℕ) (hY : 0 < Y) :
    (∑ n ∈ Finset.Icc 1 X with
        ∃ p : ℕ, Nat.Prime p ∧ Y < p ∧ p ^ 2 ∣ n,
      ((Nat.divisors n).card : ℝ) ^ K) ≤
      (3 : ℝ) ^ K * (X : ℝ) *
        (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1) / (Y : ℝ) := by
  let P : Finset ℕ := (Finset.Ioc Y X).filter Nat.Prime
  let A : Finset (Σ _ : ℕ, ℕ) := P.sigma (fun p => Finset.Icc 1 (X / p ^ 2))
  have himage :
      A.image (fun z : Σ _ : ℕ, ℕ => z.1 ^ 2 * z.2) =
        (Finset.Icc 1 X).filter (fun n =>
          ∃ p : ℕ, Nat.Prime p ∧ Y < p ∧ p ^ 2 ∣ n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨⟨p, m⟩, hpm, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hpm
      obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmpos, hmle⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        p, hp, (Finset.mem_Ioc.mp hpI).1, ⟨m, rfl⟩⟩
      · exact Nat.mul_pos (pow_pos hp.pos 2) hmpos
      · simpa only [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mp hmle
    · intro hn
      obtain ⟨hn, p, hp, hYp, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnpos, hnle⟩ := Finset.mem_Icc.mp hn
      have hpX : p ≤ X :=
        (Nat.le_of_dvd hnpos ⟨p * m, by simp [pow_two, mul_assoc]⟩).trans hnle
      refine Finset.mem_image.mpr ⟨⟨p, m⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hYp, hpX⟩, hp⟩,
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hnpos, ?_⟩⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr
        (by simpa only [Nat.mul_comm] using hnle)
  have hweight (p m : ℕ) (hp : Nat.Prime p) :
      (((p ^ 2 * m).divisors.card : ℝ) ^ K) ≤
        (3 : ℝ) ^ K * (m.divisors.card : ℝ) ^ K := by
    have hcard : (p ^ 2 * m).divisors.card ≤ 3 * m.divisors.card := by
      calc
        _ ≤ (p ^ 2).divisors.card * m.divisors.card := by
          rw [Nat.divisors_mul]
          exact Finset.card_mul_le
        _ = _ := by simp [Nat.divisors_prime_pow hp]
    calc
      _ ≤ (3 * (m.divisors.card : ℝ)) ^ K :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) K
      _ = _ := mul_pow _ _ _
  have hmean (p : ℕ) :
      (∑ m ∈ Finset.Icc 1 (X / p ^ 2), (m.divisors.card : ℝ) ^ K) ≤
        ((X : ℝ) / (p : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1) := by
    by_cases hM : X / p ^ 2 = 0
    · simp only [hM, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
      positivity
    have hMpos : 0 < X / p ^ 2 := Nat.pos_of_ne_zero hM
    have hlog :
        1 + Real.log ((X / p ^ 2 : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      apply add_le_add_right
      exact Real.log_le_log (by exact_mod_cast hMpos)
        (by exact_mod_cast Nat.div_le_self X (p ^ 2))
    calc
      _ ≤ ((X / p ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((X / p ^ 2 : ℕ) : ℝ)) ^ (2 ^ K - 1) :=
        sum_card_divisors_pow_le_mul_log_pow K (X / p ^ 2)
      _ ≤ ((X / p ^ 2 : ℕ) : ℝ) *
          (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Nat.cast_pow] using
          (Nat.cast_div_le (m := X) (n := p ^ 2) :
            ((X / p ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (p ^ 2 : ℕ)))
        (by positivity)
  have htail : (∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹) ≤ (Y : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ p ∈ Finset.Ioc Y (max Y X), ((p : ℝ) ^ 2)⁻¹ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right (le_max_right Y X)))
          (fun _ _ _ => by positivity)
      _ ≤ (Y : ℝ)⁻¹ - ((max Y X : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub hY.ne' (le_max_left Y X)
      _ ≤ _ := sub_le_self _ (by positivity)
  calc
    _ = ∑ z ∈ A.image (fun z : Σ _ : ℕ, ℕ => z.1 ^ 2 * z.2),
        (z.divisors.card : ℝ) ^ K := by rw [himage]
    _ ≤ ∑ z ∈ A, ((z.1 ^ 2 * z.2).divisors.card : ℝ) ^ K :=
      Finset.sum_image_le_of_nonneg (by intro n hn; positivity)
    _ = ∑ p ∈ P, ∑ m ∈ Finset.Icc 1 (X / p ^ 2),
        ((p ^ 2 * m).divisors.card : ℝ) ^ K := Finset.sum_sigma P _ _
    _ ≤ ∑ p ∈ P, (3 : ℝ) ^ K *
        (((X : ℝ) / (p : ℝ) ^ 2) * (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ m ∈ Finset.Icc 1 (X / p ^ 2),
            (3 : ℝ) ^ K * (m.divisors.card : ℝ) ^ K :=
          Finset.sum_le_sum fun m _ => hweight p m (Finset.mem_filter.mp hp).2
        _ = (3 : ℝ) ^ K *
            ∑ m ∈ Finset.Icc 1 (X / p ^ 2), (m.divisors.card : ℝ) ^ K := by
          rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmean p) (by positivity)
    _ = (3 : ℝ) ^ K * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1) *
        ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ (3 : ℝ) ^ K * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ K - 1) *
        (Y : ℝ)⁻¹ := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by rw [div_eq_mul_inv]

theorem exists_prime_reciprocal_sum_le_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ p ∈ Nat.primesLE X, (p : ℝ)⁻¹) ≤
        C * Real.log (Real.log (3 * (X : ℝ))) := by
  classical
  have hbound (x : ℝ) (hx : 2 ≤ x) :
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) ≤
        Real.log 4 * (Real.log (Real.log x) - Real.log (Real.log 2) +
          (Real.log 2)⁻¹) := by
    let a : ℕ → ℝ := fun n => if Nat.Prime n then Real.log n else 0
    let f : ℝ → ℝ := fun t => t⁻¹ * (Real.log t)⁻¹
    let g : ℝ → ℝ := fun t =>
      (t ^ 2)⁻¹ / Real.log t + (t ^ 2)⁻¹ / Real.log t ^ 2
    let h : ℝ → ℝ := fun t => t⁻¹ / Real.log t + t⁻¹ / Real.log t ^ 2
    have hxpos : 0 < x := by linarith
    have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
    have htdata {t : ℝ} (ht : t ∈ Set.Icc 2 x) : t ≠ 0 ∧ Real.log t ≠ 0 :=
      ⟨ne_of_gt (by linarith [ht.1]), (Real.log_pos (by linarith [ht.1])).ne'⟩
    have hdiff (t : ℝ) (ht : t ∈ Set.Icc 2 x) : DifferentiableAt ℝ f t := by
      obtain ⟨ht0, htlog⟩ := htdata ht
      dsimp [f]
      fun_prop
    have hderiv (t : ℝ) (ht : t ∈ Set.Icc 2 x) : deriv f t = -g t := by
      obtain ⟨ht0, htlog⟩ := htdata ht
      have hd1 : DifferentiableAt ℝ (fun z : ℝ => z⁻¹) t :=
        differentiableAt_inv_iff.mpr ht0
      have hd2 : DifferentiableAt ℝ (fun z : ℝ => (Real.log z)⁻¹) t := by fun_prop
      dsimp [f]
      rw [deriv_fun_mul hd1 hd2, deriv_inv, Real.deriv_inv_log_apply]
      dsimp [g]
      simp only [div_eq_mul_inv]
      ring
    have hgcont : ContinuousOn g (Set.Icc 2 x) := by
      intro t ht
      obtain ⟨ht0, htlog⟩ := htdata ht
      dsimp [g]
      fun_prop (disch := aesop)
    have hdint : IntegrableOn (deriv f) (Set.Icc 2 x) :=
      (hgcont.neg.congr fun t ht => hderiv t ht).integrableOn_Icc
    have htheta (t : ℝ) :
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k) = Chebyshev.theta t := by
      rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    have hAbel := sum_mul_eq_sub_integral_mul₁ a (f := f)
      (by simp [a]) (by simp [a]) x hdiff hdint
    rw [← intervalIntegral.integral_of_le hx] at hAbel
    simp_rw [htheta] at hAbel
    have hsum : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * a k) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ := by
      rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hprime : Nat.Prime k
      · have hlogk : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hprime.one_lt)).ne'
        simp [a, f, hprime, hlogk]
      · simp [a, hprime]
    rw [hsum] at hAbel
    have hneg : (∫ t in 2..x, deriv f t * Chebyshev.theta t) =
        -(∫ t in 2..x, g t * Chebyshev.theta t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      change deriv f t * Chebyshev.theta t = -(g t * Chebyshev.theta t)
      rw [hderiv t ht]
      ring
    rw [hneg, sub_neg_eq_add] at hAbel
    have hgtheta : IntervalIntegrable (fun t => g t * Chebyshev.theta t) volume 2 x := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      simpa only [htheta] using
        (integrableOn_mul_sum_Icc a (m := 0) (by norm_num : 0 ≤ (2 : ℝ))
          hgcont.integrableOn_Icc)
    have hcont1 : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc 2 x) := by
      intro t ht
      obtain ⟨ht0, htlog⟩ := htdata ht
      fun_prop
    have hcont2 : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc 2 x) := by
      intro t ht
      obtain ⟨ht0, htlog⟩ := htdata ht
      fun_prop (disch := aesop)
    have hint1 : IntervalIntegrable (fun t : ℝ => t⁻¹ / Real.log t) volume 2 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hcont1.integrableOn_Icc
    have hint2 : IntervalIntegrable (fun t : ℝ => t⁻¹ / Real.log t ^ 2) volume 2 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hcont2.integrableOn_Icc
    have hupper (t : ℝ) (ht : t ∈ Set.Icc 2 x) :
        g t * Chebyshev.theta t ≤ Real.log 4 * h t := by
      have htpos : 0 < t := by linarith [ht.1]
      have htlog : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      calc
        _ ≤ g t * (Real.log 4 * t) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x htpos.le)
            (by dsimp [g]; positivity)
        _ = _ := by
          dsimp [g, h]
          field_simp [htpos.ne', htlog.ne']
    have hend : f x * Chebyshev.theta x ≤ Real.log 4 / Real.log x := by
      calc
        _ ≤ f x * (Real.log 4 * x) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hxpos.le)
            (by dsimp [f]; positivity)
        _ = _ := by
          dsimp [f]
          field_simp [hxpos.ne', hxlog.ne']
    calc
      _ = f x * Chebyshev.theta x + ∫ t in 2..x, g t * Chebyshev.theta t := hAbel
      _ ≤ Real.log 4 / Real.log x + Real.log 4 * ∫ t in 2..x, h t := by
        apply add_le_add hend
        calc
          _ ≤ ∫ t in 2..x, Real.log 4 * h t :=
            intervalIntegral.integral_mono_on hx hgtheta
              ((hint1.add hint2).const_mul (Real.log 4)) hupper
          _ = _ := intervalIntegral.integral_const_mul _ _
      _ = _ := by
        dsimp [h]
        rw [intervalIntegral.integral_add hint1 hint2,
          integral_inv_div_log (by norm_num) (by linarith),
          integral_inv_div_log_sq (by norm_num) (by linarith)]
        simp only [div_eq_mul_inv]
        ring
  let B : ℝ := (Real.log 2)⁻¹ - Real.log (Real.log 2)
  let b : ℝ := Real.log (Real.log 6)
  have hb : 0 < b := by
    apply Real.log_pos
    apply (Real.lt_log_iff_exp_lt (by norm_num : 0 < (6 : ℝ))).mpr
    exact Real.exp_one_lt_three.trans (by norm_num)
  have hA : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨Real.log 4 * (1 + |B| / b), mul_pos hA (by positivity), ?_⟩
  intro X hX
  have hXreal : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hbT : b ≤ Real.log (Real.log (3 * (X : ℝ))) :=
    Real.log_le_log (Real.log_pos (by norm_num : 1 < (6 : ℝ)))
      (Real.log_le_log (by norm_num) (by linarith))
  have hmono : Real.log (Real.log (X : ℝ)) ≤
      Real.log (Real.log (3 * (X : ℝ))) :=
    Real.log_le_log hlogX (Real.log_le_log (by linarith) (by linarith))
  have habs : |B| ≤ (|B| / b) * Real.log (Real.log (3 * (X : ℝ))) := by
    calc
      _ = (|B| / b) * b := by field_simp [hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hbT (by positivity)
  have hh := hbound (X : ℝ) hXreal
  simp only [Nat.floor_natCast] at hh
  calc
    _ ≤ Real.log 4 * (Real.log (Real.log (X : ℝ)) + B) := by
      simpa [B, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hh
    _ ≤ Real.log 4 * (Real.log (Real.log (3 * (X : ℝ))) + |B|) :=
      mul_le_mul_of_nonneg_left (add_le_add hmono (le_abs_self B)) hA.le
    _ ≤ Real.log 4 * (Real.log (Real.log (3 * (X : ℝ))) +
        (|B| / b) * Real.log (Real.log (3 * (X : ℝ)))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl habs) hA.le
    _ = _ := by ring

theorem exists_smooth_divisor_mass_bound (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (Y : ℝ), 0 < X → 0 < Y → 2 ≤ Real.log Y →
      (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers (Nat.primesLE ⌊Y⌋₊),
        ((Nat.divisors n).card : ℝ) ^ K) ≤
        (X : ℝ) * Real.exp (-Real.log (X : ℝ) / Real.log Y) *
          (Real.log (3 * Y)) ^ C := by
  obtain ⟨H, hH, hprime⟩ := exists_prime_reciprocal_sum_le_log_log
  let D : ℝ := Real.exp 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hD : 0 < D := div_pos (Real.exp_pos 1)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  have hj : 0 < 2 ^ K := Nat.two_pow_pos K
  have hjR : (0 : ℝ) < (2 ^ K : ℕ) := Nat.cast_pos.mpr hj
  refine ⟨D * (2 ^ K : ℕ) * H, mul_pos (mul_pos hD hjR) hH, ?_⟩
  intro X Y hX hY hlogY
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hY3 : 3 ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY]
  have hs : 0 < 1 - 1 / Real.log Y := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlogY
    linarith
  have hfloor : 2 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY.le).mpr (by norm_num; linarith)
  have hfloorR : (2 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hfloor
  have hlogfloor : 0 < Real.log (3 * (⌊Y⌋₊ : ℝ)) := Real.log_pos (by linarith)
  have hlog3Y : 0 < Real.log (3 * Y) := Real.log_pos (by linarith)
  have hlogcmp : Real.log (Real.log (3 * (⌊Y⌋₊ : ℝ))) ≤
      Real.log (Real.log (3 * Y)) :=
    Real.log_le_log hlogfloor
      (Real.log_le_log (by linarith) (by linarith [Nat.floor_le hY.le]))
  have hsum : (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹) ≤
      H * Real.log (Real.log (3 * Y)) :=
    (hprime ⌊Y⌋₊ hfloor).trans (mul_le_mul_of_nonneg_left hlogcmp hH.le)
  have hproduct :
      (∏ p ∈ Nat.primesLE ⌊Y⌋₊,
        ((1 - (p : ℝ) ^ (-(1 - 1 / Real.log Y)))⁻¹) ^ (2 ^ K)) ≤
        (Real.log (3 * Y)) ^ (D * (2 ^ K : ℕ) * H) := by
    apply (prod_prime_rankin_factor_le_exp_reciprocal_sum (2 ^ K) Y hY hlogY).trans
    rw [Real.rpow_def_of_pos hlog3Y]
    apply Real.exp_le_exp.mpr
    calc
      D * (2 ^ K : ℕ) * (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹) ≤
          D * (2 ^ K : ℕ) * (H * Real.log (Real.log (3 * Y))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hD.le hjR.le)
      _ = _ := by ring
  have hrankin := sum_zeta_pow_factoredNumbers_le_rankin (2 ^ K) X
    (Nat.primesLE ⌊Y⌋₊) (1 - 1 / Real.log Y) hj hs
  have hfilter : (Nat.primesLE ⌊Y⌋₊).filter Nat.Prime = Nat.primesLE ⌊Y⌋₊ :=
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primesLE hp
  rw [hfilter] at hrankin
  have hxpow : (X : ℝ) ^ (1 - 1 / Real.log Y) =
      (X : ℝ) * Real.exp (-Real.log (X : ℝ) / Real.log Y) := by
    rw [Real.rpow_def_of_pos hXr,
      show Real.log (X : ℝ) * (1 - 1 / Real.log Y) =
        Real.log (X : ℝ) + (-Real.log (X : ℝ) / Real.log Y) by ring,
      Real.exp_add, Real.exp_log hXr]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers (Nat.primesLE ⌊Y⌋₊),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ K)) n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      exact_mod_cast card_divisors_pow_le_zeta_pow K n hnpos
    _ ≤ (X : ℝ) ^ (1 - 1 / Real.log Y) *
        ∏ p ∈ Nat.primesLE ⌊Y⌋₊,
          ((1 - (p : ℝ) ^ (-(1 - 1 / Real.log Y)))⁻¹) ^ (2 ^ K) := hrankin
    _ ≤ (X : ℝ) ^ (1 - 1 / Real.log Y) *
        (Real.log (3 * Y)) ^ (D * (2 ^ K : ℕ) * H) :=
      mul_le_mul_of_nonneg_left hproduct (Real.rpow_nonneg hXr.le _)
    _ = _ := by rw [hxpow]

theorem eventually_exp_neg_sqrt_log_mul_rpow_le_rpow
    (A B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-ε * Real.sqrt (Real.log x)) * (Real.log x) ^ B ≤
        (Real.log x) ^ (-A) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (A + B)) ε hε).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
    Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hpow : Real.sqrt (Real.log x) ^ (2 * (A + B)) = (Real.log x) ^ (A + B) := by
    simpa using (Real.rpow_div_two_eq_sqrt (2 * (A + B)) hL.le).symm
  dsimp only [Function.comp_apply] at hx
  rw [hpow] at hx
  calc
    _ = ((Real.log x) ^ (A + B) * Real.exp (-ε * Real.sqrt (Real.log x))) *
        (Real.log x) ^ (-A) := by
      rw [mul_right_comm, ← Real.rpow_add hL,
        show A + B + -A = B by ring, mul_comm]
    _ ≤ 1 * (Real.log x) ^ (-A) :=
      mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hL.le _)
    _ = _ := one_mul _

open Classical in
theorem eventually_exceptional_divisor_mass_le
    (K : ℕ) (A B C ε T : ℝ) (hε : 0 < ε) (hT : 0 < T) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ N : ℝ,
      x ^ ε ≤ N → N ≤ x ^ C →
      (Real.log x) ^ B *
          (∑ n ∈ Finset.Icc 1 ⌊T * N⌋₊ with
            (n ∈ Nat.factoredNumbers
                (Nat.primesLE ⌊Real.exp (Real.sqrt (Real.log x))⌋₊) ∨
              ∃ p : ℕ, Nat.Prime p ∧
                Real.exp (Real.sqrt (Real.log x)) < (p : ℝ) ∧ p ^ 2 ∣ n),
            ((Nat.divisors n).card : ℝ) ^ K) ≤
        N * (Real.log x) ^ (-A) := by
  obtain ⟨D, hD, hsmooth⟩ := exists_smooth_divisor_mass_bound K
  let d : ℕ := 2 ^ K - 1
  let H : ℝ := 1 + |Real.log T| + |C|
  let Cs : ℝ := max 1 T * (2 : ℝ) ^ D
  let Cq : ℝ := 2 * (3 : ℝ) ^ K * T * H ^ d
  have hH : 0 < H := by dsimp [H]; positivity
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop (Cs + Cq),
    (tendsto_rpow_atTop hε).eventually_ge_atTop (1 / T),
    Filter.eventually_gt_atTop (0 : ℝ),
    eventually_exp_neg_sqrt_log_mul_rpow_le_rpow
      (A + 1) (B + D / 2) ε hε,
    eventually_exp_neg_sqrt_log_mul_rpow_le_rpow
      (A + 1) (B + (d : ℝ)) 1 zero_lt_one] with x hxL hxconst hxT hx hsaving hqsaving
  intro N hlow hhigh
  let L : ℝ := Real.log x
  let u : ℝ := Real.sqrt L
  let Y : ℝ := Real.exp u
  let M : ℕ := ⌊Y⌋₊
  let X : ℕ := ⌊T * N⌋₊
  have hL4 : 4 ≤ L := hxL
  have hL : 0 < L := by linarith only [hL4]
  have hu2 : 2 ≤ u := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hL4
  have hu : 0 < u := by linarith only [hu2]
  have hLdiv : L / u = u := Real.div_sqrt
  have hY : 0 < Y := Real.exp_pos u
  have hY1 : 1 ≤ Y := Real.one_le_exp hu.le
  have hlogY : Real.log Y = u := Real.log_exp u
  have hM : 0 < M := Nat.floor_pos.mpr hY1
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN : 0 < N := (Real.rpow_pos_of_pos hx ε).trans_le hlow
  have hTN : 0 < T * N := mul_pos hT hN
  have hTN1 : 1 ≤ T * N := by
    simpa only [mul_comm] using (div_le_iff₀ hT).mp (hxT.trans hlow)
  have hX : 0 < X := Nat.floor_pos.mpr hTN1
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hXle : (X : ℝ) ≤ T * N := Nat.floor_le hTN.le
  have hlogNlow : ε * L ≤ Real.log N := Real.le_log_of_rpow_le hx hlow
  have hlogNhigh : Real.log N ≤ C * L := (Real.le_rpow_iff_log_le hN hx).mp hhigh
  let s : ℝ := 1 - 1 / u
  have hs0 : 0 ≤ s := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hu2
    dsimp [s]
    linarith only [h]
  have hs1 : s ≤ 1 := sub_le_self 1 (by positivity)
  have hpower (z : ℝ) (hz : 0 < z) :
      z ^ s = z * Real.exp (-Real.log z / u) := by
    rw [Real.rpow_def_of_pos hz,
      show Real.log z * s = Real.log z + (-Real.log z / u) by dsimp [s]; ring,
      Real.exp_add, Real.exp_log hz]
  have hTpower : T ^ s ≤ max 1 T :=
    (Real.rpow_le_rpow hT.le (le_max_right 1 T) hs0).trans
      (Real.rpow_le_self_of_one_le (le_max_left 1 T) hs1)
  have hdecay : Real.exp (-Real.log N / u) ≤ Real.exp (-ε * u) := by
    apply Real.exp_le_exp.mpr
    have h : ε * u ≤ Real.log N / u := by
      calc
        _ = (ε * L) / u := by rw [mul_div_assoc, hLdiv]
        _ ≤ _ := div_le_div_of_nonneg_right hlogNlow hu.le
    simpa only [neg_div, neg_mul] using neg_le_neg h
  have hNpower : N ^ s ≤ N * Real.exp (-ε * u) := by
    rw [hpower N hN]
    exact mul_le_mul_of_nonneg_left hdecay hN.le
  have hprefactor :
      (X : ℝ) * Real.exp (-Real.log (X : ℝ) / u) ≤
        max 1 T * N * Real.exp (-ε * u) := by
    calc
      _ = (X : ℝ) ^ s := (hpower (X : ℝ) hXr).symm
      _ ≤ (T * N) ^ s := Real.rpow_le_rpow hXr.le hXle hs0
      _ = T ^ s * N ^ s := Real.mul_rpow hT.le hN.le
      _ ≤ max 1 T * N ^ s :=
        mul_le_mul_of_nonneg_right hTpower (Real.rpow_nonneg hN.le _)
      _ ≤ max 1 T * (N * Real.exp (-ε * u)) :=
        mul_le_mul_of_nonneg_left hNpower (by positivity)
      _ = _ := by ring
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ))]
  have hlog3Y : Real.log (3 * Y) = Real.log 3 + u := by
    rw [Real.log_mul (by norm_num) hY.ne', hlogY]
  have hlog3Y0 : 0 ≤ Real.log (3 * Y) := by
    rw [hlog3Y]
    exact add_nonneg (Real.log_nonneg (by norm_num)) hu.le
  have hloss :
      (Real.log (3 * Y)) ^ D ≤ (2 : ℝ) ^ D * L ^ (D / 2) := by
    calc
      _ ≤ (2 * u) ^ D :=
        Real.rpow_le_rpow hlog3Y0 (by rw [hlog3Y]; linarith only [hlog3, hu2]) hD.le
      _ = (2 : ℝ) ^ D * u ^ D := Real.mul_rpow (by norm_num) hu.le
      _ = _ := by rw [Real.rpow_div_two_eq_sqrt D hL.le]
  have hsmass :
      (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers (Nat.primesLE M),
        ((Nat.divisors n).card : ℝ) ^ K) ≤
        Cs * N * Real.exp (-ε * u) * L ^ (D / 2) := by
    have h := hsmooth X Y hX hY (by rw [hlogY]; exact hu2)
    rw [hlogY] at h
    calc
      _ ≤ (X : ℝ) * Real.exp (-Real.log (X : ℝ) / u) * (Real.log (3 * Y)) ^ D := h
      _ ≤ (max 1 T * N * Real.exp (-ε * u)) * ((2 : ℝ) ^ D * L ^ (D / 2)) :=
        mul_le_mul hprefactor hloss (Real.rpow_nonneg hlog3Y0 _) (by positivity)
      _ = _ := by dsimp [Cs]; ring
  have hinvM : (M : ℝ)⁻¹ ≤ 2 * Real.exp (-u) := by
    calc
      _ = 1 / (M : ℝ) := (one_div _).symm
      _ ≤ 2 / Y := (div_le_div_iff₀ hMr hY).mpr (by
        have h := Nat.div_two_lt_floor hY1
        nlinarith only [h])
      _ = _ := by simp [Y, Real.exp_neg, div_eq_mul_inv]
  have hlogX : 1 + Real.log (X : ℝ) ≤ H * L := by
    have hXlog : Real.log (X : ℝ) ≤ Real.log T + Real.log N := by
      calc
        _ ≤ Real.log (T * N) := Real.log_le_log hXr hXle
        _ = _ := Real.log_mul hT.ne' hN.ne'
    have hTlog : Real.log T ≤ |Real.log T| * L :=
      (le_abs_self _).trans
        (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hL4]))
    have hClog : C * L ≤ |C| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hL.le
    dsimp [H]
    nlinarith only [hXlog, hlogNhigh, hTlog, hClog, hL4]
  have hglobal :
      (1 + Real.log (X : ℝ)) ^ d ≤ H ^ d * L ^ (d : ℝ) := by
    calc
      _ ≤ (H * L) ^ d := pow_le_pow_left₀ (by positivity) hlogX d
      _ = H ^ d * L ^ d := mul_pow _ _ _
      _ = _ := by rw [Real.rpow_natCast]
  have hpredicate (n : ℕ) :
      (∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n) ↔
        ∃ p : ℕ, Nat.Prime p ∧ M < p ∧ p ^ 2 ∣ n := by
    constructor
    · rintro ⟨p, hp, hpY, hpn⟩
      exact ⟨p, hp, (Nat.floor_lt' hp.ne_zero).mpr hpY, hpn⟩
    · rintro ⟨p, hp, hpM, hpn⟩
      exact ⟨p, hp, (Nat.floor_lt' hp.ne_zero).mp hpM, hpn⟩
  have hqmass :
      (∑ n ∈ Finset.Icc 1 X with
          ∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n,
        ((Nat.divisors n).card : ℝ) ^ K) ≤
        Cq * N * Real.exp (-u) * L ^ (d : ℝ) := by
    have htail :
        (∑ n ∈ Finset.Icc 1 X with
            ∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n,
          ((Nat.divisors n).card : ℝ) ^ K) ≤
          (3 : ℝ) ^ K * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ d / (M : ℝ) := by
      simpa only [hpredicate, d] using sum_card_divisors_pow_large_square_le K X M hM
    have hmean :
        (3 : ℝ) ^ K * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ d ≤
          (3 : ℝ) ^ K * (T * N) * (H ^ d * L ^ (d : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXle (by positivity)) hglobal
        (by positivity) (by positivity)
    calc
      _ ≤ (3 : ℝ) ^ K * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ d / (M : ℝ) := htail
      _ = (3 : ℝ) ^ K * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ d * (M : ℝ)⁻¹ :=
        div_eq_mul_inv _ _
      _ ≤ ((3 : ℝ) ^ K * (T * N) * (H ^ d * L ^ (d : ℝ))) * (2 * Real.exp (-u)) :=
        mul_le_mul hmean hinvM (inv_nonneg.mpr hMr.le) (by positivity)
      _ = _ := by dsimp [Cq]; ring
  have hor :
      (∑ n ∈ Finset.Icc 1 X with
          (n ∈ Nat.factoredNumbers (Nat.primesLE M) ∨
            ∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n),
        ((Nat.divisors n).card : ℝ) ^ K) ≤
        (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers (Nat.primesLE M),
          ((Nat.divisors n).card : ℝ) ^ K) +
        (∑ n ∈ Finset.Icc 1 X with
            ∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n,
          ((Nat.divisors n).card : ℝ) ^ K) := by
    rw [Finset.filter_or]
    exact (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun n _ => by positivity))).trans_eq Finset.sum_union_inter
  have hqsaving' :
      Real.exp (-u) * L ^ (B + (d : ℝ)) ≤ L ^ (-(A + 1)) := by
    simpa only [neg_one_mul] using hqsaving
  have hcancel : L * L ^ (-(A + 1)) = L ^ (-A) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (-(A + 1)) := by rw [Real.rpow_one]
      _ = L ^ ((1 : ℝ) + (-(A + 1))) := (Real.rpow_add hL _ _).symm
      _ = _ := by congr 1; ring
  change L ^ B *
      (∑ n ∈ Finset.Icc 1 X with
        (n ∈ Nat.factoredNumbers (Nat.primesLE M) ∨
          ∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n),
        ((Nat.divisors n).card : ℝ) ^ K) ≤ N * L ^ (-A)
  calc
    _ ≤ L ^ B *
        ((∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers (Nat.primesLE M),
            ((Nat.divisors n).card : ℝ) ^ K) +
          (∑ n ∈ Finset.Icc 1 X with
              ∃ p : ℕ, Nat.Prime p ∧ Y < (p : ℝ) ∧ p ^ 2 ∣ n,
            ((Nat.divisors n).card : ℝ) ^ K)) :=
      mul_le_mul_of_nonneg_left hor (Real.rpow_nonneg hL.le _)
    _ ≤ L ^ B * (Cs * N * Real.exp (-ε * u) * L ^ (D / 2) +
        Cq * N * Real.exp (-u) * L ^ (d : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hsmass hqmass) (Real.rpow_nonneg hL.le _)
    _ = N * (Cs * (Real.exp (-ε * u) * L ^ (B + D / 2)) +
        Cq * (Real.exp (-u) * L ^ (B + (d : ℝ)))) := by
      rw [Real.rpow_add hL, Real.rpow_add hL]
      ring
    _ ≤ N * (Cs * L ^ (-(A + 1)) + Cq * L ^ (-(A + 1))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hsaving hCs)
          (mul_le_mul_of_nonneg_left hqsaving' hCq)) hN.le
    _ = N * ((Cs + Cq) * L ^ (-(A + 1))) := by ring
    _ ≤ N * (L * L ^ (-(A + 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hxconst (Real.rpow_nonneg hL.le _)) hN.le
    _ = _ := by rw [hcancel]

theorem sum_zeta_pow_succ_le_mul_harmonic_pow (k U : ℕ) :
    (∑ n ∈ Finset.Icc 1 U,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ)) ≤
      (U : ℝ) * (harmonic U : ℝ) ^ k := by
  have hz := congrArg (fun z : ℕ => (z : ℝ))
    (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) U)
  push_cast at hz
  rw [← Finset.Icc_succ_left_eq_Ioc (0 : ℕ) U] at hz
  simp only [ArithmeticFunction.natCoe_nat, ← pow_succ] at hz
  calc
    _ = ∑ n ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ) *
          ((U / n : ℕ) : ℝ) := hz
    _ ≤ ∑ n ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ) *
          ((U : ℝ) / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
    _ = (U : ℝ) * ∑ n ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_zeta_pow_div_le_harmonic_pow k U) (Nat.cast_nonneg U)

theorem sum_zeta_pow_modEq_le
    (j X q a : ℕ) (hj : 2 ≤ j) (hX : 0 < X) (hq : 0 < q)
    (ha : Nat.Coprime a q) :
    (∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ)) ≤
      (j : ℝ) *
        ((X : ℝ) / (q : ℝ) * (1 + Real.log (X : ℝ)) ^ (j - 1) +
          (X : ℝ) ^ (1 - 1 / (j : ℝ)) *
            (1 + Real.log (X : ℝ)) ^ (j - 2)) := by
  classical
  have hAP (q a m M : ℕ) (ha : Nat.Coprime a q) :
      ({t ∈ Finset.Icc 1 M | Nat.ModEq q (m * t) a}.card : ℝ) ≤
        (M : ℝ) / (q : ℝ) + 1 := by
    have hcard : {t ∈ Finset.Icc 1 M | Nat.ModEq q (m * t) a}.card ≤ M / q + 1 := by
      calc
        _ ≤ (Finset.Icc 0 (M / q)).card := by
          apply Finset.card_le_card_of_injOn (fun t : ℕ ↦ t / q)
          · intro t ht
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,
              Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2⟩
          · intro t ht u hu heq
            have htmod := (Finset.mem_filter.mp ht).2
            have humod := (Finset.mem_filter.mp hu).2
            have hmt : Nat.Coprime (m * t) q := htmod.gcd_eq.trans ha
            exact Nat.ext_div_modEq heq (Nat.ModEq.cancel_left_of_coprime
              hmt.coprime_mul_right.symm (htmod.trans humod.symm))
        _ = M / q + 1 := by simp
    calc
      _ ≤ ((M / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := by
        push_cast
        linarith [Nat.cast_div_le (m := M) (n := q) (α := ℝ)]
  have hresidual (k X : ℕ) (f : Fin (k + 2) → ℕ) (i : Fin (k + 2))
      (hfX : (∏ b, f b) ≤ X) (himax : ∀ b, f b ≤ f i) :
      ((∏ b, Fin.removeNth i f b : ℕ) : ℝ) ≤
        (X : ℝ) ^ (1 - 1 / ((k + 2 : ℕ) : ℝ)) := by
    let m := ∏ b, Fin.removeNth i f b
    let t := f i
    change (m : ℝ) ≤ _
    have hprod : t * m = ∏ b, f b := Fin.mul_prod_removeNth i f
    have hmt : m ≤ t ^ (k + 1) := by
      simpa [m, t] using
        Finset.prod_le_pow_card (Finset.univ : Finset (Fin (k + 1)))
          (Fin.removeNth i f) (f i) (fun b _ ↦ himax (i.succAbove b))
    have hpow : m ^ (k + 2) ≤ X ^ (k + 1) := by
      calc
        _ = m ^ (k + 1) * m := pow_succ m (k + 1)
        _ ≤ m ^ (k + 1) * t ^ (k + 1) := Nat.mul_le_mul_left _ hmt
        _ = (m * t) ^ (k + 1) := (mul_pow m t (k + 1)).symm
        _ ≤ X ^ (k + 1) := Nat.pow_le_pow_left (by simpa [mul_comm, hprod] using hfX) _
    have hroot : (m : ℝ) ≤ ((X : ℝ) ^ (k + 1)) ^ (((k + 2 : ℕ) : ℝ)⁻¹) := by
      apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg m) (by positivity) (by positivity)).mpr
      rw [Real.rpow_natCast]
      exact_mod_cast hpow
    refine hroot.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
    congr 1
    push_cast
    field_simp
    ring
  have hcard (j n : ℕ) :
      (Nat.finMulAntidiag j n).card =
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n := by
    induction j generalizing n with
    | zero =>
      by_cases hn : n = 1
      · subst n
        simp [Nat.finMulAntidiag_one]
      · simp [Nat.finMulAntidiag_zero_left hn, hn]
    | succ j ih =>
      rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
      calc
        (Nat.finMulAntidiag (j + 1) n).card =
            (n.divisorsAntidiagonal.sigma fun ab => Nat.finMulAntidiag j ab.2).card := by
          refine Finset.card_nbij'
            (fun f => ⟨(f 0, ∏ i, Fin.tail f i), Fin.tail f⟩)
            (fun x => Fin.cons x.1.1 x.2) ?_ ?_ ?_ ?_
          · intro f hf
            have hp : (f 0, ∏ i, Fin.tail f i) ∈ n.divisorsAntidiagonal :=
              Nat.mem_divisorsAntidiagonal.mpr
                ⟨(Fin.prod_univ_succ f).symm.trans (Nat.mem_finMulAntidiag.mp hf).1,
                  (Nat.mem_finMulAntidiag.mp hf).2⟩
            exact Finset.mem_sigma.mpr ⟨hp, Nat.mem_finMulAntidiag.mpr
              ⟨rfl, Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp⟩⟩
          · rintro ⟨⟨a, b⟩, t⟩ ht
            rcases Finset.mem_sigma.mp ht with ⟨hab, ht⟩
            rcases Nat.mem_divisorsAntidiagonal.mp hab with ⟨hab, hn⟩
            refine Nat.mem_finMulAntidiag.mpr ⟨?_, hn⟩
            rw [Fin.prod_cons, (Nat.mem_finMulAntidiag.mp ht).1]
            exact hab
          · intro f _
            exact Fin.cons_self_tail f
          · rintro ⟨⟨a, b⟩, t⟩ ht
            have htprod := (Nat.mem_finMulAntidiag.mp (Finset.mem_sigma.mp ht).2).1
            simp only [Fin.cons_zero, Fin.tail_cons, htprod]
        _ = ∑ ab ∈ n.divisorsAntidiagonal, (Nat.finMulAntidiag j ab.2).card :=
          Finset.card_sigma _ _
        _ = ∑ d ∈ n.divisors, (Nat.finMulAntidiag j d).card :=
          Nat.sum_divisorsAntidiagonal' (fun _ d => (Nat.finMulAntidiag j d).card)
        _ = ∑ d ∈ n.divisors, ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) d :=
          Finset.sum_congr rfl fun d _ => ih d
  have hHbound (U X : ℕ) (hUX : U ≤ X) :
      (harmonic U : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    have hH : harmonic U ≤ harmonic X := by
      unfold harmonic
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hUX)
      intro n _ _
      positivity
    calc
      _ ≤ (harmonic X : ℝ) := by exact_mod_cast hH
      _ ≤ _ := harmonic_le_one_add_log X
  have hcover (k X q a : ℕ) :
      ({n ∈ Finset.Icc 1 X | Nat.ModEq q n a}.sigma fun n =>
        Nat.finMulAntidiag (k + 2) n).card ≤
      (k + 2) * ∑ m ∈ Finset.Icc 1
          ⌊(X : ℝ) ^ (1 - 1 / ((k + 2 : ℕ) : ℝ))⌋₊,
        (Nat.finMulAntidiag (k + 1) m).card *
          {t ∈ Finset.Icc 1 (X / m) | Nat.ModEq q (m * t) a}.card := by
    let U := ⌊(X : ℝ) ^ (1 - 1 / ((k + 2 : ℕ) : ℝ))⌋₊
    let A (m : ℕ) := {t ∈ Finset.Icc 1 (X / m) | Nat.ModEq q (m * t) a}
    let D : Finset (Fin (k + 2) × (Σ _ : ℕ, (Fin (k + 1) → ℕ) × ℕ)) :=
      Finset.univ ×ˢ ((Finset.Icc 1 U).sigma fun m =>
        Nat.finMulAntidiag (k + 1) m ×ˢ A m)
    change _ ≤ (k + 2) * ∑ m ∈ Finset.Icc 1 U,
      (Nat.finMulAntidiag (k + 1) m).card * (A m).card
    calc
      _ ≤ D.card := by
        apply Finset.card_le_card_of_surjOn
          (fun x : Fin (k + 2) × (Σ _ : ℕ, (Fin (k + 1) → ℕ) × ℕ) =>
            (⟨x.2.1 * x.2.2.2, Fin.insertNth x.1 x.2.2.2 x.2.2.1⟩ :
              Σ _ : ℕ, Fin (k + 2) → ℕ))
        rintro ⟨n, f⟩ hnf
        rcases Finset.mem_sigma.mp hnf with ⟨hn, hf⟩
        rcases Finset.mem_filter.mp hn with ⟨hnX, hnmod⟩
        rcases Finset.mem_Icc.mp hnX with ⟨_, hnX⟩
        obtain ⟨i, _, himax⟩ :=
          Finset.exists_max_image (Finset.univ : Finset (Fin (k + 2))) f
            ⟨0, Finset.mem_univ 0⟩
        let g := Fin.removeNth i f
        let m := ∏ b, g b
        let t := f i
        have htm : t * m = n :=
          (Fin.mul_prod_removeNth i f).trans (Nat.mem_finMulAntidiag.mp hf).1
        have hmt : m * t = n := (Nat.mul_comm m t).trans htm
        have htm0 : t * m ≠ 0 := htm.symm ▸ (Nat.mem_finMulAntidiag.mp hf).2
        have hm0 : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul htm0)
        have ht0 : 0 < t := Nat.pos_of_ne_zero (left_ne_zero_of_mul htm0)
        have hmU : m ≤ U := Nat.le_floor
          (hresidual k X f i
            ((Nat.mem_finMulAntidiag.mp hf).1.le.trans hnX)
            (fun b => himax b (Finset.mem_univ b)))
        have htX : t ≤ X / m :=
          (Nat.le_div_iff_mul_le hm0).mpr (htm.le.trans hnX)
        have htA : t ∈ A m := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨ht0, htX⟩, hmt.symm ▸ hnmod⟩
        refine ⟨(i, ⟨m, (g, t)⟩), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_sigma.mpr
            ⟨Finset.mem_Icc.mpr ⟨hm0, hmU⟩, Finset.mem_product.mpr
              ⟨Nat.mem_finMulAntidiag.mpr ⟨rfl, Nat.ne_of_gt hm0⟩, htA⟩⟩⟩
        · change (⟨m * t, Fin.insertNth i t g⟩ : Σ _ : ℕ, Fin (k + 2) → ℕ) = ⟨n, f⟩
          rw [hmt, show Fin.insertNth i t g = f from Fin.insertNth_self_removeNth i f]
      _ = _ := by
        simp only [D, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_sigma]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, (Nat.sub_add_cancel hj).symm⟩
  let R := (X : ℝ) ^ (1 - 1 / ((k + 2 : ℕ) : ℝ))
  let U := ⌊R⌋₊
  let L := 1 + Real.log (X : ℝ)
  let A (m : ℕ) := {t ∈ Finset.Icc 1 (X / m) | Nat.ModEq q (m * t) a}
  have hRX : R ≤ (X : ℝ) :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hX)
      (Nat.one_sub_one_div_cast_le_one (k + 2))
  have hUX : U ≤ X := Nat.floor_le_of_le hRX
  have hUR : (U : ℝ) ≤ R := Nat.floor_le (by dsimp [R]; positivity)
  have hHnonneg : 0 ≤ (harmonic U : ℝ) := by unfold harmonic; positivity
  have hHL : (harmonic U : ℝ) ≤ L := hHbound U X hUX
  have hrec : (∑ m ∈ Finset.Icc 1 U,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) /
        (m : ℝ)) ≤ L ^ (k + 1) :=
    (sum_zeta_pow_div_le_harmonic_pow (k + 1) U).trans
      (pow_le_pow_left₀ hHnonneg hHL (k + 1))
  have hmean : (∑ m ∈ Finset.Icc 1 U,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ)) ≤
      R * L ^ k :=
    (sum_zeta_pow_succ_le_mul_harmonic_pow k U).trans
      (mul_le_mul hUR (pow_le_pow_left₀ hHnonneg hHL k)
      (pow_nonneg hHnonneg k) (by dsimp [R]; positivity))
  have hAPm (m : ℕ) : ((A m).card : ℝ) ≤
      (X : ℝ) / ((m : ℝ) * (q : ℝ)) + 1 := by
    calc
      _ ≤ ((X / m : ℕ) : ℝ) / (q : ℝ) + 1 := hAP q a m (X / m) ha
      _ ≤ _ := by
        have hd := div_le_div_of_nonneg_right
          (Nat.cast_div_le (m := X) (n := m) (α := ℝ)) (Nat.cast_nonneg q)
        rw [div_div] at hd
        linarith
  have hcount : (∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 2)) n : ℝ)) ≤
      ((k + 2 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) *
          ((A m).card : ℝ) := by
    have hc := hcover k X q a
    rw [Finset.card_sigma] at hc
    simp_rw [hcard] at hc
    exact_mod_cast hc
  have hsplit : (∑ m ∈ Finset.Icc 1 U,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) *
        ((X : ℝ) / ((m : ℝ) * (q : ℝ)) + 1)) =
      (X : ℝ) / (q : ℝ) * (∑ m ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) /
          (m : ℝ)) +
        ∑ m ∈ Finset.Icc 1 U,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hmne : (m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hmne, hqne]
  change (∑ n ∈ Finset.Icc 1 X with Nat.ModEq q n a,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 2)) n : ℝ)) ≤
    ((k + 2 : ℕ) : ℝ) * ((X : ℝ) / (q : ℝ) * L ^ (k + 1) + R * L ^ k)
  calc
    _ ≤ ((k + 2 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) *
          ((A m).card : ℝ) := hcount
    _ ≤ ((k + 2 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 U,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) *
          ((X : ℝ) / ((m : ℝ) * (q : ℝ)) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (hAPm m) (Nat.cast_nonneg _)
    _ = ((k + 2 : ℕ) : ℝ) *
        ((X : ℝ) / (q : ℝ) * (∑ m ∈ Finset.Icc 1 U,
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ) /
            (m : ℝ)) +
          ∑ m ∈ Finset.Icc 1 U,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) m : ℝ)) := by
      rw [hsplit]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hrec
        (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg q))) hmean) (Nat.cast_nonneg _)

theorem eventually_real_divisor_majorant
    (C₀ D : ℝ) :
    ∃ j : ℕ, 2 ≤ j ∧
      ∀ᶠ x : ℝ in Filter.atTop, ∀ n : ℕ, 0 < n →
        D * ((Nat.divisors n).card : ℝ) ^ C₀ * (Real.log x) ^ C₀ ≤
          (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) *
            (Real.log x) ^ (C₀ + 1) := by
  let K := ⌈C₀⌉₊ + 1
  refine ⟨2 ^ K, ?_, ?_⟩
  · exact le_self_pow₀ (by decide) (Nat.succ_ne_zero _)
  have hC : C₀ ≤ (K : ℝ) := Nat.le_of_ceil_le (Nat.le_succ _)
  have hdiv (n : ℕ) (hn : 0 < n) :
      ((Nat.divisors n).card : ℝ) ^ C₀ ≤
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ K)) n : ℝ) := by
    have hτ : (1 : ℝ) ≤ ((Nat.divisors n).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
    exact (Real.rpow_le_rpow_of_exponent_le hτ hC).trans
      (by exact_mod_cast card_divisors_pow_le_zeta_pow K n hn)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 D)] with x hx n hn
  have hL : 0 < Real.log x := lt_of_lt_of_le zero_lt_one ((le_max_left 1 D).trans hx)
  have hDL : D ≤ Real.log x := (le_max_right 1 D).trans hx
  calc
    _ ≤ Real.log x * ((Nat.divisors n).card : ℝ) ^ C₀ * (Real.log x) ^ C₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDL (Real.rpow_nonneg (Nat.cast_nonneg _) C₀))
        (Real.rpow_nonneg hL.le C₀)
    _ ≤ Real.log x *
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ K)) n : ℝ) *
          (Real.log x) ^ C₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv n hn) hL.le)
        (Real.rpow_nonneg hL.le C₀)
    _ = _ := by rw [Real.rpow_add_one hL.ne']; ring

section
open Set

noncomputable def dickmanApproximation : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ)
    (fun _ => 1)
    (fun _ previous x =>
      1 - ∫ t in (1 : ℝ)..max 1 x, previous (t - 1) / max 1 t)

noncomputable def dickmanRho (x : ℝ) : ℝ :=
  if x < 0 then 0 else dickmanApproximation ⌈x⌉₊ x

theorem dickmanRho_analytic :
    (∀ x : ℝ, x < 0 → dickmanRho x = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, dickmanRho x = 1) ∧
    ContinuousOn dickmanRho (Set.Ici 0) ∧
    Measurable dickmanRho ∧
    (∀ x : ℝ, 1 < x →
      HasDerivAt dickmanRho (-(dickmanRho (x - 1) / x)) x) ∧
    (∀ x : ℝ, 0 ≤ dickmanRho x ∧ dickmanRho x ≤ 1) ∧
    AntitoneOn dickmanRho (Set.Ici 0) ∧
    (∀ x : ℝ, 0 ≤ x →
      x * dickmanRho x =
        ∫ t in max 0 (x - 1)..x, dickmanRho t) := by
  let core (x : ℝ) : ℝ := dickmanApproximation ⌈x⌉₊ x
  have continuous_approximation (n : ℕ) : Continuous (dickmanApproximation n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        have hk : Continuous (fun t : ℝ => dickmanApproximation n (t-1) / max 1 t) := by
          apply (ih.comp (continuous_id.sub continuous_const)).div
            (continuous_const.max continuous_id)
          intro t
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 t))
        have hp : Continuous (fun x : ℝ =>
            ∫ t in (1 : ℝ)..x, dickmanApproximation n (t-1) / max 1 t) :=
          (intervalIntegral.differentiable_integral_of_continuous hk).continuous
        exact continuous_const.sub (hp.comp (continuous_const.max continuous_id))
  have approximation_succ_eq (n : ℕ) {x : ℝ}
      (hx : x ≤ (n : ℝ)+1) : dickmanApproximation (n+1) x = dickmanApproximation n x := by
    induction n generalizing x with
    | zero => simp [dickmanApproximation, max_eq_left (by simpa using hx)]
    | succ n ih =>
        change (1 - ∫ t in (1 : ℝ)..max 1 x,
          dickmanApproximation (n+1) (t-1) / max 1 t) =
          1 - ∫ t in (1 : ℝ)..max 1 x, dickmanApproximation n (t-1) / max 1 t
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_max_left 1 x)] at ht
        have htop : max 1 x ≤ (n : ℝ)+2 := by
          apply max_le
          · linarith [Nat.cast_nonneg (α := ℝ) n]
          · push_cast at hx
            linarith
        change dickmanApproximation (n+1) (t-1) / max 1 t =
          dickmanApproximation n (t-1) / max 1 t
        rw [ih (x := t-1) (by linarith [ht.2])]
  have approximation_eq_of_le {m n : ℕ} (hmn : m ≤ n) {x : ℝ}
      (hx : x ≤ (m : ℝ)+1) : dickmanApproximation n x = dickmanApproximation m x := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
        have hmreal : (m : ℝ) ≤ n := by exact_mod_cast hmn
        rw [approximation_succ_eq n (by linarith), ih]
  have core_eq_approximation (n : ℕ) {x : ℝ}
      (hx : x ≤ (n : ℝ)+1) : core x = dickmanApproximation n x := by
    unfold core
    rcases le_total ⌈x⌉₊ n with h | h
    · exact (approximation_eq_of_le h (by linarith [Nat.le_ceil x])).symm
    · exact approximation_eq_of_le h hx
  have core_eq_one {x : ℝ} (hx : x ≤ 1) : core x = 1 := by
    simpa only [dickmanApproximation, Nat.rec_zero] using
      core_eq_approximation 0 (by simpa using hx)
  have continuous_core : Continuous core := by
    rw [continuous_iff_continuousAt]
    intro x
    let n : ℕ := ⌈x⌉₊+1
    have hx : x < (n : ℝ)+1 := by
      dsimp [n]
      push_cast
      linarith [Nat.le_ceil x]
    apply (continuous_approximation n).continuousAt.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact core_eq_approximation n hy.le
  have core_integral (x : ℝ) :
      core x = 1 - ∫ t in (1 : ℝ)..max 1 x, core (t-1) / max 1 t := by
    let n : ℕ := ⌈x⌉₊
    have hx : x ≤ (n : ℝ)+1 := by
      dsimp [n]
      linarith [Nat.le_ceil x]
    rw [core_eq_approximation (n+1) (by push_cast; linarith)]
    change (1 - ∫ t in (1 : ℝ)..max 1 x,
      dickmanApproximation n (t-1) / max 1 t) =
      1 - ∫ t in (1 : ℝ)..max 1 x, core (t-1) / max 1 t
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_max_left 1 x)] at ht
    have htop : max 1 x ≤ (n : ℝ)+1 :=
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx
    change dickmanApproximation n (t-1) / max 1 t = core (t-1) / max 1 t
    rw [core_eq_approximation n (x := t-1) (by linarith [ht.2])]
  have hasDerivAt_core {x : ℝ} (hx : 1 < x) :
      HasDerivAt core (-(core (x-1)/x)) x := by
    let k : ℝ → ℝ := fun t => core (t-1) / max 1 t
    have hk : Continuous k := by
      apply (continuous_core.comp (continuous_id.sub continuous_const)).div
        (continuous_const.max continuous_id)
      intro t
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 t))
    have hp := (intervalIntegral.integral_hasDerivAt_right
      (hk.intervalIntegrable 1 x) hk.aestronglyMeasurable.stronglyMeasurableAtFilter
      hk.continuousAt).const_sub 1
    have heq : core =ᶠ[𝓝 x] (fun y => 1 - ∫ t in (1 : ℝ)..y, k t) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simpa only [max_eq_right hy.le] using core_integral y
    simpa only [k, max_eq_right hx.le] using hp.congr_of_eventuallyEq heq
  have rho_of_neg {x : ℝ} (hx : x < 0) : dickmanRho x = 0 := by simp [dickmanRho, hx]
  have rho_eq_core {x : ℝ} (hx : 0 ≤ x) : dickmanRho x = core x := by
    simp [dickmanRho, core, not_lt.mpr hx]
  have rho_eq_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : dickmanRho x = 1 := by
    rw [rho_eq_core hx0, core_eq_one hx1]
  have hasDerivAt_rho {x : ℝ} (hx : 1 < x) :
      HasDerivAt dickmanRho (-(dickmanRho (x-1)/x)) x := by
    have heq : dickmanRho =ᶠ[𝓝 x] core := by
      filter_upwards [eventually_gt_nhds (show 0 < x by linarith)] with y hy
      exact rho_eq_core hy.le
    rw [rho_eq_core (by linarith)]
    exact (hasDerivAt_core hx).congr_of_eventuallyEq heq
  have core_renewal {x : ℝ} (hx : 1 ≤ x) :
      x * core x = ∫ t in x-1..x, core t := by
    have hderiv : ∀ t ∈ Ioo 1 x,
        HasDerivAt (fun t => t * core t) (core t-core (t-1)) t := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht.1)
      have hd : HasDerivAt (fun u : ℝ => u*core u)
          (1*core t+t*(-(core (t-1)/t))) t :=
        (hasDerivAt_id t).mul (hasDerivAt_core ht.1)
      have heq : 1*core t+t*(-(core (t-1)/t)) = core t-core (t-1) := by
        field_simp [ht0]
        ring
      rwa [heq] at hd
    have hshift : Continuous (fun t : ℝ => core (t-1)) :=
      continuous_core.comp (continuous_id.sub continuous_const)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (continuous_id.mul continuous_core).continuousOn hderiv
      ((continuous_core.sub hshift).intervalIntegrable 1 x)
    change (∫ t in (1 : ℝ)..x, core t-core (t-1)) = x*core x-1*core 1 at hFTC
    rw [intervalIntegral.integral_sub (continuous_core.intervalIntegrable 1 x)
      (hshift.intervalIntegrable 1 x),
      intervalIntegral.integral_comp_sub_right] at hFTC
    have hunit : (∫ t in (0 : ℝ)..1, core t) = 1 := by
      calc
        (∫ t in (0 : ℝ)..1, core t) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          exact core_eq_one ht.2
        _ = 1 := by simp
    have hleft : (∫ t in (0 : ℝ)..1, core t) + (∫ t in (1 : ℝ)..x, core t) =
        ∫ t in (0 : ℝ)..x, core t :=
      intervalIntegral.integral_add_adjacent_intervals
        (continuous_core.intervalIntegrable (0 : ℝ) 1)
        (continuous_core.intervalIntegrable 1 x)
    have hright : (∫ t in (0 : ℝ)..(x-1), core t) + (∫ t in (x-1)..x, core t) =
        ∫ t in (0 : ℝ)..x, core t :=
      intervalIntegral.integral_add_adjacent_intervals
        (continuous_core.intervalIntegrable (0 : ℝ) (x-1))
        (continuous_core.intervalIntegrable (x-1) x)
    simp only [sub_self, one_mul, core_eq_one (x := 1) le_rfl] at hFTC
    linarith
  have core_nonneg_upto (n : ℕ) :
      ∀ x : ℝ, x ≤ (n : ℝ)+1 → 0 ≤ core x := by
    induction n with
    | zero =>
        intro x hx
        rw [core_eq_one (by simpa using hx)]
        exact zero_le_one
    | succ n ih =>
        let a : ℝ := (n : ℝ)+1
        let b : ℝ := (n : ℝ)+2
        have ha : 0 < a := by dsimp [a]; positivity
        have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hab : a < b := by dsimp [a, b]; linarith
        have hb1 : 1 ≤ b := ha1.trans hab.le
        have hanti : AntitoneOn core (Icc a b) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
            continuous_core.continuousOn
            (f' := fun t => -(core (t-1)/t))
          · intro t ht
            rw [interior_Icc] at ht
            exact (hasDerivAt_core (lt_of_le_of_lt ha1 ht.1)).hasDerivWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            apply neg_nonpos.mpr
            apply div_nonneg
            · apply ih
              dsimp [b] at ht
              linarith [ht.2]
            · exact (lt_trans ha ht.1).le
        have hrenewal := core_renewal hb1
        have hbm1 : b-1 = a := by dsimp [a, b]; ring
        rw [hbm1] at hrenewal
        have hint : core b ≤ ∫ t in a..b, core t := by
          have hbound : (∫ _ in a..b, core b) ≤ ∫ t in a..b, core t :=
            intervalIntegral.integral_mono_on hab.le
            (intervalIntegrable_const (c := core b))
            (continuous_core.intervalIntegrable a b)
            (fun t ht => hanti ht ⟨hab.le, le_rfl⟩ ht.2)
          have hablen : b-a = 1 := by dsimp [a, b]; ring
          simpa only [intervalIntegral.integral_const, smul_eq_mul, hablen, one_mul]
            using hbound
        have hbnonneg : 0 ≤ core b := by
          have hprod : 0 ≤ a * core b := by
            rw [← hrenewal] at hint
            dsimp [a, b] at *
            nlinarith
          exact nonneg_of_mul_nonneg_right hprod ha
        intro x hx
        have hxb : x ≤ b := by
          dsimp [b]
          push_cast at hx
          linarith
        by_cases hxa : x ≤ a
        · exact ih x hxa
        · exact hbnonneg.trans (hanti ⟨(lt_of_not_ge hxa).le, hxb⟩
            ⟨hab.le, le_rfl⟩ hxb)
  have core_nonneg (x : ℝ) : 0 ≤ core x :=
    core_nonneg_upto ⌈x⌉₊ x (by linarith [Nat.le_ceil x])
  have core_antitone : Antitone core := by
    have hanti : AntitoneOn core (Ici 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
        continuous_core.continuousOn (f' := fun t => -(core (t-1)/t))
      · intro t ht
        rw [interior_Ici] at ht
        exact (hasDerivAt_core ht).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        change 1 < t at ht
        exact neg_nonpos.mpr (div_nonneg (core_nonneg _) (by linarith))
    intro x y hxy
    by_cases hy : y ≤ 1
    · rw [core_eq_one hy, core_eq_one (hxy.trans hy)]
    · by_cases hx : x ≤ 1
      · rw [core_eq_one hx, ← core_eq_one (x := 1) le_rfl]
        exact hanti (by simp) (le_of_not_ge hy) (le_of_not_ge hy)
      · exact hanti (le_of_not_ge hx) (le_of_not_ge hy) hxy
  have core_le_one (x : ℝ) : core x ≤ 1 := by
    by_cases hx : x ≤ 1
    · rw [core_eq_one hx]
    · simpa only [core_eq_one (x := 1) le_rfl] using
        core_antitone (show (1 : ℝ) ≤ x from le_of_not_ge hx)
  have rho_range (x : ℝ) : 0 ≤ dickmanRho x ∧ dickmanRho x ≤ 1 := by
    by_cases hx : x < 0
    · simp [rho_of_neg hx]
    · rw [rho_eq_core (le_of_not_gt hx)]
      exact ⟨core_nonneg x, core_le_one x⟩
  have antitoneOn_rho : AntitoneOn dickmanRho (Ici 0) := by
    intro x hx y hy hxy
    rw [rho_eq_core hx, rho_eq_core hy]
    exact core_antitone hxy
  have renewal {x : ℝ} (hx : 1 ≤ x) :
      x * dickmanRho x = ∫ t in x-1..x, dickmanRho t := by
    rw [rho_eq_core (by linarith), core_renewal hx]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show x-1 ≤ x by linarith)] at ht
    exact (rho_eq_core (by linarith [ht.1])).symm
  refine ⟨@rho_of_neg, fun x hx => rho_eq_one hx.1 hx.2,
    continuous_core.continuousOn.congr (fun _ hx => rho_eq_core hx),
    Measurable.ite measurableSet_Iio measurable_const continuous_core.measurable,
    @hasDerivAt_rho, rho_range, antitoneOn_rho, ?_⟩
  intro x hx
  by_cases hx1 : 1 ≤ x
  · simpa only [max_eq_right (sub_nonneg.mpr hx1)] using renewal hx1
  · have hxle : x ≤ 1 := (lt_of_not_ge hx1).le
    rw [rho_eq_one hx hxle, mul_one, max_eq_left (sub_nonpos.mpr hxle)]
    symm
    calc
      (∫ t in (0 : ℝ)..x, dickmanRho t) = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact rho_eq_one ht.1 (ht.2.trans hxle)
      _ = x := by simp

def dickmanRenewalPrefix (M : ℕ) : ℕ → Array ℚ :=
  Nat.rec (motive := fun _ => Array ℚ) #[1]
    (fun j G =>
      if M = 0 ∨ j < M then
        G.push 1
      else
        G.push
          ((∑ a ∈ Finset.Ico (j + 1 - M) (j + 1), G.getD a 1) /
            ((j : ℚ) + 1)))

def dickmanRenewalDyadicPrefix (p : ℤ) (M : ℕ) :
    ℕ → Array (ℚ × ℚ) :=
  Nat.rec (motive := fun _ => Array (ℚ × ℚ)) #[(1, 1)]
    (fun j G =>
      if M = 0 ∨ j < M then
        G.push (1, 1)
      else
        let lower : ℚ :=
          (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
            (G.getD a (1, 1)).1) / ((j : ℚ) + 1)
        let upper : ℚ :=
          (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
            (G.getD a (1, 1)).2) / ((j : ℚ) + 1)
        G.push ((lower.toDyadic p).toRat,
          -(((-upper).toDyadic p).toRat)))

theorem renewalPrefix_size (M J : ℕ) :
    (dickmanRenewalPrefix M J).size = J + 1 := by
  induction J with
  | zero => simp [dickmanRenewalPrefix]
  | succ J ih =>
      change (if M = 0 ∨ J < M then (dickmanRenewalPrefix M J).push 1
        else (dickmanRenewalPrefix M J).push _).size = _
      split <;> simp only [Array.size_push, ih]

theorem renewalPrefix_get_prefix_default (M i J : ℕ) (fallback : ℚ)
    (hi : i ≤ J) :
    (dickmanRenewalPrefix M J).getD i fallback =
      (dickmanRenewalPrefix M i).getD i fallback := by
  induction J generalizing i with
  | zero =>
      obtain rfl : i = 0 := by omega
      rfl
  | succ J ih =>
      by_cases hiJ : i ≤ J
      · have hne : i ≠ J + 1 := by omega
        change (if M = 0 ∨ J < M then (dickmanRenewalPrefix M J).push 1
          else (dickmanRenewalPrefix M J).push _).getD i fallback = _
        split <;>
          simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
            renewalPrefix_size, ite_eq_right hne] using ih i hiJ
      · obtain rfl : i = J + 1 := by omega
        rfl

theorem renewalPrefix_get_prefix (M i J : ℕ) (hi : i ≤ J) :
    (dickmanRenewalPrefix M J).getD i 1 =
      (dickmanRenewalPrefix M i).getD i 1 :=
  renewalPrefix_get_prefix_default M i J 1 hi

theorem renewalPrefix_get_succ (M j : ℕ) :
    (dickmanRenewalPrefix M (j + 1)).getD (j + 1) 1 =
      if M = 0 ∨ j < M then 1 else
        (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
          (dickmanRenewalPrefix M j).getD a 1) / ((j : ℚ) + 1) := by
  change
    (let G := dickmanRenewalPrefix M j
     if M = 0 ∨ j < M then G.push 1 else
       G.push ((∑ a ∈ Finset.Ico (j + 1 - M) (j + 1), G.getD a 1) /
         ((j : ℚ) + 1))).getD (j + 1) 1 = _
  split <;> simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
    renewalPrefix_size, ite_true, Option.getD_some]

theorem renewalPrefix_step (M j : ℕ) :
    (dickmanRenewalPrefix M (j + 1)).getD (j + 1) 1 =
      if M = 0 ∨ j < M then 1 else
        (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
          (dickmanRenewalPrefix M a).getD a 1) / ((j : ℚ) + 1) := by
  rw [renewalPrefix_get_succ]
  by_cases h : M = 0 ∨ j < M
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    exact renewalPrefix_get_prefix M a j (by
      have := (Finset.mem_Ico.mp ha).2
      omega)

theorem renewalPrefix_initial (M j : ℕ) (hj : j ≤ M) :
    (dickmanRenewalPrefix M j).getD j 1 = 1 := by
  cases j with
  | zero => simp [dickmanRenewalPrefix]
  | succ j =>
      rw [renewalPrefix_step]
      exact ite_eq_left (Or.inr (by omega))

theorem renewalPrefix_recurrence (M j : ℕ) (hM : 0 < M) (hj : M ≤ j) :
    (dickmanRenewalPrefix M (j + 1)).getD (j + 1) 1 =
      (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
        (dickmanRenewalPrefix M a).getD a 1) / ((j : ℚ) + 1) := by
  rw [renewalPrefix_step, ite_eq_right (by omega)]

theorem renewalPrefix_recurrence_at (M j : ℕ) (hM : 0 < M) (hj : M < j) :
    (dickmanRenewalPrefix M j).getD j 1 =
      (∑ a ∈ Finset.Ico (j - M) j,
        (dickmanRenewalPrefix M a).getD a 1) / (j : ℚ) := by
  cases j with
  | zero => omega
  | succ j =>
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
        renewalPrefix_recurrence M j hM (by omega)

theorem renewalPrefix_pos_le_one (M j : ℕ) :
    0 < (dickmanRenewalPrefix M j).getD j 1 ∧
      (dickmanRenewalPrefix M j).getD j 1 ≤ 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      cases j with
      | zero => norm_num [dickmanRenewalPrefix]
      | succ j =>
          simp only [renewalPrefix_step]
          split_ifs with hinit
          · norm_num
          · have hM : 0 < M := by omega
            have hMj : M ≤ j := by omega
            have hden : (0 : ℚ) < (j : ℚ) + 1 := by positivity
            have hsumpos :
                (0 : ℚ) < ∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
                  (dickmanRenewalPrefix M a).getD a 1 := by
              apply Finset.sum_pos
              · intro a ha
                exact (ih a (Finset.mem_Ico.mp ha).2).1
              · refine ⟨j, ?_⟩
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have hcard : (Finset.Ico (j + 1 - M) (j + 1)).card = M := by
              rw [Nat.card_Ico]
              omega
            have hsumle :
                (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
                  (dickmanRenewalPrefix M a).getD a 1) ≤ (M : ℚ) := by
              calc
                _ ≤ ∑ _a ∈ Finset.Ico (j + 1 - M) (j + 1), (1 : ℚ) := by
                  apply Finset.sum_le_sum
                  intro a ha
                  exact (ih a (Finset.mem_Ico.mp ha).2).2
                _ = (M : ℚ) := by simp [hcard]
            have hMden : (M : ℚ) ≤ (j : ℚ) + 1 := by
              exact_mod_cast (show M ≤ j + 1 by omega)
            exact ⟨div_pos hsumpos hden, (div_le_one hden).2 (hsumle.trans hMden)⟩

theorem renewalPrefix_dickman_le (M : ℕ) (hM : 0 < M) (j : ℕ) :
    dickmanRho ((j : ℝ) / (M : ℝ)) ≤
      ((dickmanRenewalPrefix M j).getD j 1 : ℝ) := by
  obtain ⟨_, _, _, _, _, hshape, hanti, hrenewal⟩ := dickmanRho_analytic
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      by_cases hj : j ≤ M
      · rw [renewalPrefix_initial M j hj]
        simpa using (hshape ((j : ℝ) / (M : ℝ))).2
      · have hMj : M < j := by omega
        have hjr : (0 : ℝ) < j := by exact_mod_cast (lt_trans hM hMj)
        rw [renewalPrefix_recurrence_at M j hM hMj]
        push_cast
        apply (le_div_iff₀ hjr).2
        have hleft : ((j - M : ℕ) : ℝ) / (M : ℝ) =
            (j : ℝ) / (M : ℝ) - 1 := by
          rw [Nat.cast_sub hMj.le, sub_div, div_self hMr.ne']
        have hunit : (1 : ℝ) ≤ (j : ℝ) / (M : ℝ) := by
          apply (le_div_iff₀ hMr).2
          simpa using (show (M : ℝ) ≤ j by exact_mod_cast hMj.le)
        have hrenew := hrenewal ((j : ℝ) / (M : ℝ)) (by positivity)
        rw [max_eq_right (sub_nonneg.mpr hunit)] at hrenew
        calc
          dickmanRho ((j : ℝ) / (M : ℝ)) * (j : ℝ) =
              ∫ x in ((j - M : ℕ) : ℝ)..(j : ℝ),
                dickmanRho (x / (M : ℝ)) := by
            rw [intervalIntegral.integral_comp_div dickmanRho hMr.ne', smul_eq_mul,
              hleft, ← hrenew]
            field_simp
          _ ≤ ∑ a ∈ Finset.Ico (j - M) j, dickmanRho ((a : ℝ) / (M : ℝ)) := by
            apply AntitoneOn.integral_le_sum_Ico (Nat.sub_le j M)
            intro x hx y hy hxy
            exact hanti
              (div_nonneg ((Nat.cast_nonneg (j - M)).trans hx.1) hMr.le)
              (div_nonneg ((Nat.cast_nonneg (j - M)).trans hy.1) hMr.le)
              (div_le_div_of_nonneg_right hxy hMr.le)
          _ ≤ ∑ a ∈ Finset.Ico (j - M) j,
              ((dickmanRenewalPrefix M a).getD a 1 : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            exact ih a (Finset.mem_Ico.mp ha).2

theorem renewalPrefix_scaled (M n : ℕ) (hM : 0 < M) (hn : M ≤ n) :
    (n : ℚ) * (dickmanRenewalPrefix M n).getD n 1 =
      ∑ a ∈ Finset.Ico (n - M) n, (dickmanRenewalPrefix M a).getD a 1 := by
  let R : ℕ → ℚ := fun j => (dickmanRenewalPrefix M j).getD j 1
  change (n : ℚ) * R n = ∑ a ∈ Finset.Ico (n - M) n, R a
  have hinit : ∀ j, j ≤ M → R j = 1 := fun j hj => renewalPrefix_initial M j hj
  rcases eq_or_lt_of_le hn with hEq | hlt
  · subst n
    rw [hinit M le_rfl, mul_one, Nat.sub_self]
    symm
    calc
      (∑ a ∈ Finset.Ico 0 M, R a) = ∑ _a ∈ Finset.Ico 0 M, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hinit a (le_of_lt (Finset.mem_Ico.mp ha).2)
      _ = (M : ℚ) := by simp
  · have hr := renewalPrefix_recurrence_at M n hM hlt
    change R n = (∑ a ∈ Finset.Ico (n - M) n, R a) / (n : ℚ) at hr
    have hn0 : (n : ℚ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    calc
      (n : ℚ) * R n = R n * (n : ℚ) := mul_comm _ _
      _ = ∑ a ∈ Finset.Ico (n - M) n, R a := (eq_div_iff hn0).mp hr

theorem renewalPrefix_sliding (M n : ℕ) (hM : 0 < M) (hn : M ≤ n) :
    ((n : ℚ) + 1) *
        ((dickmanRenewalPrefix M n).getD n 1 -
          (dickmanRenewalPrefix M (n + 1)).getD (n + 1) 1) =
      (dickmanRenewalPrefix M (n - M)).getD (n - M) 1 := by
  let R : ℕ → ℚ := fun j => (dickmanRenewalPrefix M j).getD j 1
  change ((n : ℚ) + 1) * (R n - R (n + 1)) = R (n - M)
  have h₁ := renewalPrefix_scaled M n hM hn
  have h₂ := renewalPrefix_scaled M (n + 1) hM (by omega)
  change (n : ℚ) * R n = ∑ a ∈ Finset.Ico (n - M) n, R a at h₁
  change ((n + 1 : ℕ) : ℚ) * R (n + 1) =
    ∑ a ∈ Finset.Ico (n + 1 - M) (n + 1), R a at h₂
  have ht := Finset.sum_Ico_succ_top (show n + 1 - M ≤ n by omega) R
  have hb := Finset.sum_eq_sum_Ico_succ_bot (show n - M < n by omega) R
  have hshift : n + 1 - M = n - M + 1 := by omega
  rw [hshift] at h₂ ht
  simp only [Nat.cast_add, Nat.cast_one] at h₂
  linear_combination h₁ - h₂ - ht + hb

theorem renewalPrefix_antitone (M : ℕ) (hM : 0 < M) :
    Antitone (fun j => (dickmanRenewalPrefix M j).getD j 1) := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_cases hn : n < M
  · rw [renewalPrefix_initial M (n + 1) (by omega),
      renewalPrefix_initial M n (by omega)]
  · have hslide := renewalPrefix_sliding M n hM (by omega)
    have hd :
        0 ≤ ((n : ℚ) + 1) *
          ((dickmanRenewalPrefix M n).getD n 1 -
            (dickmanRenewalPrefix M (n + 1)).getD (n + 1) 1) := by
      rw [hslide]
      exact (renewalPrefix_pos_le_one M (n - M)).1.le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hd (by positivity))

theorem renewalPrefix_block_step (M : ℕ) (hM : 0 < M) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) *
        (dickmanRenewalPrefix M ((k + 1) * M)).getD ((k + 1) * M) 1 ≤
      (dickmanRenewalPrefix M (k * M)).getD (k * M) 1 := by
  let R : ℕ → ℚ := fun j => (dickmanRenewalPrefix M j).getD j 1
  change ((k + 1 : ℕ) : ℚ) * R ((k + 1) * M) ≤ R (k * M)
  have hanti : Antitone R := renewalPrefix_antitone M hM
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hN : (k + 1) * M = k * M + M := by
    simp only [Nat.add_mul, Nat.one_mul]
  have hs := renewalPrefix_scaled M ((k + 1) * M) hM (by omega)
  change (((k + 1) * M : ℕ) : ℚ) * R ((k + 1) * M) =
    ∑ a ∈ Finset.Ico ((k + 1) * M - M) ((k + 1) * M), R a at hs
  have hlo : (k + 1) * M - M = k * M := by omega
  rw [hlo] at hs
  have hcard : (Finset.Ico (k * M) ((k + 1) * M)).card = M := by
    rw [Nat.card_Ico, hN]
    omega
  have hsum : (∑ a ∈ Finset.Ico (k * M) ((k + 1) * M), R a) ≤
      (M : ℚ) * R (k * M) := by
    calc
      (∑ a ∈ Finset.Ico (k * M) ((k + 1) * M), R a) ≤
          ∑ _a ∈ Finset.Ico (k * M) ((k + 1) * M), R (k * M) :=
        Finset.sum_le_sum fun a ha => hanti (Finset.mem_Ico.mp ha).1
      _ = (M : ℚ) * R (k * M) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ hMpos).mp
  calc
    (M : ℚ) * (((k + 1 : ℕ) : ℚ) * R ((k + 1) * M)) =
        (((k + 1) * M : ℕ) : ℚ) * R ((k + 1) * M) := by
      push_cast
      ring
    _ = ∑ a ∈ Finset.Ico (k * M) ((k + 1) * M), R a := hs
    _ ≤ (M : ℚ) * R (k * M) := hsum

theorem renewalPrefix_factorial (M : ℕ) (hM : 0 < M) (k : ℕ) :
    (dickmanRenewalPrefix M (k * M)).getD (k * M) 1 ≤ (k.factorial : ℚ)⁻¹ := by
  let R : ℕ → ℚ := fun j => (dickmanRenewalPrefix M j).getD j 1
  have hfact : ∀ k, R (k * M) ≤ 1 / (Nat.factorial k : ℚ) := by
    intro k
    induction k with
    | zero =>
        have hzero : R 0 = 1 := renewalPrefix_initial M 0 (Nat.zero_le M)
        simpa using hzero.le
    | succ k ih =>
        have hkpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
        have hb : ((k + 1 : ℕ) : ℚ) * R ((k + 1) * M) ≤ R (k * M) :=
          renewalPrefix_block_step M hM k
        calc
          R ((k + 1) * M) ≤ R (k * M) / ((k + 1 : ℕ) : ℚ) :=
            (le_div_iff₀' hkpos).2 hb
          _ ≤ (1 / (Nat.factorial k : ℚ)) / ((k + 1 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_right ih hkpos.le
          _ = 1 / (Nat.factorial (k + 1) : ℚ) := by
            simp [Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, mul_comm]
  simpa only [one_div] using hfact k

theorem dickmanRenewalPrefix_encloses (M : ℕ) (hM : 2 ≤ M) :
    let R : ℕ → ℚ := fun j => (dickmanRenewalPrefix M j).getD j 1
    (∀ j : ℕ, 0 < R j ∧
      dickmanRho ((j : ℝ) / (M : ℝ)) ≤ (R j : ℝ) ∧ R j ≤ 1) ∧
      Antitone R ∧
      (∀ k : ℕ, R (k * M) ≤ (k.factorial : ℚ)⁻¹) := by
  intro R
  have hMpos : 0 < M := by omega
  refine ⟨?_, renewalPrefix_antitone M hMpos, renewalPrefix_factorial M hMpos⟩
  intro j
  obtain ⟨hpos, hle⟩ := renewalPrefix_pos_le_one M j
  exact ⟨hpos, renewalPrefix_dickman_le M hMpos j, hle⟩

theorem renewalDyadicPrefix_size (p : ℤ) (M J : ℕ) :
    (dickmanRenewalDyadicPrefix p M J).size = J + 1 := by
  induction J with
  | zero => simp [dickmanRenewalDyadicPrefix]
  | succ J ih =>
      change (if M = 0 ∨ J < M then (dickmanRenewalDyadicPrefix p M J).push (1, 1)
        else (dickmanRenewalDyadicPrefix p M J).push _).size = _
      split <;> simp only [Array.size_push, ih]

theorem renewalDyadicPrefix_get_prefix (p : ℤ) (M i J : ℕ)
    (hi : i ≤ J) :
    (dickmanRenewalDyadicPrefix p M J).getD i (1, 1) =
      (dickmanRenewalDyadicPrefix p M i).getD i (1, 1) := by
  induction J generalizing i with
  | zero =>
      obtain rfl : i = 0 := by omega
      rfl
  | succ J ih =>
      by_cases hiJ : i ≤ J
      · have hne : i ≠ J + 1 := by omega
        change (if M = 0 ∨ J < M then (dickmanRenewalDyadicPrefix p M J).push (1, 1)
          else (dickmanRenewalDyadicPrefix p M J).push _).getD i (1, 1) = _
        split <;>
          simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
            renewalDyadicPrefix_size, ite_eq_right hne] using ih i hiJ
      · obtain rfl : i = J + 1 := by omega
        rfl

theorem renewalDyadicPrefix_get_succ (p : ℤ) (M j : ℕ) :
    (dickmanRenewalDyadicPrefix p M (j + 1)).getD (j + 1) (1, 1) =
      if M = 0 ∨ j < M then (1, 1) else
        let G := dickmanRenewalDyadicPrefix p M j
        let lower : ℚ :=
          (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
            (G.getD a (1, 1)).1) / ((j : ℚ) + 1)
        let upper : ℚ :=
          (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
            (G.getD a (1, 1)).2) / ((j : ℚ) + 1)
        ((lower.toDyadic p).toRat, -(((-upper).toDyadic p).toRat)) := by
  change
    (let G := dickmanRenewalDyadicPrefix p M j
     if M = 0 ∨ j < M then G.push (1, 1) else
       let lower : ℚ :=
         (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1), (G.getD a (1, 1)).1) /
           ((j : ℚ) + 1)
       let upper : ℚ :=
         (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1), (G.getD a (1, 1)).2) /
           ((j : ℚ) + 1)
       G.push ((lower.toDyadic p).toRat,
         -(((-upper).toDyadic p).toRat))).getD (j + 1) (1, 1) = _
  split <;> simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
    renewalDyadicPrefix_size, ite_true, Option.getD_some]

theorem renewalDyadicPrefix_initial (p : ℤ) (M j : ℕ)
    (hj : j ≤ M) :
    (dickmanRenewalDyadicPrefix p M j).getD j (1, 1) = (1, 1) := by
  cases j with
  | zero => simp [dickmanRenewalDyadicPrefix]
  | succ j =>
      rw [renewalDyadicPrefix_get_succ, ite_eq_left (Or.inr (by omega))]

theorem renewalDyadicPrefix_recurrence (p : ℤ) (M j : ℕ)
    (hM : 0 < M) (hj : M ≤ j) :
    (dickmanRenewalDyadicPrefix p M (j + 1)).getD (j + 1) (1, 1) =
      let lower : ℚ :=
        (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
          ((dickmanRenewalDyadicPrefix p M a).getD a (1, 1)).1) /
          ((j : ℚ) + 1)
      let upper : ℚ :=
        (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
          ((dickmanRenewalDyadicPrefix p M a).getD a (1, 1)).2) /
          ((j : ℚ) + 1)
      ((lower.toDyadic p).toRat, -(((-upper).toDyadic p).toRat)) := by
  rw [renewalDyadicPrefix_get_succ, ite_eq_right (by omega)]
  dsimp only
  have hL :
      (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
        ((dickmanRenewalDyadicPrefix p M j).getD a (1, 1)).1) =
      ∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
        ((dickmanRenewalDyadicPrefix p M a).getD a (1, 1)).1 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [renewalDyadicPrefix_get_prefix p M a j
      (by have := (Finset.mem_Ico.mp ha).2; omega)]
  have hU :
      (∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
        ((dickmanRenewalDyadicPrefix p M j).getD a (1, 1)).2) =
      ∑ a ∈ Finset.Ico (j + 1 - M) (j + 1),
        ((dickmanRenewalDyadicPrefix p M a).getD a (1, 1)).2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [renewalDyadicPrefix_get_prefix p M a j
      (by have := (Finset.mem_Ico.mp ha).2; omega)]
  simp only [hL, hU]

theorem renewal_dyadic_round_error (p : ℤ) (q : ℚ) :
    0 ≤ q - (q.toDyadic p).toRat ∧
      q - (q.toDyadic p).toRat < (2 : ℚ) ^ (-p) := by
  have hlo := Rat.toRat_toDyadic_le (x := q) (prec := p)
  have hhi := Rat.lt_toRat_toDyadic_add (x := q) (prec := p)
  rw [Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hhi
  norm_num only [Int.cast_one, one_mul] at hhi
  constructor <;> linarith

theorem renewalDyadicPrefix_encloses (p : ℤ) (M : ℕ) (hM : 0 < M) :
    let R : ℕ → ℚ := fun j => (dickmanRenewalPrefix M j).getD j 1
    let I : ℕ → ℚ × ℚ := fun j =>
      (dickmanRenewalDyadicPrefix p M j).getD j (1, 1)
    let ε : ℚ := (2 : ℚ) ^ (-p)
    ∀ j : ℕ, (I j).1 ≤ R j ∧ R j ≤ (I j).2 ∧
      R j - (I j).1 ≤ (j : ℚ) * ε ∧
      (I j).2 - R j ≤ (j : ℚ) * ε := by
  intro R I ε j
  have hε : 0 < ε := by dsimp only [ε]; positivity
  induction j using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [R, I, dickmanRenewalPrefix, dickmanRenewalDyadicPrefix]
      | succ j =>
          by_cases hjM : j < M
          · have hR : R (j + 1) = 1 := renewalPrefix_initial M (j + 1) (by omega)
            have hI : I (j + 1) = (1, 1) :=
              renewalDyadicPrefix_initial p M (j + 1) (by omega)
            rw [hR, hI]
            simp only [sub_self, le_refl, true_and]
            constructor <;> positivity
          · let S := Finset.Ico (j + 1 - M) (j + 1)
            let lower : ℚ := (∑ a ∈ S, (I a).1) / ((j : ℚ) + 1)
            let upper : ℚ := (∑ a ∈ S, (I a).2) / ((j : ℚ) + 1)
            have hden : 0 < (j : ℚ) + 1 := by positivity
            have hcard : S.card = M := by
              dsimp only [S]
              rw [Nat.card_Ico]
              omega
            have hMj : (M : ℚ) ≤ (j : ℚ) + 1 := by
              exact_mod_cast (show M ≤ j + 1 by omega)
            have hprev (a : ℕ) (ha : a ∈ S) :=
              ih a (Finset.mem_Ico.mp ha).2
            have hRa : R (j + 1) = (∑ a ∈ S, R a) / ((j : ℚ) + 1) := by
              simpa only [R, S] using
                renewalPrefix_recurrence M j hM (by omega)
            have hIa : I (j + 1) =
                ((lower.toDyadic p).toRat, -(((-upper).toDyadic p).toRat)) := by
              simpa only [I, lower, upper, S] using
                renewalDyadicPrefix_recurrence p M j hM (by omega)
            have hl : lower ≤ R (j + 1) := by
              rw [hRa]
              exact div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun a ha => (hprev a ha).1) hden.le
            have hu : R (j + 1) ≤ upper := by
              rw [hRa]
              exact div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun a ha => (hprev a ha).2.1) hden.le
            have havg (A B : ℕ → ℚ)
                (h : ∀ a ∈ S, A a - B a ≤ (j : ℚ) * ε) :
                (∑ a ∈ S, A a) / ((j : ℚ) + 1) -
                  (∑ a ∈ S, B a) / ((j : ℚ) + 1) ≤ (j : ℚ) * ε := by
              rw [← sub_div, ← Finset.sum_sub_distrib]
              apply (div_le_iff₀ hden).2
              calc
                (∑ a ∈ S, (A a - B a)) ≤ ∑ _a ∈ S, (j : ℚ) * ε :=
                  Finset.sum_le_sum h
                _ = (M : ℚ) * ((j : ℚ) * ε) := by simp [hcard, nsmul_eq_mul]
                _ ≤ ((j : ℚ) + 1) * ((j : ℚ) * ε) :=
                  mul_le_mul_of_nonneg_right hMj (by positivity)
                _ = ((j : ℚ) * ε) * ((j : ℚ) + 1) := by ring
            have hleIndex (a : ℕ) (ha : a ∈ S) :
                (a : ℚ) * ε ≤ (j : ℚ) * ε := by
              apply mul_le_mul_of_nonneg_right _ hε.le
              exact_mod_cast (show a ≤ j from Nat.lt_succ_iff.mp
                (Finset.mem_Ico.mp ha).2)
            have hel : R (j + 1) - lower ≤ (j : ℚ) * ε := by
              rw [hRa]
              exact havg R (fun a => (I a).1) fun a ha =>
                (hprev a ha).2.2.1.trans (hleIndex a ha)
            have heu : upper - R (j + 1) ≤ (j : ℚ) * ε := by
              rw [hRa]
              exact havg (fun a => (I a).2) R fun a ha =>
                (hprev a ha).2.2.2.trans (hleIndex a ha)
            have hrl : 0 ≤ lower - (lower.toDyadic p).toRat ∧
                lower - (lower.toDyadic p).toRat < ε :=
              renewal_dyadic_round_error p lower
            have hru : 0 ≤ -upper - ((-upper).toDyadic p).toRat ∧
                -upper - ((-upper).toDyadic p).toRat < ε :=
              renewal_dyadic_round_error p (-upper)
            rw [hIa]
            simp only [Nat.cast_add, Nat.cast_one]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hrl.1, hrl.2, hru.1, hru.2]

end

section
open Set

theorem dickmanRho_scaled_shape (z : ℝ) (hz : 0 < z) :
    let scaled (t : ℝ) : ℝ := dickmanRho (t / z)
    let scaledD (t : ℝ) : ℝ :=
      if t ≤ z then 0 else -(scaled (t - z) / t)
    let scaledDD (t : ℝ) : ℝ :=
      if t ≤ z then 0 else
        if t ≤ 2 * z then 1 / t ^ 2 else
          scaled (t - z) / t ^ 2 + scaled (t - 2 * z) / (t * (t - z))
    let kernel (t : ℝ) : ℝ := scaled (t - z) / t
    let kernelD (t : ℝ) : ℝ :=
      scaledD (t - z) / t - scaled (t - z) / t ^ 2
    let kernelDD (t : ℝ) : ℝ :=
      scaledDD (t - z) / t - 2 * scaledD (t - z) / t ^ 2 +
        2 * scaled (t - z) / t ^ 3
    ContinuousOn scaled (Ici 0) ∧
      (∀ t : ℝ, z < t → HasDerivAt scaled (-(kernel t)) t) ∧
      (∀ t : ℝ, 0 < t → t ≠ z → HasDerivAt scaled (scaledD t) t) ∧
      (∀ t : ℝ, t ≠ z → t ≠ 2 * z →
        HasDerivAt scaledD (scaledDD t) t) ∧
      (∀ t : ℝ, 0 ≤ scaledDD t ∧ scaledDD t ≤ 1 / z ^ 2) ∧
      ContinuousOn kernel (Ici z) ∧
      (∀ t : ℝ, z < t → t ≠ 2 * z →
        HasDerivAt kernel (kernelD t) t) ∧
      (∀ t : ℝ, z < t → t ≠ 2 * z → t ≠ 3 * z →
        HasDerivAt kernelD (kernelDD t) t) ∧
      (∀ t : ℝ, z ≤ t → 0 ≤ kernelDD t ∧ kernelDD t ≤ 6 / z ^ 3) := by
  intro scaled scaledD scaledDD kernel kernelD kernelDD
  obtain ⟨_, hinit, continuousOn_rho, _, hdelay, hrange, _, _⟩ := dickmanRho_analytic
  have scaled_eq_one {t : ℝ} (ht0 : 0 ≤ t) (htz : t ≤ z) :
      scaled t = 1 :=
    hinit _ ⟨div_nonneg ht0 hz.le, (div_le_one hz).2 htz⟩
  have scaled_nonneg (t : ℝ) : 0 ≤ scaled t := (hrange _).1
  have scaled_le_one (t : ℝ) : scaled t ≤ 1 := (hrange _).2
  have continuousOn_scaled : ContinuousOn scaled (Ici 0) := by
    apply continuousOn_rho.comp (continuous_id.div_const z).continuousOn
    intro t ht
    exact div_nonneg ht hz.le
  have hasDerivAt_scaled_of_lt {t : ℝ}
      (ht0 : 0 < t) (htz : t < z) : HasDerivAt scaled 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds htz] with u hu0 huz
    exact scaled_eq_one hu0.le huz.le
  have hasDerivAt_scaled {t : ℝ} (hzt : z < t) :
      HasDerivAt scaled (-(scaled (t-z)/t)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (hz.trans hzt)
    have hz0 : z ≠ 0 := ne_of_gt hz
    have harg : 1 < t/z := (one_lt_div hz).2 hzt
    have harg' : t/z-1 = (t-z)/z := by field_simp [hz0]
    have hd : HasDerivAt scaled
        (-(dickmanRho (t/z-1)/(t/z))*(1/z)) t := by
      simpa only [scaled, Function.comp_def, id_eq] using!
        (hdelay _ harg).comp t ((hasDerivAt_id t).div_const z)
    have heq : -(dickmanRho (t/z-1)/(t/z))*(1/z) = -(scaled (t-z)/t) := by
      dsimp [scaled]
      rw [harg']
      field_simp [ht0, hz0]
    rwa [heq] at hd
  have hasDerivAt_scaledD_value {t : ℝ}
      (ht0 : 0 < t) (htz : t ≠ z) :
      HasDerivAt scaled (scaledD t) t := by
    rcases lt_or_gt_of_ne htz with htz | hzt
    · simpa [scaledD, htz.le] using hasDerivAt_scaled_of_lt ht0 htz
    · simpa [scaledD, not_le.mpr hzt] using hasDerivAt_scaled hzt
  have scaledD_bounds {t : ℝ} :
      0 ≤ -scaledD t ∧ -scaledD t ≤ 1/z := by
    by_cases htz : t ≤ z
    · simp only [scaledD, ite_eq_left htz, neg_zero]
      exact ⟨le_rfl, by positivity⟩
    · have hzt : z < t := lt_of_not_ge htz
      simp only [scaledD, ite_eq_right htz, neg_neg]
      constructor
      · exact div_nonneg (scaled_nonneg _) (hz.trans hzt).le
      · calc
          scaled (t-z)/t ≤ 1/t :=
            div_le_div_of_nonneg_right (scaled_le_one _) (hz.trans hzt).le
          _ ≤ 1/z := div_le_div_of_nonneg_left zero_le_one hz hzt.le
  have scaledD_eq_neg_inv {t : ℝ}
      (hzt : z < t) (ht2z : t < 2*z) : scaledD t = -(1/t) := by
    dsimp only [scaledD]
    rw [ite_eq_right (not_le.mpr hzt),
      scaled_eq_one (by linarith) (by linarith)]
  have hasDerivAt_scaledDD_value {t : ℝ}
      (htz : t ≠ z) (ht2z : t ≠ 2*z) :
      HasDerivAt scaledD (scaledDD t) t := by
    rcases lt_or_gt_of_ne htz with htz | hzt
    · have heq : scaledD =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds htz] with u hu
        simp [scaledD, hu.le]
      simpa [scaledDD, htz.le] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have ht0 : t ≠ 0 := ne_of_gt (hz.trans hzt)
      rcases lt_or_gt_of_ne ht2z with ht2z | h2zt
      · have heq : scaledD =ᶠ[𝓝 t] fun u => -(1/u) := by
          filter_upwards [eventually_gt_nhds hzt, eventually_lt_nhds ht2z]
            with u huz hu2z
          exact scaledD_eq_neg_inv huz hu2z
        have hd := ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0).neg
        have hderivValue : -((0*t-1*1)/t ^ 2) = scaledDD t := by
          simp only [scaledDD, ite_eq_right (not_le.mpr hzt), ite_eq_left ht2z.le]
          ring
        simpa only [id_eq, hderivValue] using hd.congr_of_eventuallyEq heq
      · have htmz : z < t-z := by linarith
        have htmz0 : t-z ≠ 0 := ne_of_gt (hz.trans htmz)
        have heq : scaledD =ᶠ[𝓝 t] fun u => -(scaled (u-z)/u) := by
          filter_upwards [eventually_gt_nhds hzt] with u hu
          simp [scaledD, not_le.mpr hu]
        have hd := (((hasDerivAt_scaled htmz).comp_sub_const t z).div
          (hasDerivAt_id t) ht0).neg
        have hderivValue :
            -((-(scaled (t-z-z)/(t-z))*t-scaled (t-z)*1)/t ^ 2) =
              scaledDD t := by
          simp only [scaledDD, ite_eq_right (not_le.mpr hzt), ite_eq_right (not_le.mpr h2zt)]
          have heqarg : t-z-z = t-2*z := by ring
          rw [heqarg]
          field_simp [ht0, htmz0]
          ring
        simpa only [id_eq, hderivValue] using hd.congr_of_eventuallyEq heq
  have scaledDD_bounds {t : ℝ} :
      0 ≤ scaledDD t ∧ scaledDD t ≤ 1/z ^ 2 := by
    by_cases htz : t ≤ z
    · simp only [scaledDD, ite_eq_left htz]
      exact ⟨le_rfl, by positivity⟩
    · have hzt : z < t := lt_of_not_ge htz
      have ht0 : 0 < t := hz.trans hzt
      by_cases ht2z : t ≤ 2*z
      · simp only [scaledDD, ite_eq_right htz, ite_eq_left ht2z]
        constructor
        · positivity
        · apply div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hz)
          nlinarith
      · have h2zt : 2*z < t := lt_of_not_ge ht2z
        have htmz : z < t-z := by linarith
        have htmz0 : 0 < t-z := hz.trans htmz
        simp only [scaledDD, ite_eq_right htz, ite_eq_right ht2z]
        constructor
        · exact add_nonneg
            (div_nonneg (scaled_nonneg _) (sq_nonneg t))
            (div_nonneg (scaled_nonneg _) (mul_nonneg ht0.le htmz0.le))
        · have hfirst : scaled (t-z)/t ^ 2 ≤ 1/(4*z ^ 2) := by
            calc
              scaled (t-z)/t ^ 2 ≤ 1/t ^ 2 :=
                div_le_div_of_nonneg_right (scaled_le_one _) (sq_nonneg t)
              _ ≤ 1/(4*z ^ 2) := by
                apply div_le_div_of_nonneg_left zero_le_one (by positivity)
                nlinarith
          have hsecond : scaled (t-2*z)/(t*(t-z)) ≤ 1/(2*z ^ 2) := by
            calc
              scaled (t-2*z)/(t*(t-z)) ≤ 1/(t*(t-z)) :=
                div_le_div_of_nonneg_right (scaled_le_one _)
                  (mul_nonneg ht0.le htmz0.le)
              _ ≤ 1/(2*z ^ 2) := by
                apply div_le_div_of_nonneg_left zero_le_one (by positivity)
                nlinarith
          have hid : 1/(4*z ^ 2)+1/(2*z ^ 2) ≤ 1/z ^ 2 := by
            field_simp [ne_of_gt hz]
            norm_num
          exact (add_le_add hfirst hsecond).trans hid
  have continuousOn_kernel : ContinuousOn kernel (Ici z) := by
    apply (continuousOn_scaled.comp
      (continuous_id.sub continuous_const).continuousOn ?_).div
      continuous_id.continuousOn
    · intro t ht
      exact ne_of_gt (hz.trans_le (show z ≤ t from ht))
    · intro t ht
      change 0 ≤ t-z
      exact sub_nonneg.mpr (show z ≤ t from ht)
  have hasDerivAt_kernelD_value {t : ℝ}
      (hzt : z < t) (ht2z : t ≠ 2*z) :
      HasDerivAt kernel (kernelD t) t := by
    have ht0 : t ≠ 0 := ne_of_gt (hz.trans hzt)
    have htmz : t-z ≠ z := by intro h; apply ht2z; linarith
    have hd := (hasDerivAt_scaledD_value (sub_pos.mpr hzt) htmz).comp_sub_const t z
    have hq : HasDerivAt kernel
        ((scaledD (t-z)*t-scaled (t-z))/t ^ 2) t := by
      simpa only [kernel, Pi.div_apply, id_eq, mul_one] using!
        hd.fun_div (hasDerivAt_id t) ht0
    have heq : (scaledD (t-z)*t-scaled (t-z))/t ^ 2 = kernelD t := by
      dsimp [kernelD]
      field_simp [ht0]
    rwa [heq] at hq
  have hasDerivAt_kernelDD_value {t : ℝ}
      (hzt : z < t) (ht2z : t ≠ 2*z) (ht3z : t ≠ 3*z) :
      HasDerivAt kernelD (kernelDD t) t := by
    have ht0 : t ≠ 0 := ne_of_gt (hz.trans hzt)
    have htmz : t-z ≠ z := by intro h; apply ht2z; linarith
    have htm2z : t-z ≠ 2*z := by intro h; apply ht3z; linarith
    have hd := (hasDerivAt_scaledD_value (sub_pos.mpr hzt) htmz).comp_sub_const t z
    have hdd := (hasDerivAt_scaledDD_value htmz htm2z).comp_sub_const t z
    have hsquare : HasDerivAt (fun u : ℝ => u ^ 2) (2*t) t := by
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (hasDerivAt_id t).fun_pow 2
    have hq : HasDerivAt kernelD
        ((scaledDD (t-z)*t-scaledD (t-z))/t ^ 2 -
          (scaledD (t-z)*t ^ 2-scaled (t-z)*(2*t))/(t ^ 2) ^ 2) t := by
      simpa only [kernelD, Pi.sub_apply, Pi.div_apply, id_eq, mul_one] using!
        (hdd.fun_div (hasDerivAt_id t) ht0).fun_sub
          (hd.fun_div hsquare (pow_ne_zero 2 ht0))
    have heq : (scaledDD (t-z)*t-scaledD (t-z))/t ^ 2 -
        (scaledD (t-z)*t ^ 2-scaled (t-z)*(2*t))/(t ^ 2) ^ 2 = kernelDD t := by
      dsimp [kernelDD]
      field_simp [ht0]
      ring
    rwa [heq] at hq
  have kernelDD_bounds {t : ℝ} (hzt : z ≤ t) :
      0 ≤ kernelDD t ∧ kernelDD t ≤ 6/z ^ 3 := by
    have ht : 0 < t := hz.trans_le hzt
    have hfirst := scaledD_bounds (t := t-z)
    have hsecond := scaledDD_bounds (t := t-z)
    have hfirst0 := hfirst.1
    have hsecond0 := hsecond.1
    have hvalue := scaled_nonneg (t-z)
    have hvalue' := scaled_le_one (t-z)
    have hrewrite : kernelDD t = scaledDD (t-z)/t +
        2*(-scaledD (t-z))/t ^ 2 + 2*scaled (t-z)/t ^ 3 := by
      dsimp [kernelDD]
      ring
    rw [hrewrite]
    constructor
    · positivity
    · have hterm1 : scaledDD (t-z)/t ≤ 1/z ^ 3 := by
        calc
          scaledDD (t-z)/t ≤ (1/z ^ 2)/t :=
            div_le_div_of_nonneg_right hsecond.2 ht.le
          _ ≤ (1/z ^ 2)/z :=
            div_le_div_of_nonneg_left (by positivity) hz hzt
          _ = 1/z ^ 3 := by field_simp
      have hterm2 : 2*(-scaledD (t-z))/t ^ 2 ≤ 2/z ^ 3 := by
        calc
          2*(-scaledD (t-z))/t ^ 2 ≤ (2*(1/z))/t ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfirst.2 (by norm_num)) (sq_nonneg t)
          _ ≤ (2*(1/z))/z ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hz)
            nlinarith
          _ = 2/z ^ 3 := by field_simp
      have hterm3 : 2*scaled (t-z)/t ^ 3 ≤ 2/z ^ 3 := by
        calc
          2*scaled (t-z)/t ^ 3 ≤ 2/t ^ 3 :=
            div_le_div_of_nonneg_right (by nlinarith [hvalue']) (pow_nonneg ht.le 3)
          _ ≤ 2/z ^ 3 := by
            apply div_le_div_of_nonneg_left (by positivity) (pow_pos hz 3)
            exact pow_le_pow_left₀ hz.le hzt 3
      have hlast : 1/z ^ 3+2/z ^ 3+2/z ^ 3 ≤ 6/z ^ 3 := by
        calc
          1/z ^ 3+2/z ^ 3+2/z ^ 3 = 5/z ^ 3 := by ring
          _ ≤ 6/z ^ 3 := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hz.le 3)
      exact (add_le_add (add_le_add hterm1 hterm2) hterm3).trans hlast
  exact ⟨continuousOn_scaled, @hasDerivAt_scaled, @hasDerivAt_scaledD_value,
    @hasDerivAt_scaledDD_value, @scaledDD_bounds, continuousOn_kernel,
    @hasDerivAt_kernelD_value, @hasDerivAt_kernelDD_value, @kernelDD_bounds⟩

theorem trapezoid_error_of_open_derivatives
    {f f' f'' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h₁ : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (h₂ : ∀ t ∈ Ioo a b, HasDerivAt f' (f'' t) t)
    (hbound : ∀ t ∈ Ioo a b, 0 ≤ f'' t ∧ f'' t ≤ C) :
    0 ≤ (b - a) / 2 * (f a + f b) - (∫ t in a..b, f t) ∧
      (b - a) / 2 * (f a + f b) - (∫ t in a..b, f t) ≤
        C * (b - a) ^ 3 / 12 := by
  have upper {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
      (hconv : ConvexOn ℝ (Icc a b) f) :
      (∫ t in a..b, f t) ≤ (b - a) / 2 * (f a + f b) := by
    let L : ℝ → ℝ := fun t => (b - t) * f a + (t - a) * f b
    have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
    have hL : Continuous L := by dsimp [L]; fun_prop
    have hnum := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (hfi.const_mul (b - a)) (hL.intervalIntegrable a b)
      (fun t ht => hconv.secant_mono_aux1
        (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
        (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) ht.1 ht.2)
    rw [intervalIntegral.integral_const_mul] at hnum
    have hlin : IntervalIntegrable (fun t : ℝ => (f b - f a) * t) volume a b :=
      (continuous_id.intervalIntegrable a b).const_mul _
    have hLint : (∫ t in a..b, L t) =
        (b - a) * ((b - a) / 2 * (f a + f b)) := by
      calc
        (∫ t in a..b, L t) =
            ∫ t in a..b, (f b - f a) * t + (b * f a - a * f b) := by
          apply intervalIntegral.integral_congr
          intro t _
          dsimp [L]
          ring
        _ = (f b - f a) * ((b ^ 2 - a ^ 2) / 2) +
            (b - a) * (b * f a - a * f b) := by
          rw [intervalIntegral.integral_add hlin intervalIntegrable_const,
            intervalIntegral.integral_const_mul, integral_id,
            intervalIntegral.integral_const]
          simp only [smul_eq_mul]
        _ = (b - a) * ((b - a) / 2 * (f a + f b)) := by ring
    rw [hLint] at hnum
    exact le_of_mul_le_mul_left hnum (sub_pos.mpr hab)
  have hconv : ConvexOn ℝ (Icc a b) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg
      (f' := f') (f'' := f'') (convex_Icc a b) hf
    · intro t ht
      exact (h₁ t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      exact (h₂ t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      exact (hbound t (by simpa only [interior_Icc] using ht)).1
  have hupper := upper hf hconv
  let q : ℝ → ℝ := fun t => (C / 2) * t ^ 2
  let g : ℝ → ℝ := fun t => q t - f t
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hg : ContinuousOn g (Icc a b) := hqc.continuousOn.sub hf
  have hq₁ (t : ℝ) : HasDerivAt q (C * t) t := by
    have hvalue : C / 2 * (2 * t) = C * t := by ring
    simpa only [q, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, hvalue] using!
      ((hasDerivAt_id t).fun_pow 2).const_mul (C / 2)
  have hq₂ (t : ℝ) : HasDerivAt (fun s : ℝ => C * s) C t := by
    simpa only [id_eq, mul_one] using! (hasDerivAt_id t).const_mul C
  have hgconv : ConvexOn ℝ (Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fun t => C * t - f' t) (f'' := fun t => C - f'' t)
      (convex_Icc a b) hg
    · intro t ht
      exact ((hq₁ t).sub
        (h₁ t (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
    · intro t ht
      exact ((hq₂ t).sub
        (h₂ t (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
    · intro t ht
      exact sub_nonneg.mpr (hbound t (by simpa only [interior_Icc] using ht)).2
  have hother := upper hg hgconv
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hqint : (∫ t in a..b, q t) = (C / 2) * ((b ^ 3 - a ^ 3) / 3) := by
    dsimp [q]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hgint : (∫ t in a..b, g t) =
      (C / 2) * ((b ^ 3 - a ^ 3) / 3) - (∫ t in a..b, f t) := by
    change (∫ t in a..b, q t - f t) = _
    rw [intervalIntegral.integral_sub (hqc.intervalIntegrable a b) hfi, hqint]
  rw [hgint] at hother
  dsimp [g, q] at hother
  exact ⟨sub_nonneg.mpr hupper, by nlinarith only [hother]⟩

theorem ne_natCast_of_mem_open_cell {j : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (j : ℝ) ((j : ℝ) + 1)) (k : ℕ) : t ≠ (k : ℝ) := by
  intro heq
  rw [heq] at ht
  have hleft : j < k := by exact_mod_cast ht.1
  have hright : k < j + 1 := by exact_mod_cast ht.2
  omega

theorem dickmanRho_grid_step (M j : ℕ) (hM : 0 < M) (hMj : M ≤ j) :
    let d : ℕ → ℝ := fun a => dickmanRho ((a : ℝ) / (M : ℝ))
    let center : ℝ :=
      d j - d (j - M) / (2 * (j : ℝ)) -
        d (j + 1 - M) / (2 * ((j : ℝ) + 1))
    center ≤ d (j + 1) ∧
      d (j + 1) ≤ center + 1 / (2 * (M : ℝ) ^ 3) := by
  intro d center
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMjr : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hMj
  have hab : (j : ℝ) < (j : ℝ) + 1 := lt_add_one _
  let r : ℝ → ℝ := fun t => dickmanRho (t / (M : ℝ))
  let K : ℝ → ℝ := fun t => r (t - (M : ℝ)) / t
  obtain ⟨hrcont, hrdelay, _, _, _, hkcont, hkd, hkdd, hkb⟩ :=
    dickmanRho_scaled_shape (M : ℝ) hMr
  have hrc : ContinuousOn r (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    hrcont.mono (fun t ht => (Nat.cast_nonneg j).trans ht.1)
  have hkc : ContinuousOn K (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    hkcont.mono (fun t ht => hMjr.trans ht.1)
  have he := trapezoid_error_of_open_derivatives hab hkc
    (fun t ht => hkd t (hMjr.trans_lt ht.1) (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        ne_natCast_of_mem_open_cell ht (2 * M)))
    (fun t ht => hkdd t (hMjr.trans_lt ht.1) (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        ne_natCast_of_mem_open_cell ht (2 * M)) (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        ne_natCast_of_mem_open_cell ht (3 * M)))
    (fun t ht => hkb t (hMjr.trans ht.1.le))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hrc
    (fun t ht => hrdelay t (hMjr.trans_lt ht.1))
    (hkc.neg.intervalIntegrable_of_Icc hab.le)
  change (∫ t in (j : ℝ)..((j : ℝ) + 1), -(K t)) =
    r ((j : ℝ) + 1) - r (j : ℝ) at hFTC
  rw [intervalIntegral.integral_neg] at hFTC
  have hcenter : center = r (j : ℝ) -
      (K (j : ℝ) + K ((j : ℝ) + 1)) / 2 := by
    dsimp [center, d, r, K]
    rw [Nat.cast_sub hMj, Nat.cast_sub (show M ≤ j + 1 by omega)]
    push_cast
    simp only [div_mul_eq_div_div_swap]
    ring
  have hend : d (j + 1) = r ((j : ℝ) + 1) := by
    simp only [d, r, Nat.cast_add, Nat.cast_one]
  have herr : (6 / (M : ℝ) ^ 3) / 12 = 1 / (2 * (M : ℝ) ^ 3) := by ring
  simp only [add_sub_cancel_left, one_pow, mul_one, herr] at he
  rw [hend, hcenter]
  constructor <;> linarith [he.1, he.2]

theorem dickmanRho_physical_cell (M j : ℕ) (hM : 0 < M)
    (h : ℝ) (hh : 0 < h) :
    let c : ℝ := (M : ℝ) * h
    let D : ℝ → ℝ := fun t => dickmanRho (t / c)
    let A : ℝ :=
      ∫ t in Set.Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h), D t
    0 ≤ A ∧ A ≤ h ∧
      (j < M → A = h) ∧
      (M ≤ j →
        max 0 (h / 2 * (D ((j : ℝ) * h) + D (((j : ℝ) + 1) * h)) -
          h ^ 3 / (12 * c ^ 2)) ≤ A ∧
        A ≤ h / 2 * (D ((j : ℝ) * h) + D (((j : ℝ) + 1) * h))) := by
  intro c D A
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hab : (j : ℝ) < (j : ℝ) + 1 := lt_add_one _
  let r : ℝ → ℝ := fun t => dickmanRho (t / (M : ℝ))
  let I : ℝ := ∫ t in (j : ℝ)..((j : ℝ) + 1), r t
  obtain ⟨_, hinit, _, _, _, hrange, _, _⟩ := dickmanRho_analytic
  obtain ⟨hrcont, _, hd, hdd, hb, _, _, _, _⟩ :=
    dickmanRho_scaled_shape (M : ℝ) hMr
  have hrc : ContinuousOn r (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    hrcont.mono (fun t ht => (Nat.cast_nonneg j).trans ht.1)
  have hedge (t : ℝ) : D (t * h) = r t := by
    dsimp [D, c, r]
    rw [mul_div_mul_right _ _ (ne_of_gt hh)]
  have hscale : A = h * I := by
    calc
      A = ∫ t in (j : ℝ) * h..(((j : ℝ) + 1) * h), D t := by
        dsimp only [A]
        rw [intervalIntegral.integral_of_le (by nlinarith)]
        exact integral_Ico_eq_integral_Ioc
      _ = h * ∫ t in (j : ℝ)..((j : ℝ) + 1), D (t * h) := by
        symm
        simpa only [smul_eq_mul] using
          intervalIntegral.smul_integral_comp_mul_right D h
      _ = h * I := by simp only [hedge, I]
  have hI0 : 0 ≤ I :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => (hrange _).1)
  have hI1 : I ≤ 1 := by
    have hi : I ≤ ∫ _ in (j : ℝ)..((j : ℝ) + 1), (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab.le
      (hrc.intervalIntegrable_of_Icc hab.le) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun t _ => (hrange _).2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      (add_sub_cancel_left)] using hi
  have hA0 : 0 ≤ A := by rw [hscale]; exact mul_nonneg hh.le hI0
  have hA1 : A ≤ h := by
    rw [hscale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hI1 hh.le
  refine ⟨hA0, hA1, ?_, ?_⟩
  · intro hjM
    have hjMr : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hjM
    have hI : I = 1 := by
      calc
        I = ∫ _ in (j : ℝ)..((j : ℝ) + 1), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hab.le] at ht
          exact hinit _ ⟨div_nonneg ((Nat.cast_nonneg j).trans ht.1) hMr.le,
            (div_le_one hMr).2 (ht.2.trans hjMr)⟩
        _ = 1 := by simp
    rw [hscale, hI, mul_one]
  · intro _
    have he := trapezoid_error_of_open_derivatives hab hrc
      (fun t ht => hd t ((Nat.cast_nonneg j).trans_lt ht.1)
        (ne_natCast_of_mem_open_cell ht M))
      (fun t ht => hdd t (ne_natCast_of_mem_open_cell ht M) (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          ne_natCast_of_mem_open_cell ht (2 * M)))
      (fun t _ => hb t)
    simp only [add_sub_cancel_left, one_pow, mul_one] at he
    have herr : h * ((1 / (M : ℝ) ^ 2) / 12) = h ^ 3 / (12 * c ^ 2) := by
      dsimp [c]
      field_simp [ne_of_gt hh, ne_of_gt hMr]
    rw [hedge, hedge, hscale]
    constructor
    · apply max_le (mul_nonneg hh.le hI0)
      have hi := mul_le_mul_of_nonneg_left he.2 hh.le
      rw [herr] at hi
      change h / 2 * (r (j : ℝ) + r ((j : ℝ) + 1)) -
        h ^ 3 / (12 * c ^ 2) ≤ h * I
      dsimp only [I]
      nlinarith only [hi]
    · have hi := mul_le_mul_of_nonneg_left he.1 hh.le
      dsimp only [I]
      nlinarith only [hi]

def dickmanDirectedGrid (p : ℤ) (M : ℕ) : ℕ → Array (ℚ × ℚ) :=
  Nat.rec (motive := fun _ => Array (ℚ × ℚ)) #[(1, 1)]
    (fun j G =>
      if M = 0 ∨ j < M then
        G.push (1, 1)
      else
        let previous := G.getD j (1, 1)
        let left := G.getD (j - M) (1, 1)
        let right := G.getD (j + 1 - M) (1, 1)
        let lower : ℚ :=
          previous.1 - left.2 / (2 * (j : ℚ)) -
            right.2 / (2 * ((j : ℚ) + 1))
        let upper : ℚ :=
          previous.2 - left.1 / (2 * (j : ℚ)) -
            right.1 / (2 * ((j : ℚ) + 1)) +
            1 / (2 * (M : ℚ) ^ 3)
        G.push (max 0 (lower.toDyadic p).toRat,
          min 1 (-(((-upper).toDyadic p).toRat))))

theorem directedGrid_size (p : ℤ) (M J : ℕ) :
    (dickmanDirectedGrid p M J).size = J + 1 := by
  induction J with
  | zero => simp [dickmanDirectedGrid]
  | succ J ih =>
      change (if M = 0 ∨ J < M then (dickmanDirectedGrid p M J).push (1, 1)
        else (dickmanDirectedGrid p M J).push _).size = _
      split <;> simp only [Array.size_push, ih]

theorem directedGrid_get_prefix (p : ℤ) (M i J : ℕ) (hi : i ≤ J) :
    (dickmanDirectedGrid p M J).getD i (1, 1) =
      (dickmanDirectedGrid p M i).getD i (1, 1) := by
  induction J generalizing i with
  | zero =>
      obtain rfl : i = 0 := by omega
      rfl
  | succ J ih =>
      by_cases hiJ : i ≤ J
      · have hne : i ≠ J + 1 := by omega
        change (if M = 0 ∨ J < M then (dickmanDirectedGrid p M J).push (1, 1)
          else (dickmanDirectedGrid p M J).push _).getD i (1, 1) = _
        split <;>
          simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
            directedGrid_size, ite_eq_right hne] using ih i hiJ
      · obtain rfl : i = J + 1 := by omega
        rfl

theorem directedGrid_get_succ (p : ℤ) (M j : ℕ) :
    (dickmanDirectedGrid p M (j + 1)).getD (j + 1) (1, 1) =
      if M = 0 ∨ j < M then (1, 1) else
        let G := dickmanDirectedGrid p M j
        let lower : ℚ :=
          (G.getD j (1, 1)).1 - (G.getD (j - M) (1, 1)).2 / (2 * (j : ℚ)) -
            (G.getD (j + 1 - M) (1, 1)).2 / (2 * ((j : ℚ) + 1))
        let upper : ℚ :=
          (G.getD j (1, 1)).2 - (G.getD (j - M) (1, 1)).1 / (2 * (j : ℚ)) -
            (G.getD (j + 1 - M) (1, 1)).1 / (2 * ((j : ℚ) + 1)) +
            1 / (2 * (M : ℚ) ^ 3)
        (max 0 (lower.toDyadic p).toRat, min 1 (-(((-upper).toDyadic p).toRat))) := by
  change
    (let G := dickmanDirectedGrid p M j
     if M = 0 ∨ j < M then G.push (1, 1) else
       let previous := G.getD j (1, 1)
       let left := G.getD (j - M) (1, 1)
       let right := G.getD (j + 1 - M) (1, 1)
       let lower : ℚ :=
         previous.1 - left.2 / (2 * (j : ℚ)) -
           right.2 / (2 * ((j : ℚ) + 1))
       let upper : ℚ :=
         previous.2 - left.1 / (2 * (j : ℚ)) -
           right.1 / (2 * ((j : ℚ) + 1)) + 1 / (2 * (M : ℚ) ^ 3)
       G.push (max 0 (lower.toDyadic p).toRat,
         min 1 (-(((-upper).toDyadic p).toRat)))).getD (j + 1) (1, 1) = _
  split <;> simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
    directedGrid_size, ite_true, Option.getD_some]

theorem dickmanDirectedGrid_encloses (p : ℤ) (M J : ℕ) (hM : 0 < M) :
    let G := dickmanDirectedGrid p M J
    G.size = J + 1 ∧
      ∀ j, j ≤ J →
        0 ≤ (G.getD j (1, 1)).1 ∧
        ((G.getD j (1, 1)).1 : ℝ) ≤ dickmanRho ((j : ℝ) / (M : ℝ)) ∧
        dickmanRho ((j : ℝ) / (M : ℝ)) ≤ ((G.getD j (1, 1)).2 : ℝ) ∧
        (G.getD j (1, 1)).2 ≤ 1 := by
  intro G
  let B : ℕ → ℚ × ℚ := fun j => (dickmanDirectedGrid p M j).getD j (1, 1)
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨_, hinit, _, _, _, hrange, _, _⟩ := dickmanRho_analytic
  have hpoints (i : ℕ) :
      0 ≤ (B i).1 ∧
      ((B i).1 : ℝ) ≤ dickmanRho ((i : ℝ) / (M : ℝ)) ∧
      dickmanRho ((i : ℝ) / (M : ℝ)) ≤ ((B i).2 : ℝ) ∧
      (B i).2 ≤ 1 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero =>
          simp [B, dickmanDirectedGrid, hinit 0 ⟨le_rfl, zero_le_one⟩]
      | succ j =>
          by_cases hjM : j < M
          · have he : dickmanRho (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = 1 :=
              hinit _ ⟨div_nonneg (Nat.cast_nonneg _) hMr.le,
                (div_le_one hMr).2 (by exact_mod_cast (show j + 1 ≤ M by omega))⟩
            simp only [B, directedGrid_get_succ, ite_eq_left (Or.inr hjM),
              Rat.cast_one, he]
            norm_num
          · have hfalse : ¬ (M = 0 ∨ j < M) := by omega
            have hp := ih j (by omega)
            have ha := ih (j - M) (by omega)
            have hb := ih (j + 1 - M) (by omega)
            have hpa := directedGrid_get_prefix p M (j - M) j (by omega)
            have hpb := directedGrid_get_prefix p M (j + 1 - M) j (by omega)
            let lower : ℚ := (B j).1 - (B (j - M)).2 / (2 * (j : ℚ)) -
              (B (j + 1 - M)).2 / (2 * ((j : ℚ) + 1))
            let upper : ℚ := (B j).2 - (B (j - M)).1 / (2 * (j : ℚ)) -
              (B (j + 1 - M)).1 / (2 * ((j : ℚ) + 1)) +
              1 / (2 * (M : ℚ) ^ 3)
            have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
            have hs := dickmanRho_grid_step M j hM (le_of_not_gt hjM)
            simp only [Nat.cast_add, Nat.cast_one] at hs
            have hl : (lower : ℝ) ≤ dickmanRho (((j + 1 : ℕ) : ℝ) / (M : ℝ)) := by
              have hda := div_le_div_of_nonneg_right ha.2.2.1
                (show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity)
              have hdb := div_le_div_of_nonneg_right hb.2.2.1
                (show (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) by positivity)
              dsimp only [lower]
              push_cast
              linarith [hp.2.1, hs.1]
            have hu : dickmanRho (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ (upper : ℝ) := by
              have hda := div_le_div_of_nonneg_right ha.2.1
                (show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity)
              have hdb := div_le_div_of_nonneg_right hb.2.1
                (show (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) by positivity)
              dsimp only [upper]
              push_cast
              linarith [hp.2.2.1, hs.2]
            have hdown : (((lower.toDyadic p).toRat : ℚ) : ℝ) ≤ (lower : ℝ) := by
              exact_mod_cast (Rat.toRat_toDyadic_le (x := lower) (prec := p))
            have hup : (upper : ℝ) ≤ ((-(((-upper).toDyadic p).toRat) : ℚ) : ℝ) := by
              norm_cast
              simpa only [neg_neg] using
                neg_le_neg (Rat.toRat_toDyadic_le (x := -upper) (prec := p))
            have he : B (j + 1) =
                (max 0 (lower.toDyadic p).toRat,
                  min 1 (-(((-upper).toDyadic p).toRat))) := by
              simp only [B, directedGrid_get_succ, ite_eq_right hfalse, hpa, hpb]
              rfl
            rw [he]
            refine ⟨le_max_left _ _, ?_, ?_, min_le_left _ _⟩
            · rw [Rat.cast_max, Rat.cast_zero]
              exact max_le (hrange _).1 (hdown.trans hl)
            · rw [Rat.cast_min, Rat.cast_one]
              exact le_min (hrange _).2 (hu.trans hup)
  refine ⟨directedGrid_size p M J, ?_⟩
  intro j hj
  change 0 ≤ ((dickmanDirectedGrid p M J).getD j (1, 1)).1 ∧ _
  rw [directedGrid_get_prefix p M j J hj]
  exact hpoints j

theorem dickmanDirectedGrid_width (p : ℤ) (M J : ℕ) (hM : 0 < M) :
    let B : ℕ → ℚ × ℚ := fun j =>
      (dickmanDirectedGrid p M j).getD j (1, 1)
    let lower : ℕ → ℚ := fun j =>
      (B j).1 - (B (j - M)).2 / (2 * (j : ℚ)) -
        (B (j + 1 - M)).2 / (2 * ((j : ℚ) + 1))
    let upper : ℕ → ℚ := fun j =>
      (B j).2 - (B (j - M)).1 / (2 * (j : ℚ)) -
        (B (j + 1 - M)).1 / (2 * ((j : ℚ) + 1)) +
        1 / (2 * (M : ℚ) ^ 3)
    let epsilon : ℕ → ℚ := fun j =>
      lower j - ((lower j).toDyadic p).toRat +
        (-(((-(upper j)).toDyadic p).toRat) - upper j)
    (∀ j, M ≤ j →
      0 ≤ epsilon j ∧ epsilon j < 2 * (2 : ℚ) ^ (-p)) ∧
    (∀ j, M ≤ j → j < J →
      (∏ l ∈ Finset.Ico (j + 1) J, (1 + 1 / (l : ℚ))) =
        (J : ℚ) / ((j : ℚ) + 1)) ∧
    (∀ i, i ≤ J →
      (B i).2 - (B i).1 ≤
        (J : ℚ) * ∑ j ∈ Finset.Ico M J,
          (1 / (2 * (M : ℚ) ^ 3) + epsilon j) / ((j : ℚ) + 1)) := by
  intro B lower upper epsilon
  have hround (q : ℚ) :
      0 ≤ q - (q.toDyadic p).toRat ∧
        q - (q.toDyadic p).toRat < (2 : ℚ) ^ (-p) := by
    have hlo := Rat.toRat_toDyadic_le (x := q) (prec := p)
    have hhi := Rat.lt_toRat_toDyadic_add (x := q) (prec := p)
    rw [Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hhi
    norm_num only [Int.cast_one, one_mul] at hhi
    constructor <;> linarith
  have herr (j : ℕ) : 0 ≤ epsilon j ∧ epsilon j < 2 * (2 : ℚ) ^ (-p) := by
    obtain ⟨hl0, hl1⟩ := hround (lower j)
    obtain ⟨hu0, hu1⟩ := hround (-(upper j))
    dsimp only [epsilon]
    constructor <;> linarith
  have hprod (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
      (∏ l ∈ Finset.Ico a b, (1 + 1 / (l : ℚ))) = (b : ℚ) / (a : ℚ) := by
    induction b, hab using Nat.le_induction with
    | base => simp [Nat.ne_of_gt ha]
    | succ b hab ih =>
        rw [Finset.prod_Ico_succ_top hab, ih]
        have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
        have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (ha.trans_le hab))
        push_cast
        field_simp
  refine ⟨fun j _ => herr j, ?_, ?_⟩
  · intro j _ hj
    simpa only [Nat.cast_add, Nat.cast_one] using
      hprod (j + 1) J (Nat.succ_pos _) (Nat.succ_le_of_lt hj)
  · have hinit (i : ℕ) (hi : i ≤ M) : B i = (1, 1) := by
      cases i with
      | zero => simp [B, dickmanDirectedGrid]
      | succ i =>
          simp only [B, directedGrid_get_succ,
            ite_eq_left (show M = 0 ∨ i < M from Or.inr (by omega))]
    by_cases hMJ : M ≤ J
    · let W : ℕ → ℚ := fun j =>
        (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
          (fun i => (B i).2 - (B i).1)
      have hle (i j : ℕ) (hij : i ≤ j) : (B i).2 - (B i).1 ≤ W j :=
        Finset.le_sup' (fun k => (B k).2 - (B k).1)
          (show i ∈ Finset.range (j + 1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
      have hWpos (j : ℕ) : 0 ≤ W j := by
        simpa only [hinit 0 (Nat.zero_le M), Prod.fst, Prod.snd, sub_self] using
          hle 0 j (Nat.zero_le _)
      have hWinit : W M = 0 := by
        apply Finset.sup'_eq_of_forall
        intro i hi
        rw [hinit i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        simp
      have hstep (j : ℕ) (hMj : M ≤ j) :
          W (j + 1) ≤ (1 + 1 / (j : ℚ)) * W j +
            (1 / (2 * (M : ℚ) ^ 3) + epsilon j) := by
        have hjq : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
        have hfalse : ¬ (M = 0 ∨ j < M) := by omega
        have hpa := directedGrid_get_prefix p M (j - M) j (by omega)
        have hpb := directedGrid_get_prefix p M (j + 1 - M) j (by omega)
        have he : B (j + 1) =
            (max 0 ((lower j).toDyadic p).toRat,
              min 1 (-(((-(upper j)).toDyadic p).toRat))) := by
          simp only [B, directedGrid_get_succ, ite_eq_right hfalse, hpa, hpb]
          rfl
        have hnew : (B (j + 1)).2 - (B (j + 1)).1 ≤
            (1 + 1 / (j : ℚ)) * W j +
              (1 / (2 * (M : ℚ) ^ 3) + epsilon j) := by
          have hc : (B (j + 1)).2 - (B (j + 1)).1 ≤
              -(((-(upper j)).toDyadic p).toRat) - ((lower j).toDyadic p).toRat := by
            rw [he]
            exact sub_le_sub (min_le_right _ _) (le_max_right _ _)
          have hid :
              -(((-(upper j)).toDyadic p).toRat) - ((lower j).toDyadic p).toRat =
                (B j).2 - (B j).1 +
                  ((B (j - M)).2 - (B (j - M)).1) / (2 * (j : ℚ)) +
                  ((B (j + 1 - M)).2 - (B (j + 1 - M)).1) /
                    (2 * ((j : ℚ) + 1)) +
                  1 / (2 * (M : ℚ) ^ 3) + epsilon j := by
            dsimp only [epsilon, lower, upper]
            ring
          rw [hid] at hc
          have hd : W j / (2 * ((j : ℚ) + 1)) ≤ W j / (2 * (j : ℚ)) :=
            div_le_div_of_nonneg_left (hWpos j) (by positivity) (by linarith)
          calc
            (B (j + 1)).2 - (B (j + 1)).1
                ≤ W j + W j / (2 * (j : ℚ)) +
                    W j / (2 * ((j : ℚ) + 1)) +
                    1 / (2 * (M : ℚ) ^ 3) + epsilon j := by
                  apply hc.trans
                  gcongr
                  · exact hle j j le_rfl
                  · exact hle (j - M) j (by omega)
                  · exact hle (j + 1 - M) j (by omega)
            _ ≤ W j + W j / (2 * (j : ℚ)) + W j / (2 * (j : ℚ)) +
                  1 / (2 * (M : ℚ) ^ 3) + epsilon j := by gcongr
            _ = _ := by field_simp; ring
        have hold : W j ≤ (1 + 1 / (j : ℚ)) * W j +
            (1 / (2 * (M : ℚ) ^ 3) + epsilon j) := by
          have he0 : (0 : ℚ) ≤ 1 / (2 * (M : ℚ) ^ 3) := by positivity
          have hx := mul_nonneg (show (0 : ℚ) ≤ 1 / (j : ℚ) by positivity) (hWpos j)
          nlinarith [(herr j).1]
        apply Finset.sup'_le
        intro i hi
        by_cases hij : i ≤ j
        · exact (hle i j hij).trans hold
        · have heq : i = j + 1 := by
            have := Finset.mem_range.mp hi
            omega
          simpa only [heq] using hnew
      have hg := discrete_gronwall_prod_general hstep
        (fun j (_ : M ≤ j) => by positivity) hMJ
      rw [hWinit, zero_mul, zero_add] at hg
      have heq :
          (∑ k ∈ Finset.Ico M J,
            (1 / (2 * (M : ℚ) ^ 3) + epsilon k) *
              ∏ l ∈ Finset.Ico (k + 1) J, (1 + 1 / (l : ℚ))) =
            (J : ℚ) * ∑ k ∈ Finset.Ico M J,
              (1 / (2 * (M : ℚ) ^ 3) + epsilon k) / ((k : ℚ) + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hprod (k + 1) J (Nat.succ_pos _) (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2)]
        push_cast
        ring
      rw [heq] at hg
      intro i hi
      exact (hle i J hi).trans hg
    · intro i hi
      have hJM : J ≤ M := by omega
      rw [hinit i (hi.trans hJM), Finset.Ico_eq_empty_of_le hJM]
      simp

theorem dickmanDirectedGrid_physical_cell (p : ℤ) (M J j : ℕ)
    (hM : 0 < M) (hj : j < J) (h : ℚ) (hh : 0 < h) :
    let G := dickmanDirectedGrid p M J
    let c : ℚ := (M : ℚ) * h
    let A : ℝ :=
      ∫ t in Set.Ico ((j : ℝ) * (h : ℝ))
        (((j : ℝ) + 1) * (h : ℝ)), dickmanRho (t / (c : ℝ))
    let lower : ℚ :=
      h / 2 * ((G.getD j (1, 1)).1 + (G.getD (j + 1) (1, 1)).1) -
        h ^ 3 / (12 * c ^ 2)
    let upper : ℚ :=
      h / 2 * ((G.getD j (1, 1)).2 + (G.getD (j + 1) (1, 1)).2)
    0 ≤ A ∧ A ≤ (h : ℝ) ∧
      (j < M → A = (h : ℝ)) ∧
      (M ≤ j →
        max 0 (((lower.toDyadic p).toRat : ℚ) : ℝ) ≤ A ∧
        A ≤ ((-(((-upper).toDyadic p).toRat) : ℚ) : ℝ)) := by
  intro G c A lower upper
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hA : A =
      ∫ t in Set.Ico ((j : ℝ) * (h : ℝ)) (((j : ℝ) + 1) * (h : ℝ)),
        dickmanRho (t / ((M : ℝ) * (h : ℝ))) := by
    simp only [A, c, Rat.cast_mul, Rat.cast_natCast]
  have ha := dickmanRho_physical_cell M j hM (h : ℝ) hhR
  dsimp only at ha
  rw [← hA] at ha
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_⟩
  intro hMj
  have hab := ha.2.2.2 hMj
  rw [mul_div_mul_right _ _ hhR.ne', mul_div_mul_right _ _ hhR.ne'] at hab
  have hp := (dickmanDirectedGrid_encloses p M J hM).2
  have h0 := hp j hj.le
  have h1 := hp (j + 1) (Nat.succ_le_of_lt hj)
  push_cast at h1
  have hl : (lower : ℝ) ≤ A := by
    have hends := mul_le_mul_of_nonneg_left (add_le_add h0.2.1 h1.2.1)
      (show (0 : ℝ) ≤ (h : ℝ) / 2 by positivity)
    have hb := (le_max_right (0 : ℝ) _).trans hab.1
    dsimp only [lower, c]
    push_cast
    linarith
  have hu : A ≤ (upper : ℝ) := by
    have hends := mul_le_mul_of_nonneg_left (add_le_add h0.2.2.1 h1.2.2.1)
      (show (0 : ℝ) ≤ (h : ℝ) / 2 by positivity)
    dsimp only [upper]
    push_cast
    linarith [hab.2]
  have hdown : (((lower.toDyadic p).toRat : ℚ) : ℝ) ≤ (lower : ℝ) := by
    exact_mod_cast (Rat.toRat_toDyadic_le (x := lower) (prec := p))
  have hup : (upper : ℝ) ≤ ((-(((-upper).toDyadic p).toRat) : ℚ) : ℝ) := by
    norm_cast
    simpa only [neg_neg] using
      neg_le_neg (Rat.toRat_toDyadic_le (x := -upper) (prec := p))
  exact ⟨max_le ha.1 (hdown.trans hl), hu.trans hup⟩

end

mutual

inductive DenseDivisibilityWitness (Y : Set.Ici (1 : ℝ)) : ℕ → ℕ → Type
  | zero {N : ℕ} (positive : 0 < N) : DenseDivisibilityWitness Y 0 N
  | succ {r N : ℕ} (positive : 0 < N)
      (factor : ∀ j k : ℕ, j + k = r →
        ∀ X : ℝ, 1 ≤ X → X ≤ (Y : ℝ) * (N : ℝ) →
          DenseFactorizationWitness Y N j k X) : DenseDivisibilityWitness Y (r + 1) N

inductive DenseFactorizationWitness (Y : Set.Ici (1 : ℝ)) : ℕ → ℕ → ℕ → ℝ → Type
  | intro {N j k : ℕ} {X : ℝ} (u v : ℕ) (product : N = u * v)
      (left : DenseDivisibilityWitness Y j u) (right : DenseDivisibilityWitness Y k v)
      (lower : X / (Y : ℝ) ≤ (v : ℝ)) (upper : (v : ℝ) ≤ X) :
      DenseFactorizationWitness Y N j k X

end

theorem sum_range_norm_sub_le_of_lipschitzOnWith_of_eq_zero_outside
    {E : Type*} [SeminormedAddCommGroup E]
    (f : ℝ → E) (K : ℝ≥0) (a b : ℝ) (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Set.Icc a b))
    (hf0 : ∀ x ∉ Set.Ioo a b, f x = 0)
    (t : ℕ → ℝ) (ht : Monotone t) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖f (t (i + 1)) - f (t i)‖ ≤
      (K : ℝ) * (b - a) := by
  let u (i : ℕ) := Set.projIcc a b hab (t i)
  have hu : Monotone (fun i => (u i : ℝ)) := (Set.monotone_projIcc hab).comp ht
  have hfu (i : ℕ) : f (u i) = f (t i) :=
    congrFun (Set.IccExtend_eq_self hab f
      (fun x hx => by rw [hf0 x (fun h => hx.not_ge h.1.le), hf0 a (by simp)])
      (fun x hx => by rw [hf0 x (fun h => hx.not_ge h.2.le), hf0 b (by simp)])) (t i)
  calc
    _ = ∑ i ∈ Finset.range N, ‖f (u (i + 1)) - f (u i)‖ := by simp only [hfu]
    _ ≤ ∑ i ∈ Finset.range N, (K : ℝ) * ((u (i + 1) : ℝ) - u i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))] using
        hf.norm_sub_le (u (i + 1)).property (u i).property
    _ = (K : ℝ) * ((u N : ℝ) - u 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i : ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (u N).property.2 (u 0).property.1) K.coe_nonneg

theorem existsUnique_largest_prime_factorization
    (n Y : ℕ) (hn : 0 < n)
    (hnot_smooth : n ∉ Nat.factoredNumbers (Nat.primesLE Y))
    (hno_square : ¬ ∃ p : ℕ, Nat.Prime p ∧ Y < p ∧ p ^ 2 ∣ n) :
    ∃! z : ℕ × ℕ,
      Nat.Prime z.1 ∧ Y < z.1 ∧ 0 < z.2 ∧ z.1 * z.2 = n ∧
        ∀ q : ℕ, Nat.Prime q → q ∣ z.2 → q < z.1 := by
  have hsub : ¬ n.primeFactors ⊆ Nat.primesLE Y := fun h ↦
    hnot_smooth (Nat.mem_factoredNumbers_of_primeFactors_subset hn.ne' h)
  obtain ⟨r, hrn, hrY⟩ := Finset.not_subset.mp hsub
  obtain ⟨p, hpmem, hmax⟩ := Finset.exists_max_image n.primeFactors id ⟨r, hrn⟩
  obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpmem
  have hpY : Y < p := by
    apply lt_of_lt_of_le _ (hmax r hrn)
    exact Nat.lt_of_not_ge fun h ↦ hrY (Nat.mem_primesLE.mpr
      ⟨h, Nat.prime_of_mem_primeFactors hrn⟩)
  have hpm : p * (n / p) = n := Nat.mul_div_cancel' hpn
  have hmpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hnot_dvd : ¬ p ∣ n / p := fun h ↦
    hno_square ⟨p, hp, hpY, by
      simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn).mp h⟩
  have hsmall (q : ℕ) (hq : q.Prime) (hqm : q ∣ n / p) : q < p := by
    have hqn : q ∣ n := hpm ▸ dvd_mul_of_dvd_right hqm p
    have hqle : q ≤ p := hmax q (hq.mem_primeFactors hqn hn.ne')
    exact lt_of_le_of_ne hqle (by rintro rfl; exact hnot_dvd hqm)
  refine ⟨(p, n / p), ⟨hp, hpY, hmpos, hpm, hsmall⟩, ?_⟩
  rintro ⟨r, m⟩ ⟨hr, _, _, hrm, hrsmall⟩
  have hrle : r ≤ p := hmax r (hr.mem_primeFactors ⟨m, hrm.symm⟩ hn.ne')
  have hpr : p = r := by
    rcases hp.dvd_or_dvd (hrm.symm ▸ hpn) with hpr | hpm'
    · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    · exact (not_lt_of_ge hrle (hrsmall p hp hpm')).elim
  subst r
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos (hrm.trans hpm.symm))

theorem sum_prime_eq_prime_log_sum_partial_summation
    (a : ℕ → ℂ) (X : ℕ) (hX : 2 ≤ X) :
    (∑ p ∈ Finset.Icc 1 X with Nat.Prime p, a p) =
      (Real.log (X : ℝ))⁻¹ •
        (∑ p ∈ Finset.Icc 1 X with Nat.Prime p,
          a p * (Real.log (p : ℝ) : ℂ)) +
      ∑ k ∈ Finset.Ico 2 X,
        ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) •
          (∑ p ∈ Finset.Icc 1 k with Nat.Prime p,
            a p * (Real.log (p : ℝ) : ℂ)) := by
  let f : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  let g : ℕ → ℂ := fun n =>
    if Nat.Prime n then a n * (Real.log (n : ℝ) : ℂ) else 0
  have hprefix (k : ℕ) :
      (∑ p ∈ Finset.range (k + 1), g p) =
        ∑ p ∈ Finset.Icc 1 k with Nat.Prime p, a p * (Real.log (p : ℝ) : ℂ) := by
    rw [Finset.sum_range_eq_add_Ico g (n := k + 1) (Nat.succ_pos k),
      Finset.Ico_add_one_right_eq_Icc]
    simp [g, Finset.sum_filter]
  have hbottom : (∑ p ∈ Finset.range 2, g p) = 0 := by
    simp [g, Finset.sum_range_succ]
  have hweighted : (∑ p ∈ Finset.Ioc 1 X, f p • g p) =
      ∑ p ∈ Finset.Icc 1 X with Nat.Prime p, a p := by
    calc
      _ = ∑ p ∈ Finset.Icc 1 X, f p • g p := by
        apply Finset.sum_subset Finset.Ioc_subset_Icc_self
        intro p hp hpnot
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hp hpnot
        have hp1 : p = 1 := by omega
        simp [hp1, g]
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hprime : Nat.Prime p
        · simp only [g, hprime, ite_true, f, Complex.real_smul, Complex.ofReal_inv]
          have hlog : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hprime.log_ne_zero
          rw [mul_comm (a p), inv_mul_cancel_left₀ hlog]
        · simp [g, hprime]
  have hinterval : Finset.Ioc 1 (X - 1) = Finset.Ico 2 X := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ X)]
    rfl
  have hparts := Finset.sum_Ioc_by_parts f g (m := 1) (n := X) hX
  rw [hweighted, hbottom, smul_zero, sub_zero, hinterval] at hparts
  simp_rw [hprefix] at hparts
  calc
    _ = f X • (∑ p ∈ Finset.Icc 1 X with Nat.Prime p,
          a p * (Real.log (p : ℝ) : ℂ)) -
        ∑ k ∈ Finset.Ico 2 X, (f (k + 1) - f k) •
          (∑ p ∈ Finset.Icc 1 k with Nat.Prime p,
            a p * (Real.log (p : ℝ) : ℂ)) := hparts
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [← neg_smul, neg_sub]

theorem norm_sum_prime_le_of_prime_log_prefix_bound
    (a : ℕ → ℂ) (X : ℕ) (hX : 2 ≤ X) (B : ℝ)
    (hbound : ∀ k ∈ Finset.Icc 2 X,
      ‖∑ p ∈ Finset.Icc 1 k with Nat.Prime p,
        a p * (Real.log (p : ℝ) : ℂ)‖ ≤ B) :
    ‖∑ p ∈ Finset.Icc 1 X with Nat.Prime p, a p‖ ≤ B / Real.log 2 := by
  let f : ℕ → ℝ := fun k => (Real.log (k : ℝ))⁻¹
  let S : ℕ → ℂ := fun k =>
    ∑ p ∈ Finset.Icc 1 k with Nat.Prime p, a p * (Real.log (p : ℝ) : ℂ)
  have hlog (k : ℕ) (hk : 2 ≤ k) : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hnonneg (k : ℕ) (hk : 2 ≤ k) : 0 ≤ f k :=
    inv_nonneg.mpr (hlog k hk).le
  have hdiff (k : ℕ) (hk : 2 ≤ k) : 0 ≤ f k - f (k + 1) := by
    apply sub_nonneg.mpr
    exact inv_anti₀ (hlog k hk)
      (Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
        (by exact_mod_cast Nat.le_succ k))
  have hmass : f X + ∑ k ∈ Finset.Ico 2 X, (f k - f (k + 1)) = f 2 := by
    have htel := Finset.sum_Ico_sub (fun k : ℕ => -f k) hX
    simp only [neg_sub_neg] at htel
    rw [htel]
    ring
  rw [sum_prime_eq_prime_log_sum_partial_summation a X hX]
  change ‖f X • S X + ∑ k ∈ Finset.Ico 2 X, (f k - f (k + 1)) • S k‖ ≤ _
  calc
    _ ≤ ‖f X • S X‖ + ‖∑ k ∈ Finset.Ico 2 X, (f k - f (k + 1)) • S k‖ :=
      norm_add_le _ _
    _ ≤ f X * B + ∑ k ∈ Finset.Ico 2 X, (f k - f (k + 1)) * B := by
      apply add_le_add
      · rw [norm_smul_of_nonneg (hnonneg X hX)]
        exact mul_le_mul_of_nonneg_left (hbound X (Finset.mem_Icc.mpr ⟨hX, le_rfl⟩))
          (hnonneg X hX)
      · apply norm_sum_le_of_le
        intro k hk
        obtain ⟨hk2, hkX⟩ := Finset.mem_Ico.mp hk
        rw [norm_smul_of_nonneg (hdiff k hk2)]
        exact mul_le_mul_of_nonneg_left
          (hbound k (Finset.mem_Icc.mpr ⟨hk2, hkX.le⟩)) (hdiff k hk2)
    _ = (f X + ∑ k ∈ Finset.Ico 2 X, (f k - f (k + 1))) * B := by
      rw [add_mul, Finset.sum_mul]
    _ = B / Real.log 2 := by
      rw [hmass]
      simp only [f, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]

theorem norm_sum_vonMangoldt_sub_sum_prime_log_le
    (X q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ Finset.Icc 1 X,
        χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      ∑ p ∈ Finset.Icc 1 X with Nat.Prime p,
        χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  rcases X.eq_zero_or_pos with rfl | hX
  · simp
  have hsum :
      (∑ n ∈ Finset.Icc 1 X,
        χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (∑ p ∈ Finset.Icc 1 X with Nat.Prime p,
        χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 X with ¬ Nat.Prime n,
        χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : Nat.Prime n
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [hsum]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X with ¬ Nat.Prime n,
        ArithmeticFunction.vonMangoldt n := by
      refine norm_sum_le_of_le _ fun n _ => ?_
      rw [norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod q))
          ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
        ← Finset.Icc_add_one_left_eq_Ioc]
      rfl
    _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
      Chebyshev.psi_sub_theta_le (Nat.one_le_cast.mpr hX)

theorem prime_power_error_le_envelope
    {x c : ℝ} (hx : 0 < x) (hlog : 64 ≤ Real.log x) (hc : c ≤ 1) :
    2 * Real.sqrt x * Real.log x ≤
      x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  let L : ℝ := Real.log x
  let u : ℝ := Real.sqrt L
  have hL64 : 64 ≤ L := hlog
  have hLnonneg : 0 ≤ L := by linarith
  have hunonneg : 0 ≤ u := Real.sqrt_nonneg L
  have husq : u ^ 2 = L := Real.sq_sqrt hLnonneg
  have hu4 : 4 ≤ u := by
    apply (sq_le_sq₀ (by norm_num) hunonneg).mp
    rw [husq]
    linarith
  have hcu : c * u ≤ L / 4 := by
    have := mul_le_mul_of_nonneg_right hc hunonneg
    nlinarith [mul_nonneg hunonneg (sub_nonneg.mpr hu4)]
  have hpoly : 2 * L ≤ Real.exp (L / 4) := by
    have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ L / 4)
    nlinarith [mul_nonneg hLnonneg (sub_nonneg.mpr hL64)]
  have hsqrt : Real.sqrt x = Real.exp (L / 2) := by
    rw [Real.exp_half, Real.exp_log hx]
  calc
    _ = Real.sqrt x * (2 * L) := by dsimp [L]; ring
    _ ≤ Real.sqrt x * Real.exp (L / 4) :=
      mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg x)
    _ = Real.exp (L / 2 + L / 4) := by rw [hsqrt, Real.exp_add]
    _ ≤ Real.exp (L - c * u) := Real.exp_monotone (by linarith)
    _ = x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [show L - c * u = L + (-c * u) by ring, Real.exp_add,
        show Real.exp L = x from Real.exp_log hx]

theorem norm_sum_range_smul_le_of_partial_sum_bound
    {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (w : ℕ → 𝕜) (z : ℕ → E) (N : ℕ) (R : ℝ)
    (hprefix : ∀ k ≤ N, ‖∑ i ∈ Finset.range k, z i‖ ≤ R) :
    ‖∑ i ∈ Finset.range N, w i • z i‖ ≤
      R * (‖w (N - 1)‖ +
        ∑ i ∈ Finset.range (N - 1), ‖w (i + 1) - w i‖) := by
  rw [Finset.sum_range_by_parts]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ ‖w (N - 1)‖ * R +
        ∑ i ∈ Finset.range (N - 1), ‖w (i + 1) - w i‖ * R := by
      apply add_le_add
      · exact (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (norm_nonneg _))
      · refine norm_sum_le_of_le _ fun i hi ↦ ?_
        exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
          (hprefix (i + 1) (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi)).le)
          (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul, mul_comm]

end PrimeGap186

theorem PrimeGap186.nat_floor_div_log_le_two_mul_div_log
    (y : ℝ) (hy : 4 ≤ y) :
    (Nat.floor y : ℝ) / Real.log (Nat.floor y : ℝ) ≤
      2 * y / Real.log y := by
  have hy0 : 0 ≤ y := by linarith
  have hn : 4 ≤ Nat.floor y := Nat.le_floor hy
  have hn4 : (4 : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hn
  have hny : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy0
  have hyN : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  have hySq : y ≤ (Nat.floor y : ℝ) ^ 2 := by nlinarith
  have hnlog : 0 < Real.log (Nat.floor y : ℝ) := Real.log_pos (by linarith)
  have hylog : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogs : Real.log y ≤ 2 * Real.log (Nat.floor y : ℝ) := by
    calc
      Real.log y ≤ Real.log ((Nat.floor y : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) hySq
      _ = 2 * Real.log (Nat.floor y : ℝ) := by rw [Real.log_pow]; norm_num
  apply (div_le_div_iff₀ hnlog hylog).2
  calc
    (Nat.floor y : ℝ) * Real.log y ≤
        (Nat.floor y : ℝ) * (2 * Real.log (Nat.floor y : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg _)
    _ ≤ y * (2 * Real.log (Nat.floor y : ℝ)) :=
      mul_le_mul_of_nonneg_right hny (by positivity)
    _ = (2 * y) * Real.log (Nat.floor y : ℝ) := by ring

theorem PrimeGap186.abs_psi_sub_self_le_nat_floor_error_add_one
    (y : ℝ) (hy : 0 ≤ y) :
    |Chebyshev.psi y - y| ≤
      |Chebyshev.psi (Nat.floor y : ℝ) - (Nat.floor y : ℝ)| + 1 := by
  calc
    |Chebyshev.psi y - y| =
        |(Chebyshev.psi (Nat.floor y : ℝ) - (Nat.floor y : ℝ)) +
          ((Nat.floor y : ℝ) - y)| := by
      rw [Chebyshev.psi_eq_psi_coe_floor y]
      congr 1
      ring
    _ ≤ |Chebyshev.psi (Nat.floor y : ℝ) - (Nat.floor y : ℝ)| +
        |(Nat.floor y : ℝ) - y| := abs_add_le _ _
    _ ≤ |Chebyshev.psi (Nat.floor y : ℝ) - (Nat.floor y : ℝ)| + 1 :=
      (add_le_add) le_rfl (Nat.abs_floor_sub_le hy)

theorem PrimeGap186.abs_psi_sub_self_le_mul_div_log_of_nat_bound
    (K : ℝ) (N₀ : ℕ) (hK : 0 ≤ K) (hN₀ : 4 ≤ N₀)
    (hNat : ∀ N : ℕ, N₀ ≤ N →
      |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
        K * (N : ℝ) / Real.log (N : ℝ)) :
    ∀ y : ℝ, (N₀ : ℝ) ≤ y →
      |Chebyshev.psi y - y| ≤ (2 * K + 1) * y / Real.log y := by
  intro y hy
  have hN₀real : (4 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hy4 : 4 ≤ y := hN₀real.trans hy
  have hy0 : 0 ≤ y := by linarith
  have hn : N₀ ≤ Nat.floor y := Nat.le_floor hy
  have hylog : 0 < Real.log y := Real.log_pos (by linarith)
  have hunit : 1 ≤ y / Real.log y :=
    (one_le_div₀ hylog).2 (Real.log_le_self hy0)
  calc
    |Chebyshev.psi y - y| ≤
        |Chebyshev.psi (Nat.floor y : ℝ) - (Nat.floor y : ℝ)| + 1 :=
      PrimeGap186.abs_psi_sub_self_le_nat_floor_error_add_one y hy0
    _ ≤ K * (Nat.floor y : ℝ) / Real.log (Nat.floor y : ℝ) + 1 :=
      (add_le_add) (hNat _ hn) le_rfl
    _ = K * ((Nat.floor y : ℝ) / Real.log (Nat.floor y : ℝ)) + 1 := by ring
    _ ≤ K * (2 * y / Real.log y) + y / Real.log y :=
      (add_le_add)
        (mul_le_mul_of_nonneg_left
          (PrimeGap186.nat_floor_div_log_le_two_mul_div_log y hy4) hK) hunit
    _ = (2 * K + 1) * y / Real.log y := by ring

theorem PrimeGap186.exp_neg_mul_sqrt_le_two_div_sq_mul
    (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-c * Real.sqrt t) ≤ 2 / (c ^ 2 * t) := by
  have hpow := Real.pow_div_factorial_le_exp (x := c * Real.sqrt t)
    (mul_nonneg hc.le (Real.sqrt_nonneg t)) 2
  norm_num [mul_pow, Real.sq_sqrt ht.le] at hpow
  rw [neg_mul, Real.exp_neg, inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (mul_pos (sq_pos_of_pos hc) ht)).2
  linarith

theorem PrimeGap186.abs_psi_nat_sub_self_le_mul_div_log_of_exp_bound
    (C c : ℝ) (N₀ : ℕ) (hC : 0 < C) (hc : 0 < c) (hN₀ : 4 ≤ N₀)
    (hExp : ∀ N : ℕ, N₀ ≤ N →
      |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
        C * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))))) :
    0 ≤ 2 * C / c ^ 2 ∧
      ∀ N : ℕ, N₀ ≤ N →
        |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
          (2 * C / c ^ 2) * (N : ℝ) / Real.log (N : ℝ) := by
  refine ⟨by positivity, ?_⟩
  intro N hN
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₀.trans hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hbound := PrimeGap186.exp_neg_mul_sqrt_le_two_div_sq_mul
    c (Real.log (N : ℝ)) hc hlog
  calc
    |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
        C * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := hExp N hN
    _ = (C * (N : ℝ)) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by ring
    _ ≤ (C * (N : ℝ)) * (2 / (c ^ 2 * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hC.le (Nat.cast_nonneg N))
    _ = (2 * C / c ^ 2) * (N : ℝ) / Real.log (N : ℝ) := by
      rw [← div_div]
      ring

section
open Filter Asymptotics

theorem PrimeGap186.exists_primeCounting_real_logSquare_error_of_psi_bound
    (K T : ℝ) (hK : 0 ≤ K) (hT : 4 ≤ T)
    (hpsi : ∀ y : ℝ, T ≤ y →
      |Chebyshev.psi y - y| ≤ K * y / Real.log y) :
    ∃ C Y0 : ℝ, 0 < C ∧ 2 ≤ Y0 ∧
      ∀ y : ℝ, Y0 ≤ y →
        |(Nat.primeCounting (Nat.floor y) : ℝ) -
            y / Real.log y| ≤ C * y / (Real.log y) ^ 2 := by
  have hpsiO : (fun y : ℝ => Chebyshev.psi y - y) =O[atTop]
      (fun y => y / Real.log y) := by
    refine isBigO_iff'.2 ⟨K + 1, by linarith, ?_⟩
    filter_upwards [eventually_ge_atTop T] with y hy
    have hy0 : 0 ≤ y := by linarith
    have hlog : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hy0 hlog.le)]
    calc
      |Chebyshev.psi y - y| ≤ K * y / Real.log y := hpsi y hy
      _ ≤ (K + 1) * (y / Real.log y) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hy0 hlog.le)
  have hlogO : Real.log =O[atTop] Real.sqrt :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).isBigO.congr_right
      (fun y => (Real.sqrt_eq_rpow y).symm)
  have hmul : (fun y : ℝ => Real.log y * Real.sqrt y) =O[atTop]
      (fun y => y) := by
    refine (hlogO.mul (isBigO_refl Real.sqrt atTop)).congr' .rfl ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact Real.mul_self_sqrt hy
  have hlog_ne : ∀ᶠ y : ℝ in atTop, Real.log y ≠ 0 :=
    (eventually_gt_atTop 1).mono fun _ hy => (Real.log_pos hy).ne'
  have hsqrt : Real.sqrt =O[atTop] (fun y : ℝ => y / Real.log y) :=
    (isBigO_mul_iff_isBigO_div hlog_ne).1 hmul
  have htheta : (fun y : ℝ => Chebyshev.theta y - y) =O[atTop]
      (fun y => y / Real.log y) :=
    (hpsiO.sub (Chebyshev.isBigO_psi_sub_theta_sqrt.trans hsqrt)).congr_left
      (fun y => by dsimp; ring)
  have htheta_div : (fun y : ℝ => Chebyshev.theta y / Real.log y - y / Real.log y)
      =O[atTop] (fun y => y / Real.log y ^ 2) := by
    refine (htheta.mul (isBigO_refl (fun y : ℝ => 1 / Real.log y) atTop)).congr ?_ ?_
    · intro y
      ring
    · intro y
      ring
  have hfinal : (fun y : ℝ => (Nat.primeCounting (Nat.floor y) : ℝ) -
      y / Real.log y) =O[atTop] (fun y => y / Real.log y ^ 2) :=
    (Chebyshev.primeCounting_sub_theta_div_log_isBigO.add htheta_div).congr_left
      (fun y => by ring)
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.1 hfinal
  obtain ⟨B, hB⟩ := eventually_atTop.1 hbound
  refine ⟨C, max 2 (max T B), hC, le_max_left _ _, ?_⟩
  intro y hy
  have hyT : T ≤ y := (le_max_left T B).trans ((le_max_right 2 (max T B)).trans hy)
  have hyB : B ≤ y := (le_max_right T B).trans ((le_max_right 2 (max T B)).trans hy)
  have h := hB y hyB
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith : 0 ≤ y) (sq_nonneg _))] at h
  simpa only [mul_div_assoc] using h

end

namespace PrimeGap186

noncomputable def integerIntervalResidueWeight
    (q : ℕ) (A : ℤ) (N : ℕ) (w : ℕ → ℂ)
    (x : ZMod q) : ℂ := by
  classical
  exact ∑ n ∈ Finset.range N,
    if ((A + n : ℤ) : ZMod q) = x then w n else 0

open Classical in
theorem integerIntervalResidueWeight_spec
    (q : ℕ) [NeZero q] (A : ℤ) (N : ℕ) (w : ℕ → ℂ) :
    let W : ZMod q → ℂ := integerIntervalResidueWeight q A N w
    (∀ F : ZMod q → ℂ,
      (∑ x : ZMod q, W x * F x) =
        ∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod q)) ∧
    (∀ ξ : ZMod q,
      ZMod.dft W ξ = ∑ n ∈ Finset.range N,
        w n * ZMod.stdAddChar (-(((A + n : ℤ) : ZMod q) * ξ))) ∧
    ((∑ x : ZMod q, W x) = ∑ n ∈ Finset.range N, w n) ∧
    (N = 0 → W = 0) ∧
    (q = 1 → ∀ x : ZMod q, W x = ∑ n ∈ Finset.range N, w n) := by
  dsimp only
  have pair (F : ZMod q → ℂ) :
      (∑ x : ZMod q, integerIntervalResidueWeight q A N w x * F x) =
        ∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod q) := by
    simp only [integerIntervalResidueWeight, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]
  refine ⟨pair, ?_, ?_, ?_, ?_⟩
  · intro ξ
    rw [ZMod.dft_apply]
    simpa only [smul_eq_mul, mul_comm] using
      pair (fun x => ZMod.stdAddChar (-(x * ξ)))
  · simpa using pair (fun _ => 1)
  · rintro rfl
    ext x
    simp [integerIntervalResidueWeight]
  · intro h x
    subst q
    simp [integerIntervalResidueWeight, Subsingleton.elim (_ : ZMod 1) x]

theorem four_mul_min_val_div_le_norm_stdAddChar_sub_one (q : ℕ) [NeZero q] (j : ZMod q) :
    4 * (min j.val (q - j.val) : ℝ) / (q : ℝ) ≤ ‖ZMod.stdAddChar j - 1‖ := by
  let k := j.val
  have hk : k ≤ q := (ZMod.val_lt j).le
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hk' : (k : ℝ) ≤ q := by exact_mod_cast hk
  have hz : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
  have hx : ((2 * Real.pi * ((j.val : ℝ) / q) : ℝ) : ℂ) * Complex.I =
      Complex.I * (((2 * Real.pi * ((k : ℝ) / q)) : ℝ) : ℂ) := by simp [k, mul_comm]
  rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : 2 * ((min k (q - k) : ℕ) : ℝ) / (q : ℝ) ≤
      Real.sin (Real.pi * ((k : ℝ) / q)) := by
    by_cases hhalf : 2 * k ≤ q
    · have hx0 : 0 ≤ Real.pi * ((k : ℝ) / q) := mul_nonneg Real.pi_pos.le (div_nonneg hz hq.le)
      have hxle : Real.pi * ((k : ℝ) / q) ≤ Real.pi / 2 := by
        have : 2 * (k : ℝ) ≤ q := by exact_mod_cast hhalf
        have hdiv : (k : ℝ) / q ≤ (1 : ℝ) / 2 := by
          rw [div_le_div_iff₀ hq (by norm_num)]
          linarith
        calc Real.pi * ((k : ℝ) / q) ≤ Real.pi * ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
          _ = Real.pi / 2 := by ring
      have hmin : min k (q - k) = k := Nat.min_eq_left (by omega)
      rw [hmin]
      convert Real.mul_le_sin hx0 hxle using 1
      field_simp
    · have hx0 : 0 ≤ Real.pi * (((q - k : ℕ) : ℝ) / q) := by positivity
      have hxle : Real.pi * (((q - k : ℕ) : ℝ) / q) ≤ Real.pi / 2 := by
        have : 2 * ((q - k : ℕ) : ℝ) ≤ q := by
          rw [Nat.cast_sub hk]
          have hh : (q : ℝ) ≤ 2 * k := by exact_mod_cast (Nat.le_of_not_ge hhalf)
          linarith
        have hdiv : ((q - k : ℕ) : ℝ) / q ≤ (1 : ℝ) / 2 := by
          rw [div_le_div_iff₀ hq (by norm_num)]
          linarith
        calc Real.pi * (((q - k : ℕ) : ℝ) / q) ≤ Real.pi * ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
          _ = Real.pi / 2 := by ring
      have hmin : min k (q - k) = q - k := Nat.min_eq_right (by omega)
      have hs : Real.sin (Real.pi * (((q - k : ℕ) : ℝ) / q)) =
          Real.sin (Real.pi * ((k : ℝ) / q)) := by
        rw [Nat.cast_sub hk]
        convert Real.sin_pi_sub (Real.pi * ((k : ℝ) / q)) using 2
        field_simp
      rw [hmin, ← hs]
      convert Real.mul_le_sin hx0 hxle using 1
      field_simp
  have htheta : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      calc
        Real.pi * ((k : ℝ) / q) ≤ Real.pi * (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((div_le_one hq).2 hk') Real.pi_pos.le
        _ = _ := by simp)
  rw [show (2 * Real.pi * ((k : ℝ) / q)) / 2 = Real.pi * ((k : ℝ) / q) by ring,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) htheta)]
  simp only [Nat.cast_min, Nat.cast_sub hk] at hsin
  dsimp only [k] at *
  convert (mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2)) using 1;
    ring

theorem gcd_eq_sum_totient_common_divisors (a b : ℕ) (ha : 0 < a) :
    (Nat.gcd a b : ℝ) = ∑ d ∈ a.divisors with d ∣ b, (Nat.totient d : ℝ) := by
  have heq : (Nat.gcd a b).divisors = a.divisors.filter (fun d => d ∣ b) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, ha.ne',
      (Nat.gcd_pos_of_pos_left b ha).ne']
  exact_mod_cast (heq ▸ Nat.sum_totient (Nat.gcd a b)).symm

theorem sum_pos_multiples {M : Type*} [AddCommMonoid M]
    (T d : ℕ) (hd : 0 < d) (f : ℕ → M) :
    (∑ k ∈ (Finset.Icc 1 T).filter (fun k => d ∣ k), f k) =
      ∑ i ∈ Finset.Icc 1 (T / d), f (d * i) := by
  classical
  symm
  refine Finset.sum_bij (fun i _ => d * i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd (by omega), ?_⟩, dvd_mul_right _ _⟩
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hi'.2
  · intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro k hk
    obtain ⟨⟨hk1, hkT⟩, ℓ, hℓ⟩ := Finset.mem_filter.mp hk |>.imp Finset.mem_Icc.mp id
    refine ⟨ℓ, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.pos_of_mul_pos_left (hℓ ▸ hk1)
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hℓ ▸ hkT)
    · exact hℓ.symm

theorem sum_gcd_mul_eq_sum_totient_mul (a T : ℕ) (ha : 0 < a) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 T, (Nat.gcd a k : ℝ) * u k) =
      ∑ d ∈ a.divisors, ∑ k ∈ (Finset.Icc 1 T).filter (fun k => d ∣ k),
        (Nat.totient d : ℝ) * u k := by
  classical
  simp_rw [gcd_eq_sum_totient_common_divisors a _ ha, Finset.sum_filter,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]

theorem sum_gcd_mul_inv_le_card_divisors_mul_one_add_log (a T : ℕ) (ha : 0 < a) :
    (∑ k ∈ Finset.Icc 1 T, (Nat.gcd a k : ℝ) * (k : ℝ)⁻¹) ≤
      (a.divisors.card : ℝ) * (1 + Real.log (T : ℝ)) := by
  classical
  rw [sum_gcd_mul_eq_sum_totient_mul a T ha]
  have each (d : ℕ) (hd : d ∈ a.divisors) :
      (∑ k ∈ (Finset.Icc 1 T).filter (fun k => d ∣ k),
          (Nat.totient d : ℝ) * (k : ℝ)⁻¹) ≤ 1 + Real.log (T : ℝ) := by
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 ha
    rw [sum_pos_multiples T d hd0]
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 (T / d), (i : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
        rw [Nat.cast_mul, mul_inv_rev]
        calc
          _ ≤ (d : ℝ) * ((i : ℝ)⁻¹ * (d : ℝ)⁻¹) := by
            exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = (i : ℝ)⁻¹ := by field_simp
      _ ≤ ∑ i ∈ Finset.Icc 1 T, (i : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _))
        intros; positivity
      _ = (harmonic T : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log (T : ℝ) := harmonic_le_one_add_log T
  calc
    _ ≤ ∑ _d ∈ a.divisors, (1 + Real.log (T : ℝ)) := Finset.sum_le_sum each
    _ = _ := by simp [mul_add]

theorem sum_zmod_erase_zero_eq_sum_Ico (q : ℕ) [NeZero q] (u : ℕ → ℝ) :
    (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, u ξ.val) =
      ∑ k ∈ Finset.Ico 1 q, u k := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), ZMod.val_zero,
    Finset.sum_Ico_eq_sub u (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)),
    Finset.sum_range_one]
  congr 1
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => exact Fin.sum_univ_eq_sum_range u (q + 1)

theorem sum_Ico_one_reflect (q : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico 1 q, u (q - k)) = ∑ k ∈ Finset.Ico 1 q, u k := by
  simpa using Finset.sum_Ico_reflect u 1 (m := q) (n := q) (Nat.le_succ q)

open Classical in
theorem integerIntervalResidueWeight_geometric_l1
    (q : ℕ) [NeZero q] (A : ℤ) (N : ℕ) :
    let W : ZMod q → ℂ := integerIntervalResidueWeight q A N (fun _ => 1)
    let m : ZMod q → ℕ := fun ξ => min ξ.val (q - ξ.val)
    (∀ ξ : ZMod q,
      ZMod.dft W ξ = ZMod.stdAddChar (-((A : ZMod q) * ξ)) *
        ∑ n ∈ Finset.range N, (ZMod.stdAddChar (-ξ)) ^ n) ∧
    ZMod.dft W 0 = (N : ℂ) ∧
    (∀ ξ : ZMod q, ξ ≠ 0 →
      0 < m ξ ∧
        ‖ZMod.dft W ξ‖ ≤
          min (N : ℝ) ((q : ℝ) / (2 * (m ξ : ℝ)))) ∧
    (∀ g : ℕ, g ∣ q →
      ((1 / (q : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ) ≤
        2 * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) ∧
      ((1 / (q : ℝ)) * ∑ ξ : ZMod q,
            ‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ) ≤
        (N : ℝ) * (g : ℝ) / (q : ℝ) +
          2 * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)))) := by
  dsimp only
  let W := integerIntervalResidueWeight q A N (fun _ => 1)
  have geom (ξ : ZMod q) : ZMod.dft W ξ =
      ZMod.stdAddChar (-((A : ZMod q) * ξ)) *
        ∑ n ∈ Finset.range N, (ZMod.stdAddChar (-ξ)) ^ n := by
    rw [(integerIntervalResidueWeight_spec q A N (fun _ => 1)).2.1 ξ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [one_mul]
    rw [← AddChar.map_nsmul_eq_pow]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    simp [nsmul_eq_mul]
    ring
  have zero : ZMod.dft W 0 = (N : ℂ) := by
    rw [ZMod.dft_apply_zero]
    simpa using (integerIntervalResidueWeight_spec q A N (fun _ => 1)).2.2.1
  have pt (ξ : ZMod q) (hξ : ξ ≠ 0) : 0 < min ξ.val (q - ξ.val) ∧
      ‖ZMod.dft W ξ‖ ≤ min (N : ℝ) ((q : ℝ) / (2 * ((min ξ.val (q - ξ.val) : ℕ) : ℝ))) := by
    let m := min ξ.val (q - ξ.val)
    have hm : 0 < m := lt_min (ZMod.val_pos.mpr hξ) (Nat.sub_pos_of_lt (ZMod.val_lt ξ))
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hunit (j : ZMod q) : ‖ZMod.stdAddChar j‖ = 1 := by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    have hx : ZMod.stdAddChar (-ξ) ≠ 1 := by
      intro hx
      apply hξ
      have hz : ZMod.stdAddChar (-ξ) = ZMod.stdAddChar (0 : ZMod q) := by simpa using hx
      exact neg_eq_zero.mp (ZMod.injective_stdAddChar hz)
    have hden : 4 * (m : ℝ) / (q : ℝ) ≤ ‖ZMod.stdAddChar (-ξ) - 1‖ := by
      let _ : NeZero ξ := ⟨hξ⟩
      have ht := four_mul_min_val_div_le_norm_stdAddChar_sub_one q (-ξ)
      rw [ZMod.val_neg_of_ne_zero ξ] at ht
      rw [← Nat.cast_sub (Nat.sub_le q ξ.val), Nat.sub_sub_self (ZMod.val_lt ξ).le,
        ← Nat.cast_min, min_comm] at ht
      exact ht
    have hden0 : 0 < ‖ZMod.stdAddChar (-ξ) - 1‖ :=
      lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hm') hq) hden
    refine ⟨hm, le_min ?_ ?_⟩
    · rw [geom ξ, norm_mul, hunit, one_mul]
      exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, hunit])
    · rw [geom ξ, geom_sum_eq hx, norm_mul, hunit, one_mul, norm_div]
      have hnum : ‖ZMod.stdAddChar (-ξ) ^ N - 1‖ ≤ (2 : ℝ) := by
        calc
          _ ≤ ‖ZMod.stdAddChar (-ξ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = _ := by simp [norm_pow, hunit]; norm_num
      calc
        _ ≤ (2 : ℝ) / ‖ZMod.stdAddChar (-ξ) - 1‖ := by gcongr
        _ ≤ (q : ℝ) / (2 * (m : ℝ)) := by
          apply (div_le_div_iff₀ hden0 (by positivity : (0 : ℝ) < 2 * m)).2
          have ht := (div_le_iff₀ hq).mp hden
          convert ht using 1 <;> linarith
  refine ⟨geom, zero, (fun ξ hξ => pt ξ hξ), ?_⟩
  intro g hg
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg (NeZero.pos q)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have nz : (1 / (q : ℝ)) *
      (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ)) ≤
      2 * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
    have each (ξ : ZMod q) (hξ : ξ ≠ 0) :
        (1 / (q : ℝ)) * (‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ)) ≤
          (Nat.gcd g ξ.val : ℝ) *
            ((ξ.val : ℝ)⁻¹ + ((q - ξ.val : ℕ) : ℝ)⁻¹) := by
      let k := ξ.val
      let m := min k (q - k)
      have hm : 0 < (m : ℝ) := by exact_mod_cast (pt ξ hξ).1
      have hrec : (m : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹ := by
        by_cases hk : k ≤ q - k
        · rw [show m = k from min_eq_left hk]
          exact le_add_of_nonneg_right (by positivity)
        · rw [show m = q - k from min_eq_right (Nat.le_of_not_ge hk)]
          exact le_add_of_nonneg_left (by positivity)
      have hweak : ‖ZMod.dft W ξ‖ ≤ (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
        calc
          _ ≤ (q : ℝ) / (2 * (m : ℝ)) := ((pt ξ hξ).2).trans (min_le_right _ _)
          _ ≤ (q : ℝ) / (m : ℝ) := by gcongr; linarith
          _ = (q : ℝ) * (m : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hrec hq.le
      calc
        _ ≤ (1 / (q : ℝ)) * ((q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) *
            (Nat.gcd g ξ.val : ℝ)) := by gcongr
        _ = _ := by
          dsimp only [k]
          field_simp
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, (Nat.gcd g ξ.val : ℝ) *
            ((ξ.val : ℝ)⁻¹ + ((q - ξ.val : ℕ) : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro ξ hξ
        exact each ξ (Finset.mem_erase.mp hξ).1
      _ = 2 * ∑ k ∈ Finset.Ico 1 q, (Nat.gcd g k : ℝ) * (k : ℝ)⁻¹ := by
        rw [show (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, (Nat.gcd g ξ.val : ℝ) *
              ((ξ.val : ℝ)⁻¹ + ((q - ξ.val : ℕ) : ℝ)⁻¹)) =
              ∑ k ∈ Finset.Ico 1 q, (Nat.gcd g k : ℝ) *
                ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) from
            sum_zmod_erase_zero_eq_sum_Ico q
              (fun k => (Nat.gcd g k : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹))]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        have href : (∑ k ∈ Finset.Ico 1 q, (Nat.gcd g k : ℝ) * ((q - k : ℕ) : ℝ)⁻¹) =
            ∑ k ∈ Finset.Ico 1 q, (Nat.gcd g k : ℝ) * (k : ℝ)⁻¹ := by
          calc
            _ = ∑ k ∈ Finset.Ico 1 q, (Nat.gcd g (q - k) : ℝ) * ((q - k : ℕ) : ℝ)⁻¹ := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [Nat.gcd_sub_left_right_of_dvd g (Finset.mem_Ico.mp hk).2.le hg]
            _ = _ := sum_Ico_one_reflect q (fun k => (Nat.gcd g k : ℝ) * (k : ℝ)⁻¹)
        rw [href]
        ring
      _ ≤ 2 * ∑ k ∈ Finset.Icc 1 q, (Nat.gcd g k : ℝ) * (k : ℝ)⁻¹ := by
        gcongr
        exact Finset.Ico_subset_Icc_self
      _ ≤ _ := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left (sum_gcd_mul_inv_le_card_divisors_mul_one_add_log g q hgpos)
            (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨nz, ?_⟩
  rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod q)) _ (Finset.mem_univ 0),
    mul_add]
  rw [show ZMod.dft (integerIntervalResidueWeight q A N (fun _ => 1)) 0 = (N : ℂ) from zero]
  simp only [Complex.norm_natCast, ZMod.val_zero, Nat.gcd_zero_right]
  convert (add_le_add_right nz ((1 / (q : ℝ)) * ((N : ℝ) * g))) using 1 <;>
    dsimp only [W] at *
  all_goals ring

open Classical in
theorem integerIntervalResidueWeight_variation_and_derivative
    (q : ℕ) [NeZero q] (A : ℤ) (N : ℕ) :
    (∀ (w : ℕ → ℂ) (g : ℕ), g ∣ q →
      let V : ℝ := if N = 0 then 0 else
        ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
      (1 / (q : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖ZMod.dft (integerIntervalResidueWeight q A N w) ξ‖ *
              (Nat.gcd g ξ.val : ℝ) ≤
        2 * V * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) ∧
    (∀ (f : ℝ → ℂ) (X B D : ℝ),
      0 < X → 0 ≤ B → 0 ≤ D →
      (∀ t ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ)),
        DifferentiableAt ℝ f t) →
      (∀ t ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ)),
        ‖f t‖ ≤ B ∧ ‖deriv f t‖ ≤ D / X) →
      ∀ g : ℕ, g ∣ q →
        (1 / (q : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ‖ZMod.dft (integerIntervalResidueWeight q A N
                (fun n => f ((A : ℝ) + (n : ℝ)))) ξ‖ *
                  (Nat.gcd g ξ.val : ℝ) ≤
          2 * (B + (N : ℝ) * D / X) * (g.divisors.card : ℝ) *
            (1 + Real.log (q : ℝ))) := by
  have hB (L g : ℕ) (hg : g ∣ q) :
      (1 / (q : ℝ)) *
          (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖ZMod.dft (integerIntervalResidueWeight q A L (fun _ => 1)) ξ‖ *
              (Nat.gcd g ξ.val : ℝ)) ≤
        2 * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) :=
    ((integerIntervalResidueWeight_geometric_l1 q A L).2.2.2 g hg).1
  have abel (w : ℕ → ℂ) (ξ : ZMod q) :
      ZMod.dft (integerIntervalResidueWeight q A N w) ξ =
        w (N - 1) * ZMod.dft (integerIntervalResidueWeight q A N (fun _ => 1)) ξ -
          ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) *
            ZMod.dft (integerIntervalResidueWeight q A (i + 1) (fun _ => 1)) ξ := by
    have uch (L : ℕ) : ZMod.dft (integerIntervalResidueWeight q A L (fun _ => 1)) ξ =
        ∑ i ∈ Finset.range L, ZMod.stdAddChar (-(((A + i : ℤ) : ZMod q) * ξ)) := by
      simpa using (integerIntervalResidueWeight_spec q A L (fun _ => 1)).2.1 ξ
    rw [(integerIntervalResidueWeight_spec q A N w).2.1 ξ]
    simpa only [smul_eq_mul, ← uch] using Finset.sum_range_by_parts w
      (fun i => ZMod.stdAddChar (-(((A + i : ℤ) : ZMod q) * ξ))) N
  have var (w : ℕ → ℂ) (g : ℕ) (hg : g ∣ q) :
      let V : ℝ := if N = 0 then 0 else
        ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
      (1 / (q : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖ZMod.dft (integerIntervalResidueWeight q A N w) ξ‖ *
              (Nat.gcd g ξ.val : ℝ) ≤
        2 * V * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
    dsimp only
    by_cases hN : N = 0
    · subst N
      simp [integerIntervalResidueWeight, ZMod.dft_apply]
    simp only [hN, ↓reduceIte]
    have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    let U : ℕ → ZMod q → ℂ := fun L => integerIntervalResidueWeight q A L (fun _ => 1)
    let Δ : ℕ → ℝ := fun i => ‖w (i + 1) - w i‖
    have pt (ξ : ZMod q) :
        ‖ZMod.dft (integerIntervalResidueWeight q A N w) ξ‖ ≤
          ‖w (N - 1)‖ * ‖ZMod.dft (U N) ξ‖ +
            ∑ i ∈ Finset.range (N - 1), Δ i * ‖ZMod.dft (U (i + 1)) ξ‖ := by
      rw [abel]
      exact norm_sub_le_of_le (norm_mul_le _ _)
        (norm_sum_le_of_le _ fun _ _ => norm_mul_le _ _)
    have H : (1 / (q : ℝ)) *
        (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ‖ZMod.dft (integerIntervalResidueWeight q A N w) ξ‖ * (Nat.gcd g ξ.val : ℝ)) ≤
          ‖w (N - 1)‖ * ((1 / (q : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ‖ZMod.dft (U N) ξ‖ * (Nat.gcd g ξ.val : ℝ)) +
            ∑ i ∈ Finset.range (N - 1), Δ i * ((1 / (q : ℝ)) *
              ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
                ‖ZMod.dft (U (i + 1)) ξ‖ * (Nat.gcd g ξ.val : ℝ)) := by
      calc
        _ ≤ (1 / (q : ℝ)) * (∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            (‖w (N - 1)‖ * ‖ZMod.dft (U N) ξ‖ +
              ∑ i ∈ Finset.range (N - 1), Δ i * ‖ZMod.dft (U (i + 1)) ξ‖) *
              (Nat.gcd g ξ.val : ℝ)) := by
          gcongr with ξ hξ
          exact pt ξ
        _ = _ := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          rw [mul_add]
          simp_rw [Finset.mul_sum, mul_assoc]
          simp only [mul_left_comm]
    calc
      _ ≤ _ := H
      _ ≤ (‖w (N - 1)‖ + ∑ i ∈ Finset.range (N - 1), Δ i) *
            (2 * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
          rw [add_mul, Finset.sum_mul]
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hB N g hg) (norm_nonneg _)
          · apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hB (i + 1) g hg) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨var, ?_⟩
  intro f X B D hX hB0 hD hdiff hbnd g hg
  have hDX : 0 ≤ D / X := div_nonneg hD hX.le
  have bounds {n : ℕ} (hn : n ≤ N) :
      ((A : ℝ) + (n : ℝ)) ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ)) := by
    constructor
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · have hh : (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith
  have hadj (i : ℕ) (hi : i ∈ Finset.range (N - 1)) :
      ‖f ((A : ℝ) + (↑(i + 1) : ℝ)) - f ((A : ℝ) + (i : ℝ))‖ ≤ D / X := by
    have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
    calc
      _ ≤ (D / X) * ‖((A : ℝ) + (↑(i + 1) : ℝ)) - ((A : ℝ) + (i : ℝ))‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le hdiff (fun t ht => (hbnd t ht).2)
          (convex_Icc _ _) (bounds (by omega)) (bounds hi')
      _ = D / X := by simp
  have hlog : 0 ≤ 1 + Real.log (q : ℝ) := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    linarith [Real.log_nonneg hq]
  calc
    _ ≤ 2 * (if N = 0 then 0 else
          ‖f ((A : ℝ) + (N - 1 : ℕ))‖ +
            ∑ n ∈ Finset.range (N - 1), ‖f ((A : ℝ) + (↑(n + 1) : ℝ)) - f ((A : ℝ) + n)‖) *
          (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) :=
      var (fun n => f ((A : ℝ) + (n : ℝ))) g hg
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hlog
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      split_ifs with hN
      · subst N; simpa using hB0
      · calc
          _ ≤ B + ∑ _ ∈ Finset.range (N - 1), D / X := by
            gcongr
            · exact (hbnd _ (bounds (by omega))).1
            · exact hadj _ ‹_›
          _ ≤ B + (N : ℝ) * D / X := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hc : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
            simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hc hDX

theorem nat_Ico_one_eq_Icc_sub_one (K : ℕ) : Finset.Ico 1 K = Finset.Icc 1 (K - 1) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

theorem sum_range_erase_eq_sum_displacements {M : Type*} [AddCommMonoid M] (K : ℕ) (c : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range K, ∑ l ∈ (Finset.range K).erase k, c k l) =
      ∑ h ∈ Finset.Ico 1 K, ∑ l ∈ Finset.range (K - h), (c (l + h) l + c l (l + h)) := by
  classical
  have split (k : ℕ) (hk : k ∈ Finset.range K) :
      (Finset.range K).erase k = Finset.Ico 0 k ∪ Finset.Ico (k + 1) K := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have := Finset.mem_range.mp hk
    omega
  have dj (k : ℕ) : Disjoint (Finset.Ico 0 k) (Finset.Ico (k + 1) K) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_Ico]
    omega
  calc
    _ = (∑ k ∈ Finset.Ico 0 K, ∑ l ∈ Finset.Ico 0 k, (c k l + c l k)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [← Finset.sum_Ico_Ico_comm' 0 K c]
      rw [← Finset.sum_add_distrib]
      rw [Nat.Ico_zero_eq_range K]
      apply Finset.sum_congr rfl
      intro k hk
      rw [split k hk, Finset.sum_union (dj k)]
    _ = _ := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨k, l⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hk, hl⟩
        simp only [Finset.mem_Ico] at hk hl
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
        omega
      · rintro ⟨k, l⟩ hk ⟨k', l'⟩ hk' he
        have h1 := Finset.mem_Ico.mp (Finset.mem_sigma.mp hk).2
        have h2 := Finset.mem_Ico.mp (Finset.mem_sigma.mp hk').2
        injection he with he1 he2
        dsimp at *
        congr 1; omega
      · rintro ⟨h, l⟩ hh
        rcases Finset.mem_sigma.mp hh with ⟨hh, hl⟩
        simp only [Finset.mem_Ico, Finset.mem_range] at hh hl
        refine ⟨⟨l + h, l⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Ico]
          omega
        · simp
      · rintro ⟨k, l⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hk, hl⟩
        simp only [Finset.mem_Ico] at hk hl
        dsimp at *
        congr 2 <;> omega

open Classical in
theorem finite_periodic_factor_van_der_corput
    (A : ℤ) (N r K : ℕ) (hr : 0 < r) (hK : 0 < K)
    (R S : ℤ → ℂ) (hR : Function.Periodic R (r : ℤ))
    (hRnorm : ∀ n : ℤ, ‖R n‖ ≤ 1)
    (hSnorm : ∀ n : ℤ, ‖S n‖ ≤ 1) :
    ‖∑ n ∈ Finset.range N, R (A + n) * S (A + n)‖ ^ 2 ≤
      (((N + (K - 1) * r : ℕ) : ℝ) / (K : ℝ) ^ 2) *
        ((K : ℝ) * (N : ℝ) +
          2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) *
            ‖∑ n ∈ Finset.range (N - h * r),
              S (A + (n : ℤ) + ((h * r : ℕ) : ℤ)) * star (S (A + n))‖) := by
  let T : ℤ → ℂ := fun t => if t ∈ Finset.Ico (0 : ℤ) (N : ℤ) then S (A + t) else 0
  let I : Finset ℤ := Finset.Ico (-(((K - 1) * r : ℕ) : ℤ)) (N : ℤ)
  have shiftsize (k : ℕ) (hk : k < K) :
      ((k * r : ℕ) : ℤ) ≤ (((K - 1) * r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right r (show k ≤ K - 1 by omega))
  have single (k : ℕ) (hk : k < K) :
      (∑ t ∈ I, R (A + t) * T (t + ((k * r : ℕ) : ℤ))) =
        ∑ n ∈ Finset.range N, R (A + n) * S (A + n) := by
    have hh (t : ℤ) : R (A + t) * T (t + ((k * r : ℕ) : ℤ)) =
        if t + ((k * r : ℕ) : ℤ) ∈ Finset.Ico (0 : ℤ) (N : ℤ) then
          R (A + t) * S (A + (t + ((k * r : ℕ) : ℤ))) else 0 := by
      simp only [T, mul_ite, mul_zero]
    simp_rw [hh]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t + ((k * r : ℕ) : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro t ht
      have hx := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).2
      rw [Finset.mem_range]
      exact (Int.toNat_lt hx.1).2 hx.2
    · intro t ht u hu he
      have ht0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).2).1
      have hu0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).2).1
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      rw [Int.toNat_of_nonneg ht0, Int.toNat_of_nonneg hu0] at this
      omega
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      refine ⟨(n : ℤ) - ((k * r : ℕ) : ℤ), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        have hs := shiftsize k hk
        constructor
        · exact Finset.mem_Ico.mpr (by
            constructor
            · have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
              omega
            · have : (0 : ℤ) ≤ ((k * r : ℕ) : ℤ) := Int.natCast_nonneg _
              have hn'' : (n : ℤ) < (N : ℤ) := by exact_mod_cast hn'
              omega)
        · apply Finset.mem_Ico.mpr
          simp only [sub_add_cancel]
          constructor
          · exact Int.natCast_nonneg _
          · exact_mod_cast hn'
      · simp
    · intro t ht
      have hp := (Finset.mem_filter.mp ht).2
      have hx0 : 0 ≤ t + (k : ℤ) * (r : ℤ) := by
        simpa only [Nat.cast_mul] using (Finset.mem_Ico.mp hp).1
      dsimp
      rw [Int.toNat_of_nonneg hx0]
      congr 1
      rw [← hR.nat_mul k (A + t)]
      ring_nf
  let C : ℕ → ℂ := fun h => ∑ n ∈ Finset.range (N - h * r),
      S (A + (n : ℤ) + ((h * r : ℕ) : ℤ)) * star (S (A + (n : ℤ)))
  let Z : ℕ → ℕ → ℂ := fun k l =>
      ∑ t ∈ I, T (t + ((k * r : ℕ) : ℤ)) * star (T (t + ((l * r : ℕ) : ℤ)))
  have overlap (l h : ℕ) (hlh : l + h < K) : Z (l + h) l = C h := by
    have hplus : (((l + h) * r : ℕ) : ℤ) = ((l * r : ℕ) : ℤ) + ((h * r : ℕ) : ℤ) := by
      push_cast
      ring
    have hr0 : (0 : ℤ) ≤ ((h * r : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact mul_nonneg (Int.natCast_nonneg _) (by exact_mod_cast hr.le)
    have hh (t : ℤ) : T (t + (((l + h) * r : ℕ) : ℤ)) *
        star (T (t + ((l * r : ℕ) : ℤ))) =
          if 0 ≤ t + ((l * r : ℕ) : ℤ) ∧ t + ((l * r : ℕ) : ℤ) + ((h * r : ℕ) : ℤ) < (N : ℤ) then
            S (A + (t + ((l * r : ℕ) : ℤ)) + ((h * r : ℕ) : ℤ)) *
              star (S (A + (t + ((l * r : ℕ) : ℤ)))) else 0 := by
      rw [hplus]
      by_cases ht : 0 ≤ t + ((l * r : ℕ) : ℤ) ∧
          t + ((l * r : ℕ) : ℤ) + ((h * r : ℕ) : ℤ) < (N : ℤ)
      · have hleft : t + (((l * r : ℕ) : ℤ) + ((h * r : ℕ) : ℤ)) ∈
            Finset.Ico (0 : ℤ) (N : ℤ) := Finset.mem_Ico.mpr (by omega)
        have hright : t + (((l * r : ℕ) : ℤ)) ∈ Finset.Ico (0 : ℤ) (N : ℤ) :=
          Finset.mem_Ico.mpr (by omega)
        simp only [T, ite_eq_left hleft, ite_eq_left hright, ite_eq_left ht]
        congr 1; ring_nf
      · simp only [T]
        by_cases ht0 : t + ((l * r : ℕ) : ℤ) ∈ Finset.Ico (0 : ℤ) (N : ℤ)
        · simp only [ite_eq_left ht0]
          have ht1 : t + (((l * r : ℕ) : ℤ) + ((h * r : ℕ) : ℤ)) ∉
              Finset.Ico (0 : ℤ) (N : ℤ) := by
            have ha := Finset.mem_Ico.mp ht0
            simp only [Finset.mem_Ico, not_and] at ht ⊢
            omega
          simp only [ite_eq_right ht, ite_eq_right ht1, zero_mul]
        · simp only [ite_eq_right ht, ite_eq_right ht0, star_zero, mul_zero]
    dsimp only [Z, C]
    simp_rw [hh]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t + ((l * r : ℕ) : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro t ht
      have hx := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_range]
      apply (Int.toNat_lt hx.1).2
      have hh' : h * r ≤ N := by exact_mod_cast (le_of_lt (by omega : (((h * r : ℕ) : ℤ)) < N))
      rw [Int.ofNat_sub hh']
      omega
    · intro t ht u hu he
      have ht0 := (Finset.mem_filter.mp ht).2.1
      have hu0 := (Finset.mem_filter.mp hu).2.1
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      rw [Int.toNat_of_nonneg ht0, Int.toNat_of_nonneg hu0] at this
      omega
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      have hn'' : ((n : ℤ) + ((h * r : ℕ) : ℤ)) < (N : ℤ) := by
        exact_mod_cast (Nat.lt_sub_iff_add_lt.mp hn')
      refine ⟨(n : ℤ) - ((l * r : ℕ) : ℤ), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        have hs := shiftsize l (by omega)
        constructor
        · apply Finset.mem_Ico.mpr
          have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
          have hl0 : (0 : ℤ) ≤ ((l * r : ℕ) : ℤ) := Int.natCast_nonneg _
          exact ⟨by omega, by omega⟩
        · simp only [sub_add_cancel]
          exact ⟨Int.natCast_nonneg _, hn''⟩
      · simp
    · intro t ht
      have hx0 := (Finset.mem_filter.mp ht).2.1
      have hx' : (0 : ℤ) ≤ t + (l : ℤ) * (r : ℤ) := by
        simpa only [Nat.cast_mul] using hx0
      dsimp
      rw [Int.toNat_of_nonneg hx']
  have swap (k l : ℕ) : Z l k = star (Z k l) := by
    simp only [Z, star_sum, star_mul, star_star, mul_comm]
  have cardI : I.card = N + (K - 1) * r := by
    rw [show I.card = (Finset.Ico (-(((K - 1) * r : ℕ) : ℤ)) (N : ℤ)).card from rfl,
      Int.card_Ico]
    have heq : ((N : ℤ) - (-(((K - 1) * r : ℕ) : ℤ))) = (N + (K - 1) * r : ℕ) := by
      simp
    rw [heq, Int.toNat_natCast]
  have avg : (K : ℂ) * (∑ n ∈ Finset.range N, R (A + n) * S (A + n)) =
      ∑ t ∈ I, R (A + t) * (∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ))) := by
    have ex : (∑ t ∈ I, R (A + t) *
            (∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ)))) =
          ∑ k ∈ Finset.range K, ∑ t ∈ I, R (A + t) * T (t + ((k * r : ℕ) : ℤ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [ex]
    have hc : (∑ k ∈ Finset.range K, ∑ t ∈ I, R (A + t) * T (t + ((k * r : ℕ) : ℤ))) =
        ∑ _ ∈ Finset.range K, (∑ n ∈ Finset.range N, R (A + n) * S (A + n)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact single k (Finset.mem_range.mp hk)
    rw [hc]
    simp [Finset.sum_const, nsmul_eq_mul]
  have lhs_le : (K : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, R (A + n) * S (A + n)‖ ^ 2 ≤
      (I.card : ℝ) * ∑ t ∈ I, ‖∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ))‖ ^ 2 := by
    calc
      _ = ‖(K : ℂ) * (∑ n ∈ Finset.range N, R (A + n) * S (A + n))‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_natCast, mul_pow]
      _ ≤ (∑ t ∈ I, ‖∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ))‖) ^ 2 := by
        rw [avg]
        apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (by intros; positivity))).2
        refine norm_sum_le_of_le _ fun t _ => ?_
        rw [norm_mul]
        nlinarith [hRnorm (A + t), norm_nonneg
          (∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ)))]
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have sq_expand : (∑ t ∈ I, ‖∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ))‖ ^ 2) =
      (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, Z k l).re := by
    have ht (t : ℤ) : ‖∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ))‖ ^ 2 =
        (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          T (t + ((k * r : ℕ) : ℤ)) * star (T (t + ((l * r : ℕ) : ℤ)))).re := by
      rw [← Finset.sum_mul_sum, ← star_sum, ← starRingEnd_apply, Complex.mul_conj']
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    calc
      _ = (∑ t ∈ I, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          T (t + ((k * r : ℕ) : ℤ)) * star (T (t + ((l * r : ℕ) : ℤ)))).re := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro t ht'
        exact ht t
      _ = _ := by
        dsimp only [Z]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_comm]
  have cr0 : (C 0).re ≤ N := by
    apply le_trans (Complex.re_le_norm (C 0))
    simp only [C, zero_mul, Nat.sub_zero, Nat.cast_zero, add_zero]
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := by
        refine norm_sum_le_of_le _ fun n _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [hSnorm (A + n), norm_nonneg (S (A + (n : ℤ)))]
      _ = _ := by simp
  have sq_le : (∑ t ∈ I, ‖∑ k ∈ Finset.range K, T (t + ((k * r : ℕ) : ℤ))‖ ^ 2) ≤
      (K : ℝ) * (N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) * ‖C h‖ := by
    rw [sq_expand]
    have decomp : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, Z k l) =
        (∑ k ∈ Finset.range K, Z k k) +
        (∑ h ∈ Finset.Icc 1 (K - 1), ∑ l ∈ Finset.range (K - h),
            (C h + star (C h))) := by
      calc
        _ = (∑ k ∈ Finset.range K, Z k k) + (∑ k ∈ Finset.range K,
            ∑ l ∈ (Finset.range K).erase k, Z k l) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          simpa [add_comm] using (Finset.sum_erase_add (Finset.range K) (Z k) hk).symm
        _ = _ := by
          rw [sum_range_erase_eq_sum_displacements, nat_Ico_one_eq_Icc_sub_one K]
          congr 1
          apply Finset.sum_congr rfl
          intro h hh
          apply Finset.sum_congr rfl
          intro l hl
          have hlh : l + h < K := by
            have := Finset.mem_range.mp hl
            omega
          rw [show Z l (l + h) = star (Z (l + h) l) from swap (l + h) l,
            overlap l h hlh]
    rw [decomp, Complex.add_re]
    rw [Complex.re_sum, Complex.re_sum]
    calc
      _ = (K : ℝ) * (C 0).re +
          ∑ h ∈ Finset.Icc 1 (K - 1), ((K - h : ℕ) : ℝ) * (2 * (C h).re) := by
        congr 1
        · calc
            _ = ∑ _ ∈ Finset.range K, (C 0).re := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [show Z k k = C 0 by simpa using overlap k 0 (by
                  simpa using Finset.mem_range.mp hk)]
            _ = _ := by simp
        · simp_rw [Complex.re_sum, Complex.add_re,
            show ∀ c : ℂ, (star c).re = c.re from (by simp [← starRingEnd_apply])]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          apply Finset.sum_congr rfl
          intro h hh
          ring
      _ ≤ _ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left cr0 (Nat.cast_nonneg _)
        · rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro h hh
          rw [← Nat.cast_sub ((Finset.mem_Icc.mp hh).2.trans (Nat.sub_le K 1))]
          have := Complex.re_le_norm (C h)
          nlinarith [show (0 : ℝ) ≤ (K - h : ℕ) by exact_mod_cast Nat.zero_le (K - h)]
  have hK0 : 0 < (K : ℝ) ^ 2 := pow_pos (by exact_mod_cast hK) _
  have hlen := mul_le_mul_of_nonneg_left sq_le
    (show (0 : ℝ) ≤ I.card from Nat.cast_nonneg _)
  rw [cardI] at lhs_le hlen
  have htotal := lhs_le.trans hlen
  change ‖∑ n ∈ Finset.range N, R (A + n) * S (A + n)‖ ^ 2 ≤
    (((N + (K - 1) * r : ℕ) : ℝ) / (K : ℝ) ^ 2) *
      ((K : ℝ) * (N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) * ‖C h‖)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hK0).2
  rw [mul_comm]
  exact htotal

open Classical in
theorem reciprocal_differencing_gcd_sums
    (s K : ℕ) (hs : 0 < s) :
    (∑ h ∈ Finset.Icc 1 K, (Nat.gcd s h : ℝ)) ≤
      (K : ℝ) * (s.divisors.card : ℝ) ∧
    (∑ k ∈ Finset.range K, ∑ l ∈ (Finset.range K).erase k,
        Real.sqrt (Nat.gcd s (Nat.dist k l) : ℝ)) =
      (2 * ∑ h ∈ Finset.Icc 1 (K - 1),
        (K - h : ℝ) * Real.sqrt (Nat.gcd s h : ℝ)) ∧
    (∑ k ∈ Finset.range K, ∑ l ∈ (Finset.range K).erase k,
        Real.sqrt (Nat.gcd s (Nat.dist k l) : ℝ)) ≤
      2 * (K : ℝ) ^ 2 * (s.divisors.card : ℝ) ∧
    (∀ r : ℕ, Nat.Coprime s r → ∀ h : ℕ,
      Nat.gcd s (r * h) = Nat.gcd s h) := by
  have first : (∑ h ∈ Finset.Icc 1 K, (Nat.gcd s h : ℝ)) ≤
      (K : ℝ) * (s.divisors.card : ℝ) := by
    have := sum_gcd_mul_eq_sum_totient_mul s K hs (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    calc
      _ ≤ ∑ _d ∈ s.divisors, (K : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hs
        rw [sum_pos_multiples K d hd0, Finset.sum_const, Nat.card_Icc]
        have hle : (Nat.totient d) * (K / d) ≤ K := by
          calc
            _ ≤ d * (K / d) := Nat.mul_le_mul_right _ (Nat.totient_le d)
            _ ≤ K := Nat.mul_div_le _ _
        norm_num
        exact_mod_cast (show K / d * (Nat.totient d) ≤ K by simpa [mul_comm] using hle)
      _ = _ := by simp [mul_comm]
  have pairs : (∑ k ∈ Finset.range K, ∑ l ∈ (Finset.range K).erase k,
        Real.sqrt (Nat.gcd s (Nat.dist k l) : ℝ)) =
      (2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) * Real.sqrt (Nat.gcd s h : ℝ)) := by
    rw [sum_range_erase_eq_sum_displacements, nat_Ico_one_eq_Icc_sub_one K]
    simp_rw [Nat.dist_eq_sub_of_le_right (Nat.le_add_right _ _),
      Nat.dist_eq_sub_of_le (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Nat.cast_sub ((Finset.mem_Icc.mp hh).2.trans (Nat.sub_le K 1))]
    ring
  refine ⟨first, pairs, ?_, ?_⟩
  · rw [pairs]
    calc
      _ ≤ 2 * ((K : ℝ) * ∑ h ∈ Finset.Icc 1 (K - 1), (Nat.gcd s h : ℝ)) := by
        gcongr
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro h hh
        have hs1 : (1 : ℝ) ≤ (Nat.gcd s h : ℝ) := by
          exact_mod_cast (Nat.gcd_pos_of_pos_left _ hs)
        have hrt : Real.sqrt (Nat.gcd s h : ℝ) ≤ (Nat.gcd s h : ℝ) :=
          Real.sqrt_le_self_iff.mpr (Or.inr hs1)
        exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) hrt
          (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ 2 * ((K : ℝ) * ∑ h ∈ Finset.Icc 1 K, (Nat.gcd s h : ℝ)) := by
        gcongr
        exact Nat.sub_le K 1
      _ ≤ _ := by
        calc
          _ ≤ 2 * ((K : ℝ) * ((K : ℝ) * (s.divisors.card : ℝ))) := by gcongr
          _ = _ := by ring
  · intro r hc h
    exact hc.symm.gcd_mul_left_cancel_right h

theorem trial_sieve_density_pos : 0 < (2624989 : ℝ) / 10 ^ 7 := by
  norm_num

theorem presievingModulus_admissibleTuple_eq (x : ℝ) :
    presievingModulus PrimeGap186.admissibleTuple x =
      ∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ ∪
        PrimeGap186.admissibleTuple.biUnion (fun h =>
          PrimeGap186.admissibleTuple.biUnion (fun k => (Nat.dist h k).primeFactors)), p := rfl

theorem tendsto_fragment_normalizer_admissibleTuple (ζ : ℝ) (hζ : 0 < ζ) :
    Tendsto
      (fun x : ℝ =>
        harmonicFragmentMass (presievingModulus PrimeGap186.admissibleTuple x)
            (x ^ ((2624989 : ℝ) / 10 ^ 7)) ζ /
          fragmentNormalization (presievingModulus PrimeGap186.admissibleTuple x)
            (x ^ ((2624989 : ℝ) / 10 ^ 7)))
      atTop (nhds (Real.exp Real.eulerMascheroniConstant * ζ)) :=
  harmonic_fragment_normalizer_tendsto PrimeGap186.admissibleTuple _ ζ trial_sieve_density_pos hζ

theorem tendsto_prime_band_admissibleTuple (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) :
    Tendsto
      (fun x : ℝ =>
        ∑ p ∈ (fragmentPrimes (presievingModulus PrimeGap186.admissibleTuple x)
            (x ^ ((2624989 : ℝ) / 10 ^ 7)) β).filter
          (fun p : ℕ => (x ^ ((2624989 : ℝ) / 10 ^ 7)) ^ α < (p : ℝ)),
            (p : ℝ)⁻¹)
      atTop (nhds (Real.log (β / α))) :=
  presieved_prime_band_tendsto PrimeGap186.admissibleTuple _ α β trial_sieve_density_pos hα hαβ

theorem one_mem_fragment_divisors (W : ℕ) (R ζ : ℝ) :
    1 ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors := by
  rw [Nat.one_mem_divisors]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).ne_zero

theorem source_fragment_support (W : ℕ) (R ζ : ℝ) (hcap : 1 ≤ R ^ ζ) (r : ℕ) :
    r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors ↔
      Squarefree r ∧ Nat.Coprime r W ∧
        (((max 1 (r.primeFactors.sup id) : ℕ) : ℝ) ≤ R ^ ζ) :=
  mem_fragment_divisors_iff W R ζ hcap r

theorem harmonicFragmentMass_zero_modulus (R ζ : ℝ) : harmonicFragmentMass 0 R ζ = 1 := by
  simp [harmonicFragmentMass, fragmentPrimes]

theorem harmonicFragmentMass_zero_cap (W : ℕ) (R : ℝ) : harmonicFragmentMass W R 0 = 1 := by
  have hprime : Nat.primesLE 1 = ∅ := by decide
  simp [harmonicFragmentMass, fragmentPrimes, hprime]

theorem harmonic_seed_expectation_zero_cutoff (W : ℕ) (R ζ : ℝ) :
    (∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors, (Nat.totient r : ℝ)⁻¹ *
      ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ (0 : ℝ)),
        Real.log p / Real.log R) / harmonicFragmentMass W R ζ = 0 := by
  have he (r : ℕ) : r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ 1) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp
    exact not_le.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  simp only [Real.rpow_zero, he, Finset.sum_empty, mul_zero, Finset.sum_const_zero, zero_div]

theorem uniform_seed_source_normalization (H : Finset ℕ) (ρ ζ : ℝ)
    (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      let W := presievingModulus H x
      let R := x ^ ρ
      let Q : ℕ := ∏ p ∈ fragmentPrimes W R ζ, p
      (∑ r ∈ Q.divisors, (Nat.totient r : ℝ)⁻¹ *
        ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
          Real.log p / Real.log R) / fragmentNormalization W R ≤
        (Real.exp Real.eulerMascheroniConstant * ζ + 1) * ε +
          ((Real.exp Real.eulerMascheroniConstant * ζ + 1) * C) / Real.log R := by
  obtain ⟨C, hC, hbound⟩ := harmonic_small_seed_first_moment_bound
  refine ⟨C, hC, ?_⟩
  have hlim := harmonic_fragment_normalizer_tendsto H ρ ζ hρ hζ
  have hL : 0 < Real.exp Real.eulerMascheroniConstant * ζ :=
    mul_pos (Real.exp_pos _) hζ
  have hu := hlim.eventually_lt_const (by linarith :
    Real.exp Real.eulerMascheroniConstant * ζ <
      Real.exp Real.eulerMascheroniConstant * ζ + 1)
  have hl := hlim.eventually_const_lt hL
  filter_upwards [(tendsto_rpow_atTop hρ).eventually_gt_atTop 1, hu, hl]
    with x hR hu hl
  intro ε hε
  let W := presievingModulus H x
  let R := x ^ ρ
  let M := harmonicFragmentMass W R ζ
  let B := fragmentNormalization W R
  let V := ∑ r ∈ (∏ p ∈ fragmentPrimes W R ζ, p).divisors, (Nat.totient r : ℝ)⁻¹ *
    ∑ p ∈ r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R ^ ε),
      Real.log p / Real.log R
  change V / B ≤ (Real.exp Real.eulerMascheroniConstant * ζ + 1) * ε +
    ((Real.exp Real.eulerMascheroniConstant * ζ + 1) * C) / Real.log R
  have hM : 0 < M := by
    dsimp [M]
    rw [harmonic_fragment_mass_eq_product]
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast Nat.one_lt_of_mem_primesLE (Finset.mem_filter.mp hp).1
    positivity
  have hB : B ≠ 0 := by
    intro hzero
    change 0 < M / B at hl
    simp [hzero] at hl
  have hprob : 0 ≤ V / M ∧ V / M ≤ ε + C / Real.log R :=
    hbound W R ζ ε hR hε
  have hlog : 0 < Real.log R := Real.log_pos hR
  calc
    V / B = (V / M) * (M / B) := by field_simp
    _ ≤ (ε + C / Real.log R) * (M / B) :=
      mul_le_mul_of_nonneg_right hprob.2 hl.le
    _ ≤ (ε + C / Real.log R) * (Real.exp Real.eulerMascheroniConstant * ζ + 1) :=
      mul_le_mul_of_nonneg_left hu.le (by positivity)
    _ = _ := by ring

end PrimeGap186

namespace MeasureTheory

theorem ProbabilityMeasure.toFiniteMeasure_map
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ProbabilityMeasure Ω) {f : Ω → Ω'}
    (hf : AEMeasurable f (μ : Measure Ω)) :
    (μ.map f).toFiniteMeasure = μ.toFiniteMeasure.map f := by
  apply FiniteMeasure.eq_of_forall_apply_eq
  intro s hs
  exact (μ.map_apply hf hs).trans (μ.toFiniteMeasure.map_apply_of_aemeasurable hf hs).symm

end MeasureTheory
