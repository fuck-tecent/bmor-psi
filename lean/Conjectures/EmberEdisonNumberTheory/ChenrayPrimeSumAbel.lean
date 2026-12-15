import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin.Goldbach.DoubleSieveBoxPrime
import Conjectures.EmberEdisonNumberTheory.ChenraySwitchedPremises.Premises
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# Abel summation for the ChenRay prime sum

The endpoints may be zero and may have the same natural-number floor.
-/

open Finset MeasureTheory

namespace ChenRay.Switched

/-- The number of primes at most the natural-number floor of `t`, cast to `ℝ`. -/
noncomputable def primeCount (t : ℝ) : ℝ :=
  (((Finset.range (Nat.floor t + 1)).filter Nat.Prime).card : ℝ)

private noncomputable def primeIndicator (n : ℕ) : ℝ :=
  if n.Prime then 1 else 0

private theorem sum_primeIndicator (t : ℝ) :
    (∑ n ∈ Finset.Icc 0 (Nat.floor t), primeIndicator n) = primeCount t := by
  classical
  unfold primeIndicator primeCount
  rw [← Nat.range_succ_eq_Icc_zero, ← Finset.sum_filter]
  simp

private theorem psum_eq_sum_mul_indicator (t : ℝ) :
    psum t = ∑ n ∈ Finset.Icc 0 (Nat.floor t), (n : ℝ) * primeIndicator n := by
  classical
  unfold psum primeIndicator
  rw [Nat.range_succ_eq_Icc_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime <;> simp [hn]

private theorem weighted_sum_Icc_eq_Ioc (m : ℕ) :
    (∑ n ∈ Finset.Icc 0 m, (n : ℝ) * primeIndicator n) =
      ∑ n ∈ Finset.Ioc 0 m, (n : ℝ) * primeIndicator n := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le m)]
  simp

private theorem psum_sub_eq_sum_Ioc {a b : ℝ} (hab : a ≤ b) :
    psum b - psum a =
      ∑ n ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), (n : ℝ) * primeIndicator n := by
  rw [psum_eq_sum_mul_indicator b, psum_eq_sum_mul_indicator a,
    weighted_sum_Icc_eq_Ioc, weighted_sum_Icc_eq_Ioc]
  have hsplit := Finset.sum_Ioc_consecutive
    (fun n : ℕ => (n : ℝ) * primeIndicator n)
    (Nat.zero_le (Nat.floor a)) (Nat.floor_le_floor hab)
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hsplit.symm)

/-- Abel summation for the actual `psum`, with two nonnegative real endpoints. -/
theorem psum_sub_eq_abel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    psum b - psum a =
      b * primeCount b - a * primeCount a - ∫ t in Set.Ioc a b, primeCount t := by
  have hf_int : IntegrableOn (deriv (fun t : ℝ => t)) (Set.Icc a b) := by
    simpa only [deriv_id''] using
      (integrableOn_const isCompact_Icc.measure_ne_top :
        IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b))
  have hAbel := sum_mul_eq_sub_sub_integral_mul primeIndicator
    (f := fun t : ℝ => t) ha hab
    (fun t _ => (hasDerivAt_id t).differentiableAt) hf_int
  calc
    psum b - psum a =
        ∑ n ∈ Finset.Ioc (Nat.floor a) (Nat.floor b),
          (n : ℝ) * primeIndicator n := psum_sub_eq_sum_Ioc hab
    _ = b * primeCount b - a * primeCount a -
        ∫ t in Set.Ioc a b, primeCount t := by
      simpa only [deriv_id'', one_mul, sum_primeIndicator] using hAbel

end ChenRay.Switched

/-- For `0 ≤ a ≤ b`, the difference of the actual ChenRay prime sums is the Abel expression
with the prime-counting step function and the Lebesgue integral on `(a, b]`. -/
theorem Conjectures.EmberEdisonNumberTheory.ChenrayPrimeSumAbel :
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
      let P : ℝ → ℝ := fun t =>
        (((Finset.range (Nat.floor t + 1)).filter Nat.Prime).card : ℝ)
      ChenRay.Switched.psum b - ChenRay.Switched.psum a =
        b * P b - a * P a - MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc a b)) P := by
  intro a b ha hab
  exact ChenRay.Switched.psum_sub_eq_abel ha hab
