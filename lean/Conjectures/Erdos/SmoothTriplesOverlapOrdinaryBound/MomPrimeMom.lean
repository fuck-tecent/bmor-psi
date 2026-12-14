import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomMomentDefs
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

namespace OrdinaryPairInput
open Finset Real MeasureTheory AnalyticNumberTheory.PrimeDistribution

theorem moment_est (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |moment k Y - (Real.log Y)^k / k| ≤ C * (1 + Real.log Y)^(k-1) := by
  obtain _ | n := k
  · omega
  let c (d : ℕ) := if d.Prime then log (d:ℝ) / d else 0
  let A (x : ℝ) := ∑ d ∈ Icc 0 ⌊x⌋₊, c d
  let f (x : ℝ) := (log x)^n
  let M := mertensOneBound
  have hM : 0 < M := mertensOneBound_pos
  have est (x : ℝ) (hx : 1 ≤ x) : |A x - log x| ≤ M := by
    unfold A c
    rw [← sum_filter, ← Nat.primesLE_eq_filter_Icc_zero]
    exact abs_mertens_one_sub_log_le hx
  refine ⟨2*M, by positivity, ?_⟩
  intro Y hy
  have pos (x : ℝ) (hx : x ∈ Set.Icc 1 Y) : 0 < x := lt_of_lt_of_le one_pos hx.1
  have fd (x : ℝ) (hx : x ∈ Set.Icc 1 Y) :=
    (Real.hasDerivAt_log (pos x hx).ne').pow n
  have de (x : ℝ) (hx : x ∈ Set.Icc 1 Y) :
      deriv f x = n * (log x)^(n-1) * x⁻¹ := (fd x hx).deriv
  have dl (x : ℝ) (hx : x ∈ Set.Icc 1 Y) : 0 ≤ deriv f x := by
    rw [de x hx]
    have := log_nonneg hx.1
    have := pos x hx
    positivity
  have cl : ContinuousOn log (Set.Icc 1 Y) :=
    fun x hx => (continuousAt_log (pos x hx).ne').continuousWithinAt
  have cd : ContinuousOn (deriv f) (Set.Icc 1 Y) :=
    ((continuousOn_const.mul (cl.pow (n-1))).mul
      (continuousOn_id.inv₀ (fun x hx => (pos x hx).ne'))).congr de
  have di : IntegrableOn (deriv f) (Set.Icc 1 Y) := cd.integrableOn_Icc
  have ft : (∫ x in Set.Ioc 1 Y, deriv f x) = f Y - f 1 := by
    rw [← intervalIntegral.integral_of_le hy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (cd.intervalIntegrable_of_Icc hy)
    rw [Set.uIcc_of_le hy]
    exact fun x hx => (fd x hx).differentiableAt.hasDerivAt
  have dt : IntegrableOn (fun x => deriv f x * log x) (Set.Icc 1 Y) := (cd.mul cl).integrableOn_Icc
  have main : (∫ x in Set.Ioc 1 Y, deriv f x * log x) =
      f Y * log Y - (log Y)^(n+1) / (↑(n+1:ℕ) : ℝ) := by
    let H (x : ℝ) := f x * log x - (log x)^(n+1) / (↑(n+1:ℕ) : ℝ)
    have h1 : H 1 = 0 := by simp [H]
    rw [← intervalIntegral.integral_of_le hy, show f Y * log Y - (log Y)^(n+1) /
      (↑(n+1:ℕ) : ℝ) = H Y - H 1 by rw [h1, sub_zero]]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ((cd.mul cl).intervalIntegrable_of_Icc hy)
    rw [Set.uIcc_of_le hy]
    intro x hx
    have hl := Real.hasDerivAt_log (pos x hx).ne'
    have hh : HasDerivAt f (deriv f x) x := (fd x hx).differentiableAt.hasDerivAt
    convert (hh.mul hl).sub ((hl.pow (n+1)).div_const (↑(n+1:ℕ) : ℝ)) using 1
    simp only [Nat.add_sub_cancel, f]
    field_simp
    ring
  have err : |(∫ x in Set.Ioc 1 Y, deriv f x * A x) -
      (∫ x in Set.Ioc 1 Y, deriv f x * log x)| ≤ f Y * M := by
    have ai : IntegrableOn (fun x => deriv f x * A x) (Set.Icc 1 Y) :=
      integrableOn_mul_sum_Icc c zero_le_one di
    rw [← integral_sub (ai.mono_set Set.Ioc_subset_Icc_self)
      (dt.mono_set Set.Ioc_subset_Icc_self), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((di.mono_set Set.Ioc_subset_Icc_self).mul_const M) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' := Set.Ioc_subset_Icc_self hx
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (dl x hx')]
      exact mul_le_mul_of_nonneg_left (est x hx'.1) (dl x hx')
    · rw [integral_mul_const, ft]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg (log_nonneg le_rfl) _)) hM.le
  have sums : moment (n+1) Y = f Y * A Y - ∫ x in Set.Ioc 1 Y, deriv f x * A x := by
    have ab := sum_mul_eq_sub_sub_integral_mul (f := f) c zero_le_one hy
      (fun x hx => (fd x hx).differentiableAt) di
    have hz : ∑ d ∈ Icc 0 ⌊(1:ℝ)⌋₊, c d = 0 := by
      unfold c
      rw [Nat.floor_one, ← sum_filter]
      have hem : (Icc 0 1).filter Nat.Prime = ∅ := by decide
      rw [hem, sum_empty]
    rw [hz, mul_zero, sub_zero] at ab
    refine Eq.trans ?_ ab
    have eq : primes Y = (Ioc ⌊(1:ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime := by
      ext i
      simp only [primes, mem_filter, mem_Icc, mem_Ioc, Nat.floor_one]
      exact and_congr_left' (by omega)
    rw [moment, eq, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    unfold c f
    split <;> ring
  have fy : 0 ≤ f Y := pow_nonneg (log_nonneg hy) _
  have bound : |f Y * (A Y - log Y)| ≤ f Y * M := by
    rw [abs_mul, abs_of_nonneg fy]
    exact mul_le_mul_of_nonneg_left (est Y hy) fy
  rw [sums, Nat.add_sub_cancel]
  rw [main] at err
  have big : f Y ≤ (1 + log Y)^n :=
    pow_le_pow_left₀ (log_nonneg hy) (by linarith) _
  rw [abs_le]
  constructor <;> linarith [abs_le.mp err, abs_le.mp bound, mul_le_mul_of_nonneg_left big hM.le]

end OrdinaryPairInput
