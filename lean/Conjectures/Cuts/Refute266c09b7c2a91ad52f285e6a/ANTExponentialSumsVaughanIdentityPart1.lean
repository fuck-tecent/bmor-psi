import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationDivisorSums
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationAbel
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionChebyshev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

noncomputable section

open Complex Finset
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.ExponentialSums

section VaughanAlgebraicIdentity

def moebiusTrunc (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

def moebiusTail (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then (μ n : ℝ) else 0, by simp⟩

def vonMangoldtTrunc (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then Λ n else 0, by simp⟩

def vonMangoldtTail (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then Λ n else 0, by simp⟩

@[simp]
theorem moebiusTrunc_apply (U n : ℕ) :
    moebiusTrunc U n = if n ≤ U then (μ n : ℝ) else 0 := rfl

@[simp]
theorem moebiusTail_apply (U n : ℕ) :
    moebiusTail U n = if U < n then (μ n : ℝ) else 0 := rfl

@[simp]
theorem vonMangoldtTrunc_apply (V n : ℕ) :
    vonMangoldtTrunc V n = if n ≤ V then Λ n else 0 := rfl

@[simp]
theorem vonMangoldtTail_apply (V n : ℕ) :
    vonMangoldtTail V n = if V < n then Λ n else 0 := rfl

theorem moebiusTrunc_add_tail (U : ℕ) :
    moebiusTrunc U + moebiusTail U = (μ : ArithmeticFunction ℝ) := by
  ext n
  simp only [add_apply, moebiusTrunc_apply, moebiusTail_apply,
    ArithmeticFunction.intCoe_apply]
  by_cases hn : n ≤ U
  · have hn' : ¬ U < n := by omega
    simp [hn, hn']
  · have hn' : U < n := by omega
    simp [hn, hn']

theorem vonMangoldtTrunc_add_tail (V : ℕ) :
    vonMangoldtTrunc V + vonMangoldtTail V = Λ := by
  ext n
  simp only [add_apply, vonMangoldtTrunc_apply, vonMangoldtTail_apply]
  by_cases hn : n ≤ V
  · have hn' : ¬ V < n := by omega
    simp [hn, hn']
  · have hn' : V < n := by omega
    simp [hn, hn']

def vaughanTypeICoeff (U V : ℕ) : ArithmeticFunction ℝ :=
  moebiusTrunc U * vonMangoldtTrunc V

def vaughanTypeIICoeff (U : ℕ) : ArithmeticFunction ℝ :=
  moebiusTail U * ζ

theorem vaughan_arithmetic_identity (U V : ℕ) :
    Λ = vonMangoldtTrunc V + moebiusTrunc U * ArithmeticFunction.log -
      vaughanTypeICoeff U V * (ζ : ArithmeticFunction ℝ) +
      vaughanTypeIICoeff U * vonMangoldtTail V := by
  have hL : vonMangoldtTrunc V + vonMangoldtTail V = Λ := vonMangoldtTrunc_add_tail V
  have hM : moebiusTrunc U + moebiusTail U = (μ : ArithmeticFunction ℝ) :=
    moebiusTrunc_add_tail U
  have hzeta_lam : (ζ : ArithmeticFunction ℝ) * Λ = ArithmeticFunction.log :=
    ArithmeticFunction.zeta_mul_vonMangoldt
  have hmu_zeta : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc Λ
      = vonMangoldtTrunc V + 1 * vonMangoldtTail V := by rw [one_mul, hL]
    _ = vonMangoldtTrunc V + ((moebiusTrunc U + moebiusTail U) * (ζ : ArithmeticFunction ℝ)) *
          vonMangoldtTail V := by rw [hM, hmu_zeta]
    _ = vonMangoldtTrunc V + moebiusTrunc U * ((ζ : ArithmeticFunction ℝ) * (Λ - vonMangoldtTrunc V)) +
          (moebiusTail U * (ζ : ArithmeticFunction ℝ)) * vonMangoldtTail V := by
        have htail : vonMangoldtTail V = Λ - vonMangoldtTrunc V := by
          rw [← hL]; ring
        rw [htail]; ring
    _ = vonMangoldtTrunc V + moebiusTrunc U * ArithmeticFunction.log -
          (moebiusTrunc U * vonMangoldtTrunc V) * (ζ : ArithmeticFunction ℝ) +
          (moebiusTail U * (ζ : ArithmeticFunction ℝ)) * vonMangoldtTail V := by
        rw [mul_sub, mul_sub, hzeta_lam]; ring

theorem vaughanTypeICoeff_eq_zero_of_gt {U V d : ℕ} (hd : U * V < d) :
    vaughanTypeICoeff U V d = 0 := by
  simp only [vaughanTypeICoeff, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  simp only [moebiusTrunc_apply, vonMangoldtTrunc_apply]
  split_ifs with h1 h2
  · have hmul : p.1 * p.2 ≤ U * V := Nat.mul_le_mul h1 h2
    omega
  · ring
  · ring
  · ring

theorem abs_vaughanTypeICoeff_le_log (U V d : ℕ) :
    |vaughanTypeICoeff U V d| ≤ Real.log d := by
  simp only [vaughanTypeICoeff, ArithmeticFunction.mul_apply]
  calc |∑ p ∈ Nat.divisorsAntidiagonal d, moebiusTrunc U p.1 * vonMangoldtTrunc V p.2|
      ≤ ∑ p ∈ Nat.divisorsAntidiagonal d, |moebiusTrunc U p.1 * vonMangoldtTrunc V p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Nat.divisorsAntidiagonal d, Λ p.2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul, moebiusTrunc_apply, vonMangoldtTrunc_apply]
        have hmu : |if p.1 ≤ U then (μ p.1 : ℝ) else 0| ≤ 1 := by
          split_ifs
          · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := p.1))
          · norm_num
        have hlam : |if p.2 ≤ V then Λ p.2 else 0| ≤ Λ p.2 := by
          split_ifs
          · exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
        calc |if p.1 ≤ U then (μ p.1 : ℝ) else 0| * |if p.2 ≤ V then Λ p.2 else 0|
            ≤ 1 * Λ p.2 := mul_le_mul hmu hlam (abs_nonneg _) zero_le_one
          _ = Λ p.2 := one_mul _
    _ = ∑ i ∈ d.divisors, Λ i := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun _ i => Λ i)]
    _ = Real.log d := ArithmeticFunction.vonMangoldt_sum

theorem vaughanTypeIICoeff_eq_zero_of_le {U m : ℕ} (hm : m ≤ U) :
    vaughanTypeIICoeff U m = 0 := by
  simp only [vaughanTypeIICoeff, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd rfl hp.2
  · have hp1 : p.1 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) ⟨p.2, hp.1.symm⟩
    have hnot : ¬ U < p.1 := by omega
    simp [hnot]

theorem abs_vaughanTypeIICoeff_le_divisors (U m : ℕ) :
    |vaughanTypeIICoeff U m| ≤ ((Nat.divisors m).card : ℝ) := by
  simp only [vaughanTypeIICoeff, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y => moebiusTail U x * (ζ : ArithmeticFunction ℝ) y)]
  calc |∑ d ∈ m.divisors, moebiusTail U d * (ζ : ArithmeticFunction ℝ) (m / d)|
      ≤ ∑ d ∈ m.divisors, |moebiusTail U d * (ζ : ArithmeticFunction ℝ) (m / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rcases Nat.mem_divisors.mp hd with ⟨hd_dvd, hm0⟩
        have hd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd)
          (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm0))
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd_pos.ne',
          Nat.cast_one, mul_one, moebiusTail_apply]
        split_ifs
        · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        · norm_num
    _ = ((Nat.divisors m).card : ℝ) := by simp

theorem vaughan_identity_pointwise (U V n : ℕ) :
    Λ n =
      (if n ≤ V then Λ n else 0) +
      (∑ d ∈ n.divisors with d ≤ U, (μ d : ℝ) * Real.log (n / d : ℕ)) -
      (∑ d ∈ n.divisors with d ≤ U * V, vaughanTypeICoeff U V d) +
      ∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
        vaughanTypeIICoeff U p.1 * Λ p.2 := by
  have hid := congrFun (congrArg DFunLike.coe (vaughan_arithmetic_identity U V)) n
  simp only [sub_apply, add_apply] at hid
  have hlog : (moebiusTrunc U * ArithmeticFunction.log) n =
      ∑ d ∈ n.divisors with d ≤ U, (μ d : ℝ) * Real.log (n / d : ℕ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun d q => moebiusTrunc U d * ArithmeticFunction.log q),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [moebiusTrunc_apply, ArithmeticFunction.log_apply]
  have hzeta : (vaughanTypeICoeff U V * (ζ : ArithmeticFunction ℝ)) n =
      ∑ d ∈ n.divisors with d ≤ U * V, vaughanTypeICoeff U V d := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun d q => vaughanTypeICoeff U V d * (ζ : ArithmeticFunction ℝ) q),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hd
    · have hnd_pos : 0 < n / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hnd_pos.ne',
        Nat.cast_one, mul_one]
      split_ifs with hle
      · rfl
      · exact vaughanTypeICoeff_eq_zero_of_gt (not_le.mp hle)
  have hII : (vaughanTypeIICoeff U * vonMangoldtTail V) n =
      ∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
        vaughanTypeIICoeff U p.1 * Λ p.2 := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [vonMangoldtTail_apply]
    by_cases h1 : U < p.1
    · by_cases h2 : V < p.2
      · simp [h1, h2]
      · simp [h1, h2]
    · have hp1 : vaughanTypeIICoeff U p.1 = 0 := vaughanTypeIICoeff_eq_zero_of_le (not_lt.mp h1)
      simp [h1, hp1]
  calc Λ n
      = (vonMangoldtTrunc V) n + (moebiusTrunc U * ArithmeticFunction.log) n -
          (vaughanTypeICoeff U V * (ζ : ArithmeticFunction ℝ)) n +
          (vaughanTypeIICoeff U * vonMangoldtTail V) n := hid
    _ = (if n ≤ V then Λ n else 0) +
          (∑ d ∈ n.divisors with d ≤ U, (μ d : ℝ) * Real.log (n / d : ℕ)) -
          (∑ d ∈ n.divisors with d ≤ U * V, vaughanTypeICoeff U V d) +
          ∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
            vaughanTypeIICoeff U p.1 * Λ p.2 := by rw [vonMangoldtTrunc_apply, hlog, hzeta, hII]

theorem vaughan_identity_pointwise_of_gt {U V n : ℕ} (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors with d ≤ U, (μ d : ℝ) * Real.log (n / d : ℕ)) -
      (∑ d ∈ n.divisors with d ≤ U * V, vaughanTypeICoeff U V d) +
      ∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
        vaughanTypeIICoeff U p.1 * Λ p.2 := by
  have h := vaughan_identity_pointwise U V n
  simp only [not_le.mpr hn, ↓reduceIte, zero_add] at h
  exact h

theorem vaughan_identity_sum (x : ℝ) {U V : ℕ} (hV : 1 ≤ V) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * f n =
      (∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ V), (Λ n : ℂ) * f n) +
      (∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), (Real.log m : ℂ) * f (d * m)) -
      (∑ d ∈ Finset.Icc 1 (U * V), (vaughanTypeICoeff U V d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), f (d * m)) +
      (∑ m ∈ Finset.Ioc U (⌊x⌋₊ / V), (vaughanTypeIICoeff U m : ℂ) *
        ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) * f (m * k)) := by
  let N := ⌊x⌋₊
  have hpt : ∀ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * f n =
      ((if n ≤ V then (Λ n : ℂ) else 0) * f n) +
      ((∑ d ∈ n.divisors with d ≤ U, (μ d : ℂ) * (Real.log (n / d : ℕ) : ℂ)) * f n) -
      ((∑ d ∈ n.divisors with d ≤ U * V, (vaughanTypeICoeff U V d : ℂ)) * f n) +
      ((∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
        (vaughanTypeIICoeff U p.1 : ℂ) * (Λ p.2 : ℂ)) * f n) := by
    intro n _
    have hp : (Λ n : ℂ) =
        ((if n ≤ V then (Λ n : ℂ) else 0) +
          (∑ d ∈ n.divisors with d ≤ U, (μ d : ℂ) * (Real.log (n / d : ℕ) : ℂ)) -
          (∑ d ∈ n.divisors with d ≤ U * V, (vaughanTypeICoeff U V d : ℂ)) +
          (∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
            (vaughanTypeIICoeff U p.1 : ℂ) * (Λ p.2 : ℂ))) := by
      have hpR := congrArg Complex.ofReal (vaughan_identity_pointwise U V n)
      push_cast at hpR
      convert hpR using 2
      split_ifs <;> simp
    conv_lhs => rw [hp]
    ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm0 : ∑ n ∈ Finset.Icc 1 N, (if n ≤ V then (Λ n : ℂ) else 0) * f n =
      ∑ n ∈ Finset.Icc 1 (min N V), (Λ n : ℂ) * f n := by
    have hfilter : Finset.Icc 1 (min N V) = (Finset.Icc 1 N).filter (fun n => n ≤ V) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  have hterm1 : ∑ n ∈ Finset.Icc 1 N,
        (∑ d ∈ n.divisors with d ≤ U, (μ d : ℂ) * (Real.log (n / d : ℕ) : ℂ)) * f n =
      ∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * f (d * m) := by
    have hmul : ∑ n ∈ Finset.Icc 1 N,
          (∑ d ∈ n.divisors with d ≤ U, (μ d : ℂ) * (Real.log (n / d : ℕ) : ℂ)) * f n =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ d ∈ n.divisors with d ≤ U, (μ d : ℂ) * ((Real.log (n / d : ℕ) : ℂ) * f (d * (n / d))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mul_div_cancel' hd.1.1]
      ring
    rw [hmul, sum_Icc_divisors_mul N U (fun d m => (μ d : ℂ) * ((Real.log m : ℂ) * f (d * m)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  have hterm2 : ∑ n ∈ Finset.Icc 1 N,
        (∑ d ∈ n.divisors with d ≤ U * V, (vaughanTypeICoeff U V d : ℂ)) * f n =
      ∑ d ∈ Finset.Icc 1 (U * V), (vaughanTypeICoeff U V d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) := by
    have hmul : ∑ n ∈ Finset.Icc 1 N,
          (∑ d ∈ n.divisors with d ≤ U * V, (vaughanTypeICoeff U V d : ℂ)) * f n =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ d ∈ n.divisors with d ≤ U * V, (vaughanTypeICoeff U V d : ℂ) * f (d * (n / d)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mul_div_cancel' hd.1.1]
    rw [hmul, sum_Icc_divisors_mul N (U * V) (fun d m => (vaughanTypeICoeff U V d : ℂ) * f (d * m))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  have hterm3 : ∑ n ∈ Finset.Icc 1 N,
        (∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
          (vaughanTypeIICoeff U p.1 : ℂ) * (Λ p.2 : ℂ)) * f n =
      ∑ m ∈ Finset.Ioc U (N / V), (vaughanTypeIICoeff U m : ℂ) *
        ∑ k ∈ Finset.Ioc V (N / m), (Λ k : ℂ) * f (m * k) := by
    let gII : ℕ → ℕ → ℂ := fun m k =>
      if U < m ∧ V < k then (vaughanTypeIICoeff U m : ℂ) * (Λ k : ℂ) * f (m * k) else 0
    have hmul : ∑ n ∈ Finset.Icc 1 N,
          (∑ p ∈ Nat.divisorsAntidiagonal n with U < p.1 ∧ V < p.2,
            (vaughanTypeIICoeff U p.1 : ℂ) * (Λ p.2 : ℂ)) * f n =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ n.divisors with m ≤ N / V, gII m (n / m) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      rw [Finset.sum_mul, Finset.sum_filter,
        Nat.sum_divisorsAntidiagonal (f := fun m k =>
          if U < m ∧ V < k then (vaughanTypeIICoeff U m : ℂ) * (Λ k : ℂ) * f n else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
      have hmn : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
      by_cases hcond : U < m ∧ V < n / m
      · have hm_le : m ≤ N / V := by
          refine (Nat.le_div_iff_mul_le hV).mpr ?_
          have h1 : m * V ≤ m * (n / m) := Nat.mul_le_mul_left m hcond.2.le
          rw [hmn] at h1
          exact h1.trans hn.2
        simp [gII, hm_le, hcond, hmn]
      · simp [gII, hcond]
    rw [hmul, sum_Icc_divisors_mul N (N / V) gII]
    have hfilter_m : Finset.Ioc U (N / V) = (Finset.Icc 1 (N / V)).filter (fun m => U < m) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilter_m, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmU : U < m
    · simp only [hmU, ↓reduceIte]
      have hfilter_k : Finset.Ioc V (N / m) = (Finset.Icc 1 (N / m)).filter (fun k => V < k) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilter_k, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkV : V < k
      · simp only [gII, hmU, hkV, and_self, ↓reduceIte, mul_assoc]
      · simp [gII, hkV]
    · simp [gII, hmU]
  rw [hterm0, hterm1, hterm2, hterm3]

end VaughanAlgebraicIdentity

section DivisorSecondMomentAndLinearBounds

def replayedVaughanIdentityVaughanE (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (α : ℂ) * Complex.I)

lemma replayedVaughanIdentityVaughanE_add (α β : ℝ) :
    replayedVaughanIdentityVaughanE (α + β) = replayedVaughanIdentityVaughanE α * replayedVaughanIdentityVaughanE β := by
  simp only [replayedVaughanIdentityVaughanE, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private lemma vaughanE_intCast (n : ℤ) : replayedVaughanIdentityVaughanE (n : ℝ) = 1 := by
  simp only [replayedVaughanIdentityVaughanE]
  have h : 2 * (Real.pi : ℂ) * (((n : ℤ) : ℝ) : ℂ) * Complex.I = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma vaughanE_add_int (α : ℝ) (n : ℤ) : replayedVaughanIdentityVaughanE (α + n) = replayedVaughanIdentityVaughanE α := by
  rw [replayedVaughanIdentityVaughanE_add, vaughanE_intCast, mul_one]

lemma replayedVaughanIdentityNorm_vaughanE (α : ℝ) : ‖replayedVaughanIdentityVaughanE α‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [replayedVaughanIdentityVaughanE, h, Complex.norm_exp_ofReal_mul_I]

private lemma vaughanE_nsmul (n : ℕ) (α : ℝ) : replayedVaughanIdentityVaughanE ((n : ℝ) * α) = replayedVaughanIdentityVaughanE α ^ n := by
  simp only [replayedVaughanIdentityVaughanE, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1; ring

lemma replayedVaughanIdentityStar_vaughanE (α : ℝ) : star (replayedVaughanIdentityVaughanE α) = replayedVaughanIdentityVaughanE (-α) := by
  have h1 : 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * ((-α : ℝ) : ℂ) * Complex.I =
      ((-2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [replayedVaughanIdentityVaughanE, replayedVaughanIdentityVaughanE, h1, h2, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

private def vDist (α : ℝ) : ℝ := |α - round α|

private lemma vDist_nonneg (α : ℝ) : 0 ≤ vDist α := abs_nonneg _

private lemma vDist_le_half (α : ℝ) : vDist α ≤ 1 / 2 := abs_sub_round α

private lemma vDist_le_abs_sub_int (α : ℝ) (n : ℤ) : vDist α ≤ |α - n| := round_le α n

private lemma vDist_add_int (α : ℝ) (n : ℤ) : vDist (α + n) = vDist α := by
  simp only [vDist, round_add_intCast, Int.cast_add]; ring_nf

private lemma vDist_neg (α : ℝ) : vDist (-α) = vDist α := by
  apply le_antisymm
  · calc vDist (-α) ≤ |-α - (-round α : ℤ)| := vDist_le_abs_sub_int (-α) (-round α)
      _ = |-(α - round α)| := by push_cast; ring_nf
      _ = vDist α := abs_neg _
  · calc vDist α ≤ |α - (-round (-α) : ℤ)| := vDist_le_abs_sub_int α (-round (-α))
      _ = |-(-α - round (-α))| := by push_cast; ring_nf
      _ = vDist (-α) := abs_neg _

private lemma vDist_add_le (α β : ℝ) : vDist (α + β) ≤ vDist α + vDist β := by
  calc vDist (α + β) ≤ |(α + β) - ((round α + round β : ℤ) : ℝ)| :=
        vDist_le_abs_sub_int (α + β) (round α + round β)
    _ = |(α - round α) + (β - round β)| := by push_cast; ring_nf
    _ ≤ |α - round α| + |β - round β| := abs_add_le _ _

private lemma vDist_sub_abs_le_add (α β : ℝ) : vDist α - |β| ≤ vDist (α + β) := by
  have h1 := vDist_add_le (α + β) (-β)
  rw [show α + β + -β = α by ring] at h1
  have h2 : vDist (-β) ≤ |β| := by
    rw [vDist_neg]
    exact (vDist_le_abs_sub_int β 0).trans_eq (by simp)
  linarith

private lemma vDist_eq_zero_iff (α : ℝ) : vDist α = 0 ↔ ∃ n : ℤ, α = n := by
  constructor
  · intro h; exact ⟨round α, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨n, rfl⟩; simp [vDist]

private lemma vDist_pos_iff (α : ℝ) : 0 < vDist α ↔ ∀ n : ℤ, α ≠ n := by
  rw [lt_iff_le_and_ne, and_iff_right (vDist_nonneg α), ne_comm, ne_eq, vDist_eq_zero_iff]
  push Not; rfl

private lemma vDist_intCast_div_natCast {z : ℤ} {q : ℕ} (hq : 0 < q) :
    vDist ((z : ℝ) / (q : ℝ)) =
      ((min (Int.natMod z q) (q - Int.natMod z q) : ℕ) : ℝ) / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmod : z = (z / (q : ℤ)) * (q : ℤ) + ((Int.natMod z q : ℕ) : ℤ) := by
    have hz : (Int.natMod z q : ℤ) = z % (q : ℤ) := by
      have h0 : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z (by exact_mod_cast hq.ne')
      rw [Int.natMod, Int.toNat_of_nonneg h0]
    rw [hz, Int.emod_def]; ring
  have hsplit : (z : ℝ) / (q : ℝ) = ((Int.natMod z q : ℕ) : ℝ) / (q : ℝ) + ((z / (q : ℤ)) : ℤ) := by
    have hz : (z : ℝ) = ((z / (q : ℤ)) : ℤ) * (q : ℝ) + ((Int.natMod z q : ℕ) : ℝ) := by
      exact_mod_cast hmod
    rw [hz]; field_simp [hq0]; ring
  rw [hsplit, vDist_add_int, vDist, abs_sub_round_div_natCast_eq (α := ℝ)]
  have hlt : Int.natMod z q < q := by
    dsimp only [Int.natMod]
    have h0 : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z (by exact_mod_cast hq.ne')
    have hq_lt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z (by exact_mod_cast hq)
    omega
  rw [Nat.mod_eq_of_lt hlt]

private lemma norm_one_sub_vaughanE (α : ℝ) :
    ‖1 - replayedVaughanIdentityVaughanE α‖ = 2 * Real.sin (Real.pi * vDist α) := by
  have habs_sin : |Real.sin (Real.pi * α)| = Real.sin (Real.pi * vDist α) := by
    have hsplit : Real.pi * α = Real.pi * (α - round α) + (round α : ℤ) * Real.pi := by ring
    rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hbd : |Real.pi * (α - round α)| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      calc Real.pi * |α - round α| ≤ Real.pi * (1 / 2) :=
            mul_le_mul_of_nonneg_left (vDist_le_half α) Real.pi_pos.le
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hbd, abs_mul, abs_of_pos Real.pi_pos]
    rfl
  have hsq : ‖1 - replayedVaughanIdentityVaughanE α‖ ^ 2 = (2 * |Real.sin (Real.pi * α)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : replayedVaughanIdentityVaughanE α = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      simp only [replayedVaughanIdentityVaughanE]; congr 1; push_cast; ring
    rw [hexp]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos (2 * Real.pi * α) = 1 - 2 * Real.sin (Real.pi * α) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * α)
      rw [show 2 * (Real.pi * α) = 2 * Real.pi * α by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * α)
      linarith
    have hsc0 := Real.sin_sq_add_cos_sq (2 * Real.pi * α)
    calc (1 - Real.cos (2 * Real.pi * α)) * (1 - Real.cos (2 * Real.pi * α)) +
          -Real.sin (2 * Real.pi * α) * -Real.sin (2 * Real.pi * α)
        = 2 - 2 * Real.cos (2 * Real.pi * α) := by linarith [hsc0]
      _ = 4 * Real.sin (Real.pi * α) ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (Real.pi * α)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have h1 : 0 ≤ ‖1 - replayedVaughanIdentityVaughanE α‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * α)| := by positivity
  have hnorm : ‖1 - replayedVaughanIdentityVaughanE α‖ = 2 * |Real.sin (Real.pi * α)| := by nlinarith
  rw [hnorm, habs_sin]

private lemma four_mul_vDist_le_norm_one_sub_vaughanE (α : ℝ) :
    4 * vDist α ≤ ‖1 - replayedVaughanIdentityVaughanE α‖ := by
  rw [norm_one_sub_vaughanE]
  have h0 : 0 ≤ Real.pi * vDist α := mul_nonneg Real.pi_pos.le (vDist_nonneg α)
  have h1 : Real.pi * vDist α ≤ Real.pi / 2 := by
    calc Real.pi * vDist α ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left (vDist_le_half α) Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin := Real.mul_le_sin h0 h1
  have h2 : 2 / Real.pi * (Real.pi * vDist α) = 2 * vDist α := by
    field_simp [Real.pi_ne_zero]
  rw [h2] at hsin
  linarith

private lemma vaughanE_ne_one_iff (α : ℝ) : replayedVaughanIdentityVaughanE α ≠ 1 ↔ ∀ n : ℤ, α ≠ n := by
  rw [← vDist_pos_iff]
  constructor
  · intro hne
    by_contra hle
    have h0 : vDist α = 0 := le_antisymm (not_lt.mp hle) (vDist_nonneg α)
    have hnorm : ‖1 - replayedVaughanIdentityVaughanE α‖ = 0 := by rw [norm_one_sub_vaughanE, h0]; simp
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
  · intro hpos heq
    have hnorm : ‖1 - replayedVaughanIdentityVaughanE α‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith [four_mul_vDist_le_norm_one_sub_vaughanE α]

def replayedVaughanIdentityVLinBound (Y θ : ℝ) : ℝ :=
  if vDist θ = 0 then Y else min Y (1 / (2 * vDist θ))

lemma replayedVaughanIdentityVLinBound_nonneg {Y : ℝ} (hY : 0 ≤ Y) (θ : ℝ) : 0 ≤ replayedVaughanIdentityVLinBound Y θ := by
  unfold replayedVaughanIdentityVLinBound
  split_ifs
  · exact hY
  · exact le_min hY (by positivity [vDist_nonneg θ])

lemma replayedVaughanIdentityVLinBound_le_left (Y θ : ℝ) : replayedVaughanIdentityVLinBound Y θ ≤ Y := by
  unfold replayedVaughanIdentityVLinBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma replayedVaughanIdentityVLinBound_mono_left {Y₁ Y₂ : ℝ} (hY : Y₁ ≤ Y₂) (θ : ℝ) :
    replayedVaughanIdentityVLinBound Y₁ θ ≤ replayedVaughanIdentityVLinBound Y₂ θ := by
  unfold replayedVaughanIdentityVLinBound
  split_ifs
  · exact hY
  · exact min_le_min hY le_rfl

lemma replayedVaughanIdentityVLinBound_neg (Y θ : ℝ) : replayedVaughanIdentityVLinBound Y (-θ) = replayedVaughanIdentityVLinBound Y θ := by
  simp [replayedVaughanIdentityVLinBound, vDist_neg]

lemma replayedVaughanIdentityNorm_sum_Ioc_vaughanE_le_vLinBound (α : ℝ) {A B : ℕ} {Y : ℝ}
    (hY : ((B - A : ℕ) : ℝ) ≤ Y) :
    ‖∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n)‖ ≤ replayedVaughanIdentityVLinBound Y α := by
  rcases le_or_gt B A with hBA | hAB
  · have hmt : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hBA)
    rw [hmt, Finset.sum_empty, norm_zero]
    have hY0 : 0 ≤ Y := (Nat.cast_nonneg (B - A)).trans hY
    exact replayedVaughanIdentityVLinBound_nonneg hY0 α
  · have htriv : ‖∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n)‖ ≤ Y := by
      calc ‖∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n)‖
          ≤ ∑ n ∈ Finset.Ioc A B, ‖replayedVaughanIdentityVaughanE (α * n)‖ := norm_sum_le _ _
        _ = ((Finset.Ioc A B).card : ℝ) := by simp [replayedVaughanIdentityNorm_vaughanE]
        _ = ((B - A : ℕ) : ℝ) := by rw [Nat.card_Ioc]
        _ ≤ Y := hY
    by_cases h0 : vDist α = 0
    · simpa [replayedVaughanIdentityVLinBound, h0] using htriv
    · have hα : ∀ n : ℤ, α ≠ n := (vDist_pos_iff α).mp
        (lt_of_le_of_ne (vDist_nonneg α) (Ne.symm h0))
      have he_ne : replayedVaughanIdentityVaughanE α ≠ 1 := (vaughanE_ne_one_iff α).mpr hα
      let N := B - A
      have hB_eq : B = A + N := by omega
      have hbij : ∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n) =
          replayedVaughanIdentityVaughanE (α * ((A + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range N, replayedVaughanIdentityVaughanE α ^ k := by
        calc ∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n)
            = ∑ k ∈ Finset.range N, replayedVaughanIdentityVaughanE (α * ((A + 1 + k : ℕ) : ℝ)) := by
              refine Finset.sum_bij (fun n _ => n - (A + 1)) ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
              · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
              · intro k hk
                simp only [Finset.mem_range] at hk
                refine ⟨A + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                simp only [Finset.mem_Ioc] at hn
                congr 2; exact_mod_cast (by omega : A + 1 + (n - (A + 1)) = n).symm
          _ = replayedVaughanIdentityVaughanE (α * ((A + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range N, replayedVaughanIdentityVaughanE α ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Nat.cast_add, mul_add, replayedVaughanIdentityVaughanE_add, mul_comm α (k : ℝ), vaughanE_nsmul]
      have hsum_eq : ∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n) =
          replayedVaughanIdentityVaughanE (α * ((A + 1 : ℕ) : ℝ)) * (replayedVaughanIdentityVaughanE α ^ N - 1) / (replayedVaughanIdentityVaughanE α - 1) := by
        rw [hbij, geom_sum_eq he_ne, mul_div_assoc]
      have hdist_pos : 0 < vDist α := lt_of_le_of_ne (vDist_nonneg α) (Ne.symm h0)
      have hden : 4 * vDist α ≤ ‖1 - replayedVaughanIdentityVaughanE α‖ := four_mul_vDist_le_norm_one_sub_vaughanE α
      have hinv_bd : ‖∑ n ∈ Finset.Ioc A B, replayedVaughanIdentityVaughanE (α * n)‖ ≤ 1 / (2 * vDist α) := by
        rw [hsum_eq, norm_div, norm_mul, replayedVaughanIdentityNorm_vaughanE, one_mul, norm_sub_rev (replayedVaughanIdentityVaughanE α) 1]
        have hnum : ‖replayedVaughanIdentityVaughanE α ^ N - 1‖ ≤ 2 := by
          calc ‖replayedVaughanIdentityVaughanE α ^ N - 1‖ ≤ ‖replayedVaughanIdentityVaughanE α ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, replayedVaughanIdentityNorm_vaughanE, one_pow, norm_one]; norm_num
        calc ‖replayedVaughanIdentityVaughanE α ^ N - 1‖ / ‖1 - replayedVaughanIdentityVaughanE α‖
            ≤ 2 / (4 * vDist α) := div_le_div₀ zero_le_two hnum (by positivity) hden
          _ = 1 / (2 * vDist α) := by ring
      simp only [replayedVaughanIdentityVLinBound, h0, ↓reduceIte]
      exact le_min htriv hinv_bd

lemma replayedVaughanIdentityNorm_sum_Icc_one_vaughanE_le_vLinBound (α : ℝ) (N : ℕ) {Y : ℝ}
    (hY : (N : ℝ) ≤ Y) :
    ‖∑ n ∈ Finset.Icc 1 N, replayedVaughanIdentityVaughanE (α * n)‖ ≤ replayedVaughanIdentityVLinBound Y α := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [← hIoc]
  exact replayedVaughanIdentityNorm_sum_Ioc_vaughanE_le_vLinBound α (by simpa using hY)

private lemma natMod_linear_bij {q : ℕ} (hq : 0 < q) {a u : ℤ}
    (hcop : Nat.Coprime a.natAbs q) :
    Function.Bijective (fun r : Fin q =>
      (⟨Int.natMod (a * (r : ℤ) + u) q, by
        dsimp only [Int.natMod]
        have h0 : 0 ≤ (a * (r : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
        have hlt : (a * (r : ℤ) + u) % (q : ℤ) < (q : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast hq)
        omega⟩ : Fin q)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => ?_, rfl⟩
  have heq : Int.natMod (a * (r₁ : ℤ) + u) q = Int.natMod (a * (r₂ : ℤ) + u) q :=
    congrArg Fin.val h
  have hmod : (a * (r₁ : ℤ) + u) % (q : ℤ) = (a * (r₂ : ℤ) + u) % (q : ℤ) := by
    dsimp only [Int.natMod] at heq
    have h1 : 0 ≤ (a * (r₁ : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have h2 : 0 ≤ (a * (r₂ : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    omega
  have hdvd : (q : ℤ) ∣ a * ((r₁ : ℤ) - (r₂ : ℤ)) := by
    have hd1 : (q : ℤ) ∣ (a * (r₁ : ℤ) + u) - (a * (r₂ : ℤ) + u) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    simpa [mul_sub, sub_add_sub_cancel] using hd1
  have hdvdN : q ∣ a.natAbs * ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := by
    have := Int.natCast_dvd.mp hdvd
    simpa [Int.natAbs_mul] using this
  have hdvd_diff : q ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvdN
  have hdiff_lt : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs < q := by
    have hr1 : (r₁ : ℕ) < q := r₁.2
    have hr2 : (r₂ : ℕ) < q := r₂.2
    omega
  have hz0 : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs = 0 := by
    by_contra hne
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff) (not_le.mpr hdiff_lt)
  exact Fin.ext (by omega)

private lemma one_add_log_half_le_log_two_mul {q : ℕ} (hq : 2 ≤ q) :
    1 + Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (2 * (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hm_pos : 1 ≤ q / 2 := by omega
  have hm_posR : (0 : ℝ) < ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hm_pos
  have hm_le : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
    have : 2 * (q / 2) ≤ q := by omega
    have : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hlog_le : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (q : ℝ) - Real.log 2 := by
    calc Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log ((q : ℝ) / 2) := Real.log_le_log hm_posR hm_le
      _ = Real.log (q : ℝ) - Real.log 2 := Real.log_div hq0.ne' two_ne_zero
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hexp : Real.exp 1 < 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog2q : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
    Real.log_mul two_ne_zero hq0.ne'
  linarith

private lemma sum_Ico_inv_min_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤
      2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  let m := q / 2
  have hm_pos : 1 ≤ m := by omega
  have hsplit : Finset.Ico 1 q = Finset.Icc 1 m ∪ Finset.Ioc m (q - 1) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m (q - 1)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hs1 hs2; omega
  have h1 : ∑ s ∈ Finset.Icc 1 m, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
      (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_Icc] at hs
    rw [min_eq_left (by omega), div_eq_mul_inv]
  have h2 : ∑ s ∈ Finset.Ioc m (q - 1), (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤
      (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ := by
    have hbij : ∑ s ∈ Finset.Ioc m (q - 1), (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
        ∑ b ∈ Finset.Ico 1 (q - m), (q : ℝ) / (b : ℝ) := by
      refine Finset.sum_bij (fun s _ => q - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ioc] at hs; simp only [Finset.mem_Ico]; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Ioc] at hs₁ hs₂; omega
      · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨q - b, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; simp only [Finset.mem_Ioc] at hs; rw [min_eq_right (by omega)]
    have hsub : Finset.Ico 1 (q - m) ⊆ Finset.Icc 1 m := by
      intro b hb; simp only [Finset.mem_Ico] at hb; simp only [Finset.mem_Icc]; omega
    rw [hbij]
    calc ∑ b ∈ Finset.Ico 1 (q - m), (q : ℝ) / (b : ℝ)
        ≤ ∑ b ∈ Finset.Icc 1 m, (q : ℝ) / (b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (q : ℝ) * ∑ b ∈ Finset.Icc 1 m, (b : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _
  have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hharm0 := sum_inv_le_one_add_log hm_R
  rw [Nat.floor_natCast] at hharm0
  have hharm := hharm0.trans (one_add_log_half_le_log_two_mul hq)
  rw [hsplit, Finset.sum_union hdisj]
  calc ∑ s ∈ Finset.Icc 1 m, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) +
        ∑ s ∈ Finset.Ioc m (q - 1), (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)
      ≤ (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ +
          (q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹ := add_le_add h1.le h2
    _ = 2 * ((q : ℝ) * ∑ s ∈ Finset.Icc 1 m, (s : ℝ)⁻¹) := by ring
    _ ≤ 2 * ((q : ℝ) * Real.log (2 * (q : ℝ))) := by gcongr
    _ = 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by ring

lemma replayedVaughanIdentitySum_Icc_vLinBound_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n) ≤
      9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hlog_pos : 0 < Real.log (2 * (q : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp; positivity
  rcases eq_or_lt_of_le hq with rfl | hq2
  · calc ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n)
        ≤ ∑ _n ∈ Finset.Icc 1 X, Y :=
          Finset.sum_le_sum fun n _ => replayedVaughanIdentityVLinBound_le_left Y (α * n)
      _ = (X : ℝ) * Y := by simp
      _ ≤ 9 * (((X : ℝ) + (1 : ℕ)) * Real.log (2 * ((1 : ℕ) : ℝ)) + (X : ℝ) * Y / (1 : ℕ)) := by
          have h1 : (0 : ℝ) ≤ ((X : ℝ) + 1) * Real.log 2 := by positivity
          have h2 : (0 : ℝ) ≤ (X : ℝ) * Y := mul_nonneg (Nat.cast_nonneg X) hY
          simp only [Nat.cast_one, mul_one, div_one]
          linarith
  have hq2' : 2 ≤ q := hq2
  let θ : ℝ := α - (a : ℝ) / q
  have hθ : |θ| ≤ 1 / (q : ℝ) ^ 2 := hα
  by_cases hsmall : 2 * X < q
  · have hbound_term : ∀ n ∈ Finset.Icc 1 X,
        replayedVaughanIdentityVLinBound Y (α * n) ≤
          (q : ℝ) / ((min (Int.natMod (a * (n : ℤ)) q) (q - Int.natMod (a * (n : ℤ)) q) : ℕ) : ℝ) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn_lt : n < q := by omega
      have hndiv : ¬ (q : ℤ) ∣ a * (n : ℤ) := by
        intro hdvd
        have hdvd' : q ∣ a.natAbs * n := by
          have h1 := Int.natCast_dvd.mp hdvd
          simpa [Int.natAbs_mul] using h1
        exact absurd (Nat.le_of_dvd hn.1 (hcop.symm.dvd_of_dvd_mul_left hdvd')) (not_le.mpr hn_lt)
      let s := Int.natMod (a * (n : ℤ)) q
      have hs_pos : 1 ≤ s := by
        by_contra hs0
        have heq0 : (a * (n : ℤ)) % (q : ℤ) = 0 := by
          have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
          dsimp only [s, Int.natMod] at hs0; omega
        exact hndiv (Int.dvd_of_emod_eq_zero heq0)
      have hs_lt : s < q := by
        dsimp only [s, Int.natMod]
        have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
        have hlt : (a * (n : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
        omega
      let m := min s (q - s)
      have hm_pos : 1 ≤ m := le_min hs_pos (by omega)
      have hsplit_an : α * (n : ℝ) = ((a * (n : ℤ) : ℤ) : ℝ) / q + θ * n := by
        simp only [θ]; push_cast; ring
      have hdist_base : vDist (((a * (n : ℤ) : ℤ) : ℝ) / q) = (m : ℝ) / q :=
        vDist_intCast_div_natCast (z := a * (n : ℤ)) (by omega : 0 < q)
      have herr_bd : |θ * (n : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        have hn_half : (n : ℝ) ≤ (q : ℝ) / 2 := by
          have : (2 : ℝ) * n ≤ q := by exact_mod_cast (by omega : 2 * n ≤ q)
          linarith
        calc |θ| * (n : ℝ) ≤ (1 / (q : ℝ) ^ 2) * ((q : ℝ) / 2) :=
              mul_le_mul hθ hn_half (Nat.cast_nonneg n) (by positivity)
          _ = 1 / (2 * (q : ℝ)) := by field_simp [hq0.ne']
      have hdist_lb : (m : ℝ) / (2 * (q : ℝ)) ≤ vDist (α * n) := by
        rw [hsplit_an]
        have h1 := vDist_sub_abs_le_add (((a * (n : ℤ) : ℤ) : ℝ) / q) (θ * n)
        rw [hdist_base] at h1
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        calc (m : ℝ) / (2 * (q : ℝ))
            = (m : ℝ) / q - (m : ℝ) / (2 * q) := by ring
          _ ≤ (m : ℝ) / q - 1 / (2 * q) := by gcongr
          _ ≤ (m : ℝ) / q - |θ * n| := by gcongr
          _ ≤ vDist (((a * (n : ℤ) : ℤ) : ℝ) / q + θ * n) := h1
      have hdist_pos : 0 < vDist (α * n) := lt_of_lt_of_le (by positivity) hdist_lb
      simp only [replayedVaughanIdentityVLinBound, hdist_pos.ne', ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hm_pos)]
      have hmul : (m : ℝ) ≤ 2 * (q : ℝ) * vDist (α * n) := by
        have := mul_le_mul_of_nonneg_left hdist_lb (by positivity : (0 : ℝ) ≤ 2 * q)
        rw [mul_div_cancel₀ _ (by positivity)] at this
        exact this
      linarith
    have hinj : ∀ n₁ ∈ Finset.Icc 1 X, ∀ n₂ ∈ Finset.Icc 1 X,
        Int.natMod (a * (n₁ : ℤ)) q = Int.natMod (a * (n₂ : ℤ)) q → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_Icc] at hn₁ hn₂
      have h1 : n₁ < q := by omega
      have h2 : n₂ < q := by omega
      have hbij := (natMod_linear_bij (by omega : 0 < q) (a := a) (u := 0) hcop).1
      have hfin : (⟨n₁, h1⟩ : Fin q) = ⟨n₂, h2⟩ := hbij (Fin.ext (by simpa using h))
      exact congrArg Fin.val hfin
    have hmap_sum :
        ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n) ≤
          ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n)
          ≤ ∑ n ∈ Finset.Icc 1 X,
              (q : ℝ) / ((min (Int.natMod (a * (n : ℤ)) q) (q - Int.natMod (a * (n : ℤ)) q) : ℕ) : ℝ) :=
            Finset.sum_le_sum hbound_term
        _ = ∑ s ∈ (Finset.Icc 1 X).image (fun n : ℕ => Int.natMod (a * (n : ℤ)) q),
              (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
            symm; exact Finset.sum_image (fun n₁ hn₁ n₂ hn₂ h => hinj n₁ hn₁ n₂ hn₂ h)
        _ ≤ ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨n, hn, rfl⟩
            simp only [Finset.mem_Icc] at hn
            have hn_lt : n < q := by omega
            have hndiv : ¬ (q : ℤ) ∣ a * (n : ℤ) := by
              intro hdvd
              have hdvd' : q ∣ a.natAbs * n := by
                have h1 := Int.natCast_dvd.mp hdvd
                simpa [Int.natAbs_mul] using h1
              exact absurd (Nat.le_of_dvd hn.1 (hcop.symm.dvd_of_dvd_mul_left hdvd')) (not_le.mpr hn_lt)
            have hs_pos : 1 ≤ Int.natMod (a * (n : ℤ)) q := by
              by_contra h0
              have : (a * (n : ℤ)) % (q : ℤ) = 0 := by
                dsimp only [Int.natMod] at h0
                have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
                omega
              exact hndiv (Int.dvd_of_emod_eq_zero this)
            have hs_lt : Int.natMod (a * (n : ℤ)) q < q := by
              dsimp only [Int.natMod]
              have hnn : 0 ≤ (a * (n : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
              have hlt : (a * (n : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
              omega
            exact Finset.mem_Ico.mpr ⟨hs_pos, hs_lt⟩
    calc ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n)
        ≤ 2 * (q : ℝ) * Real.log (2 * (q : ℝ)) := hmap_sum.trans (sum_Ico_inv_min_le hq2')
      _ ≤ 9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
          have h1 : (q : ℝ) ≤ (X : ℝ) + q := by linarith [Nat.cast_nonneg (α := ℝ) X]
          have h2 : 0 ≤ (X : ℝ) * Y / q := by positivity
          nlinarith
  · have hq_le_2X : (q : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (not_lt.mp hsmall)
    let K : ℕ := X / q + 1
    have hsub : Finset.Icc 1 X ⊆ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      refine Finset.mem_image.mpr ⟨(n / q, n % q), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [Finset.mem_range, K]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.2)
      · exact Finset.mem_range.mpr (Nat.mod_lt n (by omega))
      · dsimp only; linarith [Nat.div_add_mod n q]
    have hsum_sub :
        ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n) ≤
          ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, replayedVaughanIdentityVLinBound Y (α * ((k * q + r : ℕ) : ℝ)) := by
      calc ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n)
          ≤ ∑ n ∈ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2),
              replayedVaughanIdentityVLinBound Y (α * n) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => replayedVaughanIdentityVLinBound_nonneg hY _
        _ ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range q, replayedVaughanIdentityVLinBound Y (α * ((p.1 * q + p.2 : ℕ) : ℝ)) :=
            Finset.sum_image_le_of_nonneg fun _ _ => replayedVaughanIdentityVLinBound_nonneg hY _
        _ = ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q,
              replayedVaughanIdentityVLinBound Y (α * ((k * q + r : ℕ) : ℝ)) := by rw [Finset.sum_product]
    have hblock : ∀ k : ℕ,
        ∑ r ∈ Finset.range q, replayedVaughanIdentityVLinBound Y (α * ((k * q + r : ℕ) : ℝ)) ≤
          3 * Y + 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
      intro k
      let u : ℤ := round ((q : ℝ) * (θ * (k : ℝ) * (q : ℝ)))
      let sFun : Fin q → ℕ := fun r => Int.natMod (a * (r : ℤ) + u) q
      have hs_lt : ∀ r : Fin q, sFun r < q := fun r => by
        dsimp only [sFun, Int.natMod]
        have hnn : 0 ≤ (a * (r : ℤ) + u) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
        have hlt : (a * (r : ℤ) + u) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
        omega
      let sFin : Fin q → Fin q := fun r => ⟨sFun r, hs_lt r⟩
      have hsBij : Function.Bijective sFin := natMod_linear_bij (by omega : 0 < q) hcop
      have hterm_le : ∀ r : Fin q,
          replayedVaughanIdentityVLinBound Y (α * ((k * q + r : ℕ) : ℝ)) ≤
            if min (sFun r) (q - sFun r) ≤ 1 then Y
            else 2 * (q : ℝ) / ((min (sFun r) (q - sFun r) : ℕ) : ℝ) := by
        intro r
        split_ifs with hm1
        · exact replayedVaughanIdentityVLinBound_le_left Y _
        · have hm2 : 2 ≤ min (sFun r) (q - sFun r) := by omega
          let m := min (sFun r) (q - sFun r)
          let η : ℝ := θ * (k : ℝ) * (q : ℝ) - (u : ℝ) / (q : ℝ)
          let εr : ℝ := η + θ * (r : ℝ)
          have hsplit : α * ((k * q + r : ℕ) : ℝ) =
              (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ) + εr) + ((a * (k : ℤ) : ℤ) : ℝ) := by
            simp only [θ, εr, η]; push_cast; field_simp [hq0.ne']; ring
          have hη_bd : |η| ≤ 1 / (2 * (q : ℝ)) := by
            have h1 : |η| = |(q : ℝ) * (θ * (k : ℝ) * (q : ℝ)) - u| / (q : ℝ) := by
              rw [show η = ((q : ℝ) * (θ * (k : ℝ) * (q : ℝ)) - u) / (q : ℝ) by
                dsimp only [η]; field_simp [hq0.ne'], abs_div, abs_of_pos hq0]
            rw [h1, div_le_div_iff₀ hq0 (by positivity)]
            have h2 := abs_sub_round ((q : ℝ) * (θ * (k : ℝ) * (q : ℝ)))
            change |(q : ℝ) * (θ * (k : ℝ) * (q : ℝ)) - u| ≤ 1 / 2 at h2
            nlinarith [hq0]
          have hθr_bd : |θ * (r : ℝ)| ≤ 1 / (q : ℝ) := by
            rw [abs_mul, abs_of_nonneg (a := ((r : ℕ) : ℝ)) (Nat.cast_nonneg (r : ℕ))]
            have hr_le : ((r : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast r.2.le
            calc |θ| * ((r : ℕ) : ℝ) ≤ (1 / (q : ℝ) ^ 2) * (q : ℝ) :=
                  mul_le_mul hθ hr_le (Nat.cast_nonneg _) (by positivity)
              _ = 1 / (q : ℝ) := by field_simp [hq0.ne']
          have hε_bd : |εr| ≤ 3 / (2 * (q : ℝ)) := by
            calc |εr| ≤ |η| + |θ * (r : ℝ)| := abs_add_le _ _
              _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hη_bd hθr_bd
              _ = 3 / (2 * (q : ℝ)) := by ring
          have hdist_base : vDist (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ)) = (m : ℝ) / (q : ℝ) :=
            vDist_intCast_div_natCast (z := a * (r : ℤ) + u) (by omega : 0 < q)
          have hdist_lb : (m : ℝ) / (4 * (q : ℝ)) ≤ vDist (α * ((k * q + r : ℕ) : ℝ)) := by
            rw [hsplit, vDist_add_int]
            have h1 := vDist_sub_abs_le_add (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ)) εr
            rw [hdist_base] at h1
            have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            calc (m : ℝ) / (4 * (q : ℝ))
                ≤ (m : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
                  rw [le_sub_iff_add_le]
                  have hdiv : (m : ℝ) / (4 * q) + 3 / (2 * q) = ((m : ℝ) + 6) / (4 * q) := by
                    field_simp [hq0.ne']; ring
                  rw [hdiv, div_le_div_iff₀ (by positivity) hq0]
                  nlinarith [hq0, hm2R]
              _ ≤ (m : ℝ) / (q : ℝ) - |εr| := by gcongr
              _ ≤ vDist (((a * (r : ℤ) + u : ℤ) : ℝ) / (q : ℝ) + εr) := h1
          have hdist_pos : 0 < vDist (α * ((k * q + r : ℕ) : ℝ)) :=
            lt_of_lt_of_le (by positivity) hdist_lb
          simp only [replayedVaughanIdentityVLinBound, hdist_pos.ne', ↓reduceIte]
          refine (min_le_right _ _).trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul : (m : ℝ) ≤ 4 * (q : ℝ) * vDist (α * ((k * q + r : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hdist_lb (by positivity : (0 : ℝ) ≤ 4 * q)
            rw [mul_div_cancel₀ _ (by positivity)] at this
            exact this
          linarith
      calc ∑ r ∈ Finset.range q, replayedVaughanIdentityVLinBound Y (α * ((k * q + r : ℕ) : ℝ))
          = ∑ r : Fin q, replayedVaughanIdentityVLinBound Y (α * ((k * q + r : ℕ) : ℝ)) := (Fin.sum_univ_eq_sum_range _ q).symm
        _ ≤ ∑ r : Fin q,
              (if min (sFun r) (q - sFun r) ≤ 1 then Y
               else 2 * (q : ℝ) / ((min (sFun r) (q - sFun r) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun r _ => hterm_le r
        _ = ∑ s : Fin q,
              (if min (s : ℕ) (q - s) ≤ 1 then Y
               else 2 * (q : ℝ) / ((min (s : ℕ) (q - s) : ℕ) : ℝ)) :=
            Fintype.sum_bijective sFin hsBij _ _ fun _ => rfl
        _ = ∑ s ∈ Finset.range q,
              (if min s (q - s) ≤ 1 then Y
               else 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)) :=
            Fin.sum_univ_eq_sum_range
              (fun s => if min s (q - s) ≤ 1 then Y else 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)) q
        _ ≤ ∑ s ∈ Finset.range q, (if min s (q - s) ≤ 1 then Y else 0) +
              ∑ s ∈ Finset.Ico 1 q, 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
            have hsplit_ico : Finset.range q = insert 0 (Finset.Ico 1 q) := by
              ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            have h0_not : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
            rw [hsplit_ico, Finset.sum_insert h0_not, Finset.sum_insert h0_not]
            have h0_val : (if min (0 : ℕ) (q - 0) ≤ 1 then Y else 2 * (q : ℝ) / ((min 0 (q - 0) : ℕ) : ℝ)) = Y := by simp
            have h0_val' : (if min (0 : ℕ) (q - 0) ≤ 1 then Y else 0) = Y := by simp
            rw [h0_val, h0_val', add_assoc]
            refine add_le_add le_rfl ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun s _ => ?_
            split_ifs
            · exact le_add_of_nonneg_right (by positivity)
            · rw [zero_add]
        _ ≤ 3 * Y + 4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
            have hcount : ∑ s ∈ Finset.range q, (if min s (q - s) ≤ 1 then Y else 0) ≤ 3 * Y := by
              have hsub_bad :
                  (Finset.range q).filter (fun s => min s (q - s) ≤ 1) ⊆ ({0, 1, q - 1} : Finset ℕ) := by
                intro s hs
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
                  Finset.mem_singleton] at hs ⊢; omega
              calc ∑ s ∈ Finset.range q, (if min s (q - s) ≤ 1 then Y else 0)
                  = ∑ _s ∈ (Finset.range q).filter (fun s => min s (q - s) ≤ 1), Y := by
                    rw [Finset.sum_filter]
                _ = (((Finset.range q).filter (fun s => min s (q - s) ≤ 1)).card : ℝ) * Y := by simp
                _ ≤ (({0, 1, q - 1} : Finset ℕ).card : ℝ) * Y :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) hY
                _ ≤ 3 * Y := by gcongr; norm_cast; exact Finset.card_le_three
            have hrec : ∑ s ∈ Finset.Ico 1 q, 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤
                4 * (q : ℝ) * Real.log (2 * (q : ℝ)) := by
              have hrewrite : ∑ s ∈ Finset.Ico 1 q, 2 * (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
                  2 * ∑ s ∈ Finset.Ico 1 q, (q : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hrewrite]; linarith [sum_Ico_inv_min_le hq2']
            exact add_le_add hcount hrec
    have hK_le : (K : ℝ) ≤ (X : ℝ) / q + 1 := by
      have hdiv : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := Nat.cast_div_le
      simp only [K, Nat.cast_add, Nat.cast_one]; linarith
    have hK_le_three : (K : ℝ) ≤ 3 * ((X : ℝ) / q) := by
      have h1 : (1 : ℝ) ≤ 2 * ((X : ℝ) / q) := by
        rw [← mul_div_assoc, le_div_iff₀ hq0]; linarith
      linarith
    calc ∑ n ∈ Finset.Icc 1 X, replayedVaughanIdentityVLinBound Y (α * n)
        ≤ ∑ _k ∈ Finset.range K, (3 * Y + 4 * (q : ℝ) * Real.log (2 * (q : ℝ))) :=
          hsum_sub.trans (Finset.sum_le_sum fun k _ => hblock k)
      _ = (K : ℝ) * (3 * Y) + (K : ℝ) * (4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (3 * ((X : ℝ) / q)) * (3 * Y) +
            ((X : ℝ) / q + 1) * (4 * (q : ℝ) * Real.log (2 * (q : ℝ))) := add_le_add
            (mul_le_mul_of_nonneg_right hK_le_three (by positivity))
            (mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ = 4 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ))) + 9 * ((X : ℝ) * Y / q) := by
          field_simp [hq0.ne']; ring
      _ ≤ 9 * (((X : ℝ) + q) * Real.log (2 * (q : ℝ)) + (X : ℝ) * Y / q) := by
          have h1 : 0 ≤ ((X : ℝ) + q) * Real.log (2 * (q : ℝ)) := by positivity
          have h2 : 0 ≤ (X : ℝ) * Y / q := by positivity
          linarith

theorem sum_Icc_card_divisors_sq_le (Y : ℕ) :
    ∑ m ∈ Finset.Icc 1 Y, ((Nat.divisors m).card : ℝ) ^ 2 ≤
      (Y : ℝ) * (1 + Real.log (max Y 1 : ℕ)) ^ 3 := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  · have hmax : max Y 1 = Y := max_eq_left hY
    rw [hmax]
    let B := Finset.Icc 1 Y
    have hsq : ∀ m ∈ B, ((Nat.divisors m).card : ℝ) ^ 2 =
        ∑ p ∈ m.divisors ×ˢ m.divisors, (1 : ℝ) := by
      intro m _
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
    have hswap : ∑ m ∈ B, ((Nat.divisors m).card : ℝ) ^ 2 =
        ∑ p ∈ B ×ˢ B, (((B.filter (fun m => Nat.lcm p.1 p.2 ∣ m)).card : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl hsq]
      have hcomm :
          ∑ m ∈ B, ∑ p ∈ m.divisors ×ˢ m.divisors, (1 : ℝ) =
            ∑ m ∈ B, ∑ p ∈ B ×ˢ B, if Nat.lcm p.1 p.2 ∣ m then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hm_le : m ≤ Y := (Finset.mem_Icc.mp hm).2
        have hsub : m.divisors ×ˢ m.divisors ⊆ B ×ˢ B := by
          intro p hp
          simp only [Finset.mem_product, Nat.mem_divisors] at hp
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hp.1.1 hm_pos,
            (Nat.le_of_dvd hm_pos hp.1.1).trans hm_le⟩,
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hp.2.1 hm_pos,
              (Nat.le_of_dvd hm_pos hp.2.1).trans hm_le⟩⟩
        have hfilt : (B ×ˢ B).filter (fun p => Nat.lcm p.1 p.2 ∣ m) = m.divisors ×ˢ m.divisors := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hlcm⟩
            exact ⟨⟨(Nat.dvd_lcm_left p.1 p.2).trans hlcm, hm_pos.ne'⟩,
              ⟨(Nat.dvd_lcm_right p.1 p.2).trans hlcm, hm_pos.ne'⟩⟩
          · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
            exact ⟨⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1 hm_pos, (Nat.le_of_dvd hm_pos h1).trans hm_le⟩,
              Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h2 hm_pos, (Nat.le_of_dvd hm_pos h2).trans hm_le⟩⟩,
              Nat.lcm_dvd h1 h2⟩
        rw [← hfilt, Finset.sum_filter]
      rw [hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : ∀ p ∈ B ×ˢ B,
        (((B.filter (fun m => Nat.lcm p.1 p.2 ∣ m)).card : ℕ) : ℝ) ≤
          (Y : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc, B] at hp
      let L := Nat.lcm p.1 p.2
      have hL_pos : 0 < L := Nat.lcm_pos hp.1.1 hp.2.1
      have hinj : Finset.card (B.filter (fun m => L ∣ m)) ≤ (Finset.Icc 1 (Y / L)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m / L) ?_ ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, B] at hm
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hL_pos,
            Nat.div_le_div_right hm.1.2⟩
        · intro m₁ hm₁ m₂ hm₂ h
          dsimp only at h
          simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          calc m₁ = L * (m₁ / L) := (Nat.mul_div_cancel' hm₁.2).symm
            _ = L * (m₂ / L) := by rw [h]
            _ = m₂ := Nat.mul_div_cancel' hm₂.2
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hinj
      have hinjR : ((B.filter (fun m => L ∣ m)).card : ℝ) ≤ ((Y / L : ℕ) : ℝ) := by
        exact_mod_cast hinj
      exact hinjR.trans (Nat.cast_div_le (m := Y) (n := L))
    let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
    have hφ_inj : ∀ p₁ ∈ B ×ˢ B, ∀ p₂ ∈ B ×ˢ B, φ p₁ = φ p₂ → p₁ = p₂ := by
      intro p₁ _ p₂ _ heq
      have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg Prod.fst heq
      have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 :=
        congrArg (fun x => x.2.1) heq
      have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 :=
        congrArg (fun x => x.2.2) heq
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
          _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [hu, hg]
          _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
      have h2 : p₁.2 = p₂.2 := by
        calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
          _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [hv, hg]
          _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
      exact Prod.ext h1 h2
    have hφ_mem : (B ×ˢ B).image φ ⊆ B ×ˢ (B ×ˢ B) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc, B] at hp ⊢
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp.1.1
      have hg_le : Nat.gcd p.1 p.2 ≤ Y :=
        (Nat.le_of_dvd hp.1.1 (Nat.gcd_dvd_left p.1 p.2)).trans hp.1.2
      exact ⟨⟨hg_pos, hg_le⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hp.1.1 (Nat.gcd_dvd_left p.1 p.2)) hg_pos,
          (Nat.div_le_self p.1 _).trans hp.1.2⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd hp.2.1 (Nat.gcd_dvd_right p.1 p.2)) hg_pos,
          (Nat.div_le_self p.2 _).trans hp.2.2⟩⟩⟩
    have hlcm_eq : ∀ p ∈ B ×ˢ B,
        (Nat.lcm p.1 p.2 : ℝ) = ((φ p).1 : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2 : ℝ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc, B] at hp
      have hg_lcm := Nat.gcd_mul_lcm p.1 p.2
      have h1 : p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
      have h2 : p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
      have hmul : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 =
          Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by
        calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := hg_lcm
          _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
                (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [← h1, ← h2]
          _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by ring
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp.1.1
      exact_mod_cast Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have hY_R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hharm := sum_inv_le_one_add_log hY_R
    rw [Nat.floor_natCast] at hharm
    have hharm_nn : 0 ≤ ∑ n ∈ B, (n : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ m ∈ B, ((Nat.divisors m).card : ℝ) ^ 2
        = ∑ p ∈ B ×ˢ B, (((B.filter (fun m => Nat.lcm p.1 p.2 ∣ m)).card : ℕ) : ℝ) := hswap
      _ ≤ ∑ p ∈ B ×ˢ B, (Y : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := Finset.sum_le_sum hcard_le
      _ = ∑ p ∈ B ×ˢ B, (Y : ℝ) / (((φ p).1 : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2 : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_; rw [hlcm_eq p hp]
      _ = ∑ t ∈ (B ×ˢ B).image φ, (Y : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
          symm; exact Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj p₁ hp₁ p₂ hp₂ h)
      _ ≤ ∑ t ∈ B ×ˢ (B ×ˢ B), (Y : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_mem fun _ _ _ => by positivity
      _ = (Y : ℝ) * (∑ n ∈ B, (n : ℝ)⁻¹) ^ 3 := by
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product]
          simp only [div_eq_mul_inv, mul_inv, mul_assoc]
          have hliftY :
              ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (Y : ℝ) * ((g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹)) =
                (Y : ℝ) * ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
            calc ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (Y : ℝ) * ((g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹))
                = ∑ g ∈ B, ∑ u ∈ B, (Y : ℝ) * ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
                    rw [← Finset.mul_sum]
              _ = ∑ g ∈ B, (Y : ℝ) * ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                    refine Finset.sum_congr rfl fun g _ => by rw [← Finset.mul_sum]
              _ = (Y : ℝ) * ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                    rw [← Finset.mul_sum]
          rw [hliftY]
          congr 1
          rw [pow_three]
          calc ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹)
              = ∑ g ∈ B, ∑ u ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * ∑ v ∈ B, (v : ℝ)⁻¹) := by
                  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
                  simp only [← mul_assoc]; rw [← Finset.mul_sum]
            _ = ∑ g ∈ B, (g : ℝ)⁻¹ * ((∑ u ∈ B, (u : ℝ)⁻¹) * ∑ v ∈ B, (v : ℝ)⁻¹) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [← Finset.mul_sum]
                  congr 1
                  rw [← Finset.sum_mul]
            _ = (∑ g ∈ B, (g : ℝ)⁻¹) * ((∑ u ∈ B, (u : ℝ)⁻¹) * ∑ v ∈ B, (v : ℝ)⁻¹) := by
                  rw [← Finset.sum_mul]
      _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
          gcongr

end DivisorSecondMomentAndLinearBounds

end AnalyticNumberTheory.ExponentialSums
