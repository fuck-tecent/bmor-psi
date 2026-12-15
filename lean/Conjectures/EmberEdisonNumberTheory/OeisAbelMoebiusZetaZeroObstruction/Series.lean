import Mathlib

open MeasureTheory Set Filter Asymptotics TopologicalSpace
open Complex hiding exp log
open scoped Topology

namespace OEIS.A055615

noncomputable section

def moebiusAbelCoeff (n : ℕ) : ℂ :=
  (n : ℂ) * (ArithmeticFunction.moebius n : ℂ)

def moebiusAbelTerm (n : ℕ) (t : ℝ) : ℂ :=
  moebiusAbelCoeff n * (Real.exp (-(n : ℝ) * t) : ℂ)

def moebiusAbelSeries (t : ℝ) : ℂ :=
  ∑' n : ℕ, moebiusAbelTerm n t

theorem moebiusAbelCoeff_zero : moebiusAbelCoeff 0 = 0 := by
  simp [moebiusAbelCoeff]

theorem moebiusAbelTerm_zero (t : ℝ) : moebiusAbelTerm 0 t = 0 := by
  simp [moebiusAbelTerm, moebiusAbelCoeff]

theorem norm_moebiusAbelCoeff_le (n : ℕ) :
    ‖moebiusAbelCoeff n‖ ≤ (n : ℝ) := by
  rw [moebiusAbelCoeff, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
  have hcast : |(ArithmeticFunction.moebius n : ℝ)| ≤ (1 : ℝ) := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact ArithmeticFunction.abs_moebius_le_one
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg n : 0 ≤ (n : ℝ))

theorem norm_moebiusAbelTerm_le (n : ℕ) (t : ℝ) :
    ‖moebiusAbelTerm n t‖ ≤ (n : ℝ) * Real.exp (-(n : ℝ) * t) := by
  rw [moebiusAbelTerm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (norm_moebiusAbelCoeff_le n) (Real.exp_nonneg _)

theorem summable_norm_moebiusAbelTerm {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => ‖moebiusAbelTerm n t‖) := by
  refine (Real.summable_pow_mul_exp_neg_nat_mul 1 ht).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [pow_one]
  calc
    ‖moebiusAbelTerm n t‖
      ≤ (n : ℝ) * Real.exp (-(n : ℝ) * t) := norm_moebiusAbelTerm_le n t
    _ = (n : ℝ) * Real.exp (-t * (n : ℝ)) := by
        congr 1
        ring

theorem summable_moebiusAbelTerm {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => moebiusAbelTerm n t) :=
  (summable_norm_moebiusAbelTerm ht).of_norm

theorem hasSum_moebiusAbelTerm {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => moebiusAbelTerm n t) (moebiusAbelSeries t) :=
  (summable_moebiusAbelTerm ht).hasSum

private def moebiusAbelComplexTerm (n : ℕ) (z : ℂ) : ℂ :=
  moebiusAbelCoeff n * Complex.exp (-(n : ℂ) * z)

private theorem moebiusAbelComplexTerm_ofReal (n : ℕ) (t : ℝ) :
    moebiusAbelComplexTerm n (t : ℂ) = moebiusAbelTerm n t := by
  have harg : -(n : ℂ) * (t : ℂ) = ((-(n : ℝ) * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [moebiusAbelComplexTerm, moebiusAbelTerm, harg, ← Complex.ofReal_exp]

private theorem norm_moebiusAbelComplexTerm (n : ℕ) (z : ℂ) :
    ‖moebiusAbelComplexTerm n z‖ =
      ‖moebiusAbelCoeff n‖ * Real.exp (-(n : ℝ) * z.re) := by
  rw [moebiusAbelComplexTerm, norm_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private theorem norm_moebiusAbelComplexTerm_le_norm_of_re_gt
    (n : ℕ) {a : ℝ} {z : ℂ} (hz : a < z.re) :
    ‖moebiusAbelComplexTerm n z‖ ≤ ‖moebiusAbelComplexTerm n (a : ℂ)‖ := by
  simp only [norm_moebiusAbelComplexTerm, Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hn : (n : ℝ) * a ≤ (n : ℝ) * z.re :=
    mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg n)
  linarith

private theorem summable_norm_moebiusAbelComplexTerm {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => ‖moebiusAbelComplexTerm n (a : ℂ)‖) := by
  refine (Real.summable_pow_mul_exp_neg_nat_mul 1 ha).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [norm_moebiusAbelComplexTerm, pow_one]
  simp only [Complex.ofReal_re]
  calc
    ‖moebiusAbelCoeff n‖ * Real.exp (-(n : ℝ) * a)
      ≤ (n : ℝ) * Real.exp (-(n : ℝ) * a) :=
        mul_le_mul_of_nonneg_right (norm_moebiusAbelCoeff_le n) (Real.exp_nonneg _)
    _ = (n : ℝ) * Real.exp (-a * (n : ℝ)) := by
      rw [show -(n : ℝ) * a = -a * (n : ℝ) by ring]

private theorem differentiable_moebiusAbelComplexTerm (n : ℕ) :
    Differentiable ℂ (moebiusAbelComplexTerm n) := by
  unfold moebiusAbelComplexTerm
  fun_prop

private theorem differentiableOn_moebiusAbelComplexSeries {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, moebiusAbelComplexTerm n z)
      {z : ℂ | a < z.re} := by
  refine differentiableOn_tsum_of_summable_norm
    (summable_norm_moebiusAbelComplexTerm ha)
    (fun n => (differentiable_moebiusAbelComplexTerm n).differentiableOn)
    (Complex.isOpen_re_gt a)
    (fun n z hz => norm_moebiusAbelComplexTerm_le_norm_of_re_gt n hz)

theorem continuousOn_moebiusAbelSeries :
    ContinuousOn moebiusAbelSeries (Ioi 0) := by
  intro t ht
  have htpos : 0 < t := ht
  have ha : 0 < t / 2 := half_pos htpos
  have hmem : (t : ℂ) ∈ {z : ℂ | t / 2 < z.re} := by
    change t / 2 < (t : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  have hcat : ContinuousAt
      (fun x : ℝ => ∑' n : ℕ, moebiusAbelComplexTerm n (x : ℂ)) t :=
    ((differentiableOn_moebiusAbelComplexSeries ha).differentiableAt
      ((Complex.isOpen_re_gt (t / 2)).mem_nhds hmem)).continuousAt.comp
      continuous_ofReal.continuousAt
  apply ContinuousAt.continuousWithinAt
  refine hcat.congr (Filter.Eventually.of_forall fun x => ?_)
  exact tsum_congr fun n => moebiusAbelComplexTerm_ofReal n x

theorem locallyIntegrableOn_moebiusAbelSeries :
    LocallyIntegrableOn moebiusAbelSeries (Ioi 0) :=
  ContinuousOn.locallyIntegrableOn continuousOn_moebiusAbelSeries measurableSet_Ioi

private def moebiusAbelTail (n : ℕ) : ℝ :=
  (n : ℝ) * Real.exp (-((n : ℝ) - 1))

private theorem summable_moebiusAbelTail : Summable moebiusAbelTail := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos).mul_left (Real.exp 1)
  refine h.congr fun n => ?_
  dsimp [moebiusAbelTail]
  rw [pow_one, ← mul_assoc, mul_comm (Real.exp 1) (n : ℝ), mul_assoc,
    ← Real.exp_add]
  have harg : (1 : ℝ) + -1 * (n : ℝ) = -((n : ℝ) - 1) := by ring
  rw [harg]

private theorem norm_moebiusAbelTerm_le_exp_mul_tail {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ‖moebiusAbelTerm n t‖ ≤ Real.exp (-t) * moebiusAbelTail n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [moebiusAbelTerm, moebiusAbelCoeff, moebiusAbelTail]
  · have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hn1nat : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne'
    have hn1 : 0 ≤ (n : ℝ) - 1 := by
      have hncast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1nat
      linarith
    have hexp : Real.exp (-(n : ℝ) * t) ≤
        Real.exp (-t) * Real.exp (-((n : ℝ) - 1)) := by
      rw [show -(n : ℝ) * t = -t + (-((n : ℝ) - 1)) * t by ring,
        Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-t)).le
      apply Real.exp_le_exp.mpr
      have hmul : ((n : ℝ) - 1) * 1 ≤ ((n : ℝ) - 1) * t :=
        mul_le_mul_of_nonneg_left ht hn1
      linarith
    calc
      ‖moebiusAbelTerm n t‖
        ≤ (n : ℝ) * Real.exp (-(n : ℝ) * t) := norm_moebiusAbelTerm_le n t
      _ ≤ (n : ℝ) * (Real.exp (-t) * Real.exp (-((n : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg n)
      _ = Real.exp (-t) * moebiusAbelTail n := by
        dsimp [moebiusAbelTail]
        ring

theorem isBigO_moebiusAbelSeries_atTop :
    moebiusAbelSeries =O[Filter.atTop] fun t : ℝ => Real.exp (-t) := by
  let C : ℝ := ∑' n : ℕ, moebiusAbelTail n
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hnorm : Summable (fun n : ℕ => ‖moebiusAbelTerm n t‖) :=
    summable_norm_moebiusAbelTerm htpos
  change ‖∑' n : ℕ, moebiusAbelTerm n t‖ ≤ C * ‖Real.exp (-t)‖
  calc
    ‖∑' n : ℕ, moebiusAbelTerm n t‖
      ≤ ∑' n : ℕ, ‖moebiusAbelTerm n t‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, Real.exp (-t) * moebiusAbelTail n :=
      hnorm.tsum_mono (summable_moebiusAbelTail.mul_left _) fun n =>
        norm_moebiusAbelTerm_le_exp_mul_tail ht n
    _ = Real.exp (-t) * C := tsum_mul_left
    _ = C * ‖Real.exp (-t)‖ := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]

end

end OEIS.A055615
