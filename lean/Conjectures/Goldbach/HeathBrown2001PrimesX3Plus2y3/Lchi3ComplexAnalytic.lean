import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.GeneralTypeIDifference

/-!
# Module 7I: Analytic Continuation of L(s, chi_3) to Re(s) > 3/4 and Vertical-Line Bounds

This module constructs the complex L-function Lchi3Complex(s) on the half-plane Re(s) > 3/4
via Abel summation of partialSumA (from CubicLFunction.lean) and establishes:

1. Elementary complex power-difference bound:
     ‖(n + 1)^(-s) - (n + 2)^(-s)‖ <= ‖s‖ * (n + 1)^(-(Re s + 1))  for Re s > 0.
2. Absolute summability of Lchi3ComplexTerm s on the entire half-plane Re(s) > 3/4.
3. Exact agreement Lchi3Complex (sigma : C) = (Lchi3Real sigma : C) for sigma >= 1, and
   exact agreement Lchi3Complex s = sum'_{n >= 1} aReal(n) / n^s for Re(s) > 1.
4. Uniform norm bound ‖Lchi3Complex s‖ <= C_0 * ‖s‖ on Re(s) >= 1 and explicit
   Lipschitz continuity along vertical lines Re(s) in [1, 2].
-/

namespace HeathBrown2001

open Filter Topology

/-! ## Section 1: Complex Power-Difference Bound via Fundamental Theorem of Calculus -/

/-- Complex norm of (t : C)^z for positive real t > 0 is t^(z.re). -/
lemma norm_ofReal_cpow_of_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]

/-- Derivative of t -> (t : C)^(-s) on positive reals t > 0 is (-s) * (t : C)^(-s - 1). -/
lemma hasDerivAt_ofReal_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
  have hslit : (t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [ht]
  have hC : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hslit
  exact hC.comp_ofReal

/-- Elementary complex Abel-summation difference bound:
    for n : N and Re(s) > 0,
      ‖((n : C) + 1)^(-s) - ((n : C) + 2)^(-s)‖ <= ‖s‖ * ((n : R) + 1)^(-(s.re + 1)). -/
theorem norm_cpow_neg_sub_succ_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s)‖ ≤
      ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
  set a : ℝ := (n : ℝ) + 1
  set b : ℝ := (n : ℝ) + 2
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_ofReal_cpow_neg (lt_of_lt_of_le ha_pos hx.1) s
  have hcont : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul ?_
    refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn (fun x hx => ?_)
    rw [Complex.mem_slitPlane_iff]
    left
    simp [lt_of_lt_of_le ha_pos hx.1]
  have hint : IntervalIntegrable (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have heq : ((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s) =
      -(∫ x in a..b, (-s) * (x : ℂ) ^ (-s - 1)) := by
    have haC : (a : ℂ) = (n : ℂ) + 1 := by dsimp [a]; push_cast; rfl
    have hbC : (b : ℂ) = (n : ℂ) + 2 := by dsimp [b]; push_cast; rfl
    rw [hftc, haC, hbC]
    ring
  rw [heq, norm_neg]
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_of_pos hx_pos]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos ha_pos hx.1.le (by linarith)
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hba : |b - a| = 1 := by
    dsimp [a, b]
    norm_num
  rw [hba, mul_one] at hnorm_int
  exact hnorm_int

/-! ## Section 2: Complex L-Function Lchi3Complex on Re(s) > 3/4 -/

/-- General term of the Abel-summed complex L-function L(s, chi_3). -/
noncomputable def Lchi3ComplexTerm (s : ℂ) (n : ℕ) : ℂ :=
  (partialSumA (n + 1) : ℂ) * (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))

/-- Complex L-function L(s, chi_3) defined via Abel summation on the half-plane Re(s) > 3/4. -/
noncomputable def Lchi3Complex (s : ℂ) : ℂ :=
  ∑' n : ℕ, Lchi3ComplexTerm s n

/-- Pointwise norm bound on Lchi3ComplexTerm s n for Re(s) > 0. -/
lemma norm_Lchi3ComplexTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖Lchi3ComplexTerm s n‖ ≤ (50000 * ‖s‖) * (1 / ((n : ℝ) + 1) ^ (s.re + 1 / 4)) := by
  unfold Lchi3ComplexTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hA := abs_partialSumA_le (n + 1)
  have hdiff := norm_cpow_neg_sub_succ_le n hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2le : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  have hrpow1 : (((n + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤
      (2 * ((n : ℝ) + 1)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) h2le (by positivity)
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hA2 : |partialSumA (n + 1)| ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    calc |partialSumA (n + 1)|
        ≤ 25000 * (((n + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 4) := hA
      _ ≤ 25000 * (2 * ((n : ℝ) + 1)) ^ ((3 : ℝ) / 4) := by linarith
      _ = 25000 * (2 : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ 25000 * 2 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
          have : 0 ≤ ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
          nlinarith
      _ = 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by ring
  have hmul := mul_le_mul hA2 hdiff (norm_nonneg _) (by positivity)
  have hexp : ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((n : ℝ) + 1) ^ (-(s.re + 1)) =
      1 / ((n : ℝ) + 1) ^ (s.re + 1 / 4) := by
    rw [← Real.rpow_add hpos, one_div, ← Real.rpow_neg hpos.le]
    congr 1
    ring
  calc |partialSumA (n + 1)| * ‖((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s)‖
      ≤ (50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4)) * (‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) := hmul
    _ = (50000 * ‖s‖) * (((n : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((n : ℝ) + 1) ^ (-(s.re + 1))) := by ring
    _ = (50000 * ‖s‖) * (1 / ((n : ℝ) + 1) ^ (s.re + 1 / 4)) := by rw [hexp]

/-- Absolute summability of Lchi3ComplexTerm s on the entire half-plane Re(s) > 3/4. -/
theorem summable_Lchi3ComplexTerm {s : ℂ} (hs : (3 : ℝ) / 4 < s.re) :
    Summable (Lchi3ComplexTerm s) := by
  have hs0 : 0 < s.re := by linarith
  have hgt1 : 1 < s.re + 1 / 4 := by linarith
  have hbase : Summable (fun n : ℕ => (50000 * ‖s‖) * (1 / ((n : ℝ) + 1) ^ (s.re + 1 / 4))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (s.re + 1 / 4)) :=
      Real.summable_one_div_nat_rpow.mpr hgt1
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 1 / 4)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_left (50000 * ‖s‖)
  exact Summable.of_norm_bounded hbase (fun n => norm_Lchi3ComplexTerm_le n hs0)

/-- Agreement on the real half-line sigma >= 1: Lchi3Complex (sigma : C) = (Lchi3Real sigma : C). -/
theorem Lchi3Complex_ofReal {σ : ℝ} (_hσ : 1 ≤ σ) :
    Lchi3Complex (σ : ℂ) = (Lchi3Real σ : ℂ) := by
  unfold Lchi3Complex Lchi3Real
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  unfold Lchi3ComplexTerm
  have h1 : ((n : ℂ) + 1) ^ (-(σ : ℂ)) = ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) := by
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
  have h2 : ((n : ℂ) + 2) ^ (-(σ : ℂ)) = ((((n : ℝ) + 2) ^ (-σ) : ℝ) : ℂ) := by
    have hcast : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
  rw [h1, h2]
  push_cast
  rfl

/-- Agreement with the Dirichlet series sum'_{n >= 1} aReal(n) / n^s for Re(s) > 1. -/
theorem Lchi3Complex_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    Lchi3Complex s = ∑' n : ℕ, (aReal (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s := by
  have hdir_sum : Summable (fun n : ℕ => (aReal (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have hR : Summable (fun n : ℕ => ‖aReal (n + 1) / ((n : ℝ) + 1) ^ s.re‖) :=
      (summable_aReal_div_rpow hs).norm
    refine Summable.of_norm_bounded hR (fun n => ?_)
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, Complex.norm_real, hcast, norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _)]
  have habel_sum : Summable (Lchi3ComplexTerm s) :=
    summable_Lchi3ComplexTerm (by linarith)
  -- Compare finite sums via summation by parts:
  -- sum_{n=0}^{M-1} a(n+1) * (n+1)^(-s) = sum_{n=0}^{M-1} A(n+1) * ((n+1)^(-s) - (n+2)^(-s)) + A(M) * (M+1)^(-s).
  have hfin : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (aReal (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s =
        (∑ n ∈ Finset.range M, Lchi3ComplexTerm s n) +
        (partialSumA M : ℂ) * ((M : ℂ) + 1) ^ (-s) := by
    intro M
    induction M with
    | zero =>
      simp [partialSumA_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold Lchi3ComplexTerm
      have hA : (partialSumA (M + 1) : ℂ) = (partialSumA M : ℂ) + (aReal (M + 1) : ℂ) := by
        exact_mod_cast partialSumA_succ M
      have hdiv : (aReal (M + 1) : ℂ) / ((M : ℂ) + 1) ^ s =
          (aReal (M + 1) : ℂ) * ((M : ℂ) + 1) ^ (-s) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg]
      have hcast2 : (((M + 1 : ℕ) : ℂ) + 1) = ((M : ℂ) + 2) := by push_cast; ring
      rw [hdiv, hcast2, hA]
      ring
  have hrem : Tendsto (fun M : ℕ => (partialSumA M : ℂ) * ((M : ℂ) + 1) ^ (-s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun M : ℕ => (25000 : ℝ) * ((M : ℝ) + 1) ^ (-(s.re - 3 / 4))) atTop (nhds 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ (-(s.re - 3 / 4))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hadd : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      have hcomp := hpow.comp hadd
      simpa using hcomp.const_mul (25000 : ℝ)
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hupper
    have hcast : ((M : ℂ) + 1) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcast,
      norm_ofReal_cpow_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hA := abs_partialSumA_le M
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    calc |partialSumA M| * ((M : ℝ) + 1) ^ (-s.re)
        ≤ (25000 * ((M : ℝ) + 1) ^ ((3 : ℝ) / 4)) * ((M : ℝ) + 1) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 25000 * (((M : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((M : ℝ) + 1) ^ (-s.re)) := by ring
      _ = 25000 * ((M : ℝ) + 1) ^ (-(s.re - 3 / 4)) := by
          rw [← Real.rpow_add hpos]
          congr 2
          ring
  have ht1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (aReal (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s)
      atTop (nhds (∑' n : ℕ, (aReal (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s)) :=
    hdir_sum.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, Lchi3ComplexTerm s n) +
      (partialSumA M : ℂ) * ((M : ℂ) + 1) ^ (-s)) atTop (nhds (Lchi3Complex s)) := by
    simpa [Lchi3Complex] using habel_sum.hasSum.tendsto_sum_nat.add hrem
  have ht1' : Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, Lchi3ComplexTerm s n) +
      (partialSumA M : ℂ) * ((M : ℂ) + 1) ^ (-s))
      atTop (nhds (∑' n : ℕ, (aReal (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s)) :=
    ht1.congr hfin
  exact tendsto_nhds_unique ht2 ht1'

/-! ## Section 3: Uniform Norm Bound on Re(s) >= 1 and Vertical-Line Lipschitz Continuity -/

/-- Uniform linear-in-‖s‖ bound for Lchi3Complex on the entire closed half-plane Re(s) >= 1. -/
theorem norm_Lchi3Complex_le {s : ℂ} (hs : 1 ≤ s.re) :
    ‖Lchi3Complex s‖ ≤ (50000 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)) * ‖s‖ := by
  have hsum := summable_Lchi3ComplexTerm (by linarith : (3 : ℝ) / 4 < s.re)
  have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((5 : ℝ) / 4)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
  calc ‖Lchi3Complex s‖
      ≤ ∑' n : ℕ, ‖Lchi3ComplexTerm s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (50000 * ‖s‖) * (1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum.norm (hbase.mul_left _)
        have h1 := norm_Lchi3ComplexTerm_le n (by linarith : 0 < s.re)
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpow_le : ((n : ℝ) + 1) ^ ((5 : ℝ) / 4) ≤ ((n : ℝ) + 1) ^ (s.re + 1 / 4) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        have hdiv_le : 1 / ((n : ℝ) + 1) ^ (s.re + 1 / 4) ≤ 1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4) :=
          one_div_le_one_div_of_le (by positivity) hpow_le
        have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 50000 * ‖s‖)
        linarith
    _ = (50000 * ‖s‖) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4) := tsum_mul_left
    _ = (50000 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((5 : ℝ) / 4)) * ‖s‖ := by ring

/-- Pointwise Lipschitz bound for the complex power difference along a horizontal segment
    s₁ = sigma + i*t -> s₀ = 1 + i*t with sigma in [1, 2]. -/
lemma norm_cpow_diff_sub_le (n : ℕ) (t : ℝ) {σ : ℝ} (hσ1 : 1 ≤ σ) (_hσ2 : σ ≤ 2) :
    ‖(((n : ℂ) + 1) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) -
        ((n : ℂ) + 2) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) -
      (((n : ℂ) + 1) ^ (-(1 + (t : ℂ) * Complex.I)) -
        ((n : ℂ) + 2) ^ (-(1 + (t : ℂ) * Complex.I)))‖ ≤
      (1 + (2 + |t|) * Real.log ((n : ℝ) + 2)) *
        ((n : ℝ) + 1) ^ (-(2 : ℝ)) * (σ - 1) := by
  set a : ℝ := (n : ℝ) + 1
  set b : ℝ := (n : ℝ) + 2
  have ha_pos : 0 < a := by positivity
  have ha_ge1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  -- Rewrite both differences as integrals from a to b:
  -- a^(-s) - b^(-s) = s * int_a^b x^(-s-1) dx
  have hint_eq : ∀ u : ℝ, 1 ≤ u →
      ((n : ℂ) + 1) ^ (-((u : ℂ) + (t : ℂ) * Complex.I)) -
        ((n : ℂ) + 2) ^ (-((u : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ x in a..b, ((u : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ) ^ (-((u : ℂ) + (t : ℂ) * Complex.I) - 1) := by
    intro u hu
    set s : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun x' : ℝ => (x' : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact hasDerivAt_ofReal_cpow_neg (lt_of_lt_of_le ha_pos hx.1) s
    have hcont : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.mul ?_
      refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn (fun x hx => ?_)
      rw [Complex.mem_slitPlane_iff]
      left
      simp [lt_of_lt_of_le ha_pos hx.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have haC : (a : ℂ) = (n : ℂ) + 1 := by dsimp [a]; push_cast; rfl
    have hbC : (b : ℂ) = (n : ℂ) + 2 := by dsimp [b]; push_cast; rfl
    have hneg : ∫ x in a..b, s * (x : ℂ) ^ (-s - 1) =
        -(∫ x in a..b, (-s) * (x : ℂ) ^ (-s - 1)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun x _ => by ring)
    rw [hneg, hftc, haC, hbC]
    ring
  have hint0_eq := hint_eq 1 le_rfl
  simp only [Complex.ofReal_one] at hint0_eq
  rw [hint_eq σ hσ1, hint0_eq]
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set s₀ : ℂ := 1 + (t : ℂ) * Complex.I
  have hint1 : IntervalIntegrable (fun x : ℝ => s₁ * (x : ℂ) ^ (-s₁ - 1)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn (fun x hx => ?_))
    rw [Complex.mem_slitPlane_iff]; left; simp [lt_of_lt_of_le ha_pos hx.1]
  have hint0 : IntervalIntegrable (fun x : ℝ => s₀ * (x : ℂ) ^ (-s₀ - 1)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn (fun x hx => ?_))
    rw [Complex.mem_slitPlane_iff]; left; simp [lt_of_lt_of_le ha_pos hx.1]
  rw [← intervalIntegral.integral_sub hint1 hint0]
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖s₁ * (x : ℂ) ^ (-s₁ - 1) - s₀ * (x : ℂ) ^ (-s₀ - 1)‖ ≤
        (1 + (2 + |t|) * Real.log b) * a ^ (-(2 : ℝ)) * (σ - 1) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hx_ge1 : 1 ≤ x := le_trans ha_ge1 hx.1.le
    have hx_le_b : x ≤ b := hx.2
    -- Split s₁ * x^(-s₁-1) - s₀ * x^(-s₀-1) = (s₁ - s₀) * x^(-s₁-1) + s₀ * (x^(-s₁-1) - x^(-s₀-1))
    have hsplit : s₁ * (x : ℂ) ^ (-s₁ - 1) - s₀ * (x : ℂ) ^ (-s₀ - 1) =
        (s₁ - s₀) * (x : ℂ) ^ (-s₁ - 1) + s₀ * ((x : ℂ) ^ (-s₁ - 1) - (x : ℂ) ^ (-s₀ - 1)) := by
      ring
    rw [hsplit]
    have hs1_sub_s0 : ‖s₁ - s₀‖ = σ - 1 := by
      have heq : s₁ - s₀ = ((σ - 1 : ℝ) : ℂ) := by dsimp [s₁, s₀]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hnorm1 : ‖(x : ℂ) ^ (-s₁ - 1)‖ ≤ a ^ (-(2 : ℝ)) := by
      rw [norm_ofReal_cpow_of_pos hx_pos]
      have hre : (-s₁ - 1).re = -(σ + 1) := by dsimp [s₁]; simp; ring
      rw [hre]
      calc x ^ (-(σ + 1)) ≤ x ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        _ ≤ a ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos ha_pos hx.1.le (by norm_num)
    have hterm1 : ‖(s₁ - s₀) * (x : ℂ) ^ (-s₁ - 1)‖ ≤ a ^ (-(2 : ℝ)) * (σ - 1) := by
      rw [norm_mul, hs1_sub_s0]
      nlinarith [mul_le_mul_of_nonneg_left hnorm1 (show 0 ≤ σ - 1 by linarith)]
    -- For the second term: x^(-s₁-1) - x^(-s₀-1) = x^(-s₀-1) * (x^(-(σ-1)) - 1)
    have hcpow_fac : (x : ℂ) ^ (-s₁ - 1) - (x : ℂ) ^ (-s₀ - 1) =
        (x : ℂ) ^ (-s₀ - 1) * (((x ^ (-(σ - 1)) - 1 : ℝ) : ℂ)) := by
      have hxC_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hexp : (-s₁ - 1 : ℂ) = (-s₀ - 1) + (-((σ - 1 : ℝ) : ℂ)) := by
        dsimp [s₁, s₀]; push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hxC_ne, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hx_pos.le]
      push_cast
      ring
    have hreal_diff : |x ^ (-(σ - 1)) - 1| ≤ Real.log b * (σ - 1) := by
      have hle1 : x ^ (-(σ - 1)) ≤ 1 := by
        calc x ^ (-(σ - 1)) ≤ x ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
          _ = 1 := Real.rpow_zero x
      rw [abs_of_nonpos (by linarith), neg_sub]
      -- 1 - exp(-(σ-1)*log x) <= (σ-1)*log x <= (σ-1)*log b
      have hexp_eq : x ^ (-(σ - 1)) = Real.exp (-(σ - 1) * Real.log x) := by
        rw [Real.rpow_def_of_pos hx_pos]
        congr 1
        ring
      rw [hexp_eq]
      have h1 : (-(σ - 1) * Real.log x) + 1 ≤ Real.exp (-(σ - 1) * Real.log x) :=
        Real.add_one_le_exp _
      have hlog_le : Real.log x ≤ Real.log b := Real.log_le_log hx_pos hx_le_b
      have hmul : (σ - 1) * Real.log x ≤ (σ - 1) * Real.log b :=
        mul_le_mul_of_nonneg_left hlog_le (by linarith)
      linarith
    have hnorm0 : ‖(x : ℂ) ^ (-s₀ - 1)‖ ≤ a ^ (-(2 : ℝ)) := by
      rw [norm_ofReal_cpow_of_pos hx_pos]
      have hre : (-s₀ - 1).re = -(2 : ℝ) := by dsimp [s₀]; norm_num
      rw [hre]
      exact Real.rpow_le_rpow_of_nonpos ha_pos hx.1.le (by norm_num)
    have hs0_norm : ‖s₀‖ ≤ 2 + |t| := by
      calc ‖s₀‖ = ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ := rfl
        _ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + |t| := by simp [Complex.norm_real]
        _ ≤ 2 + |t| := by linarith
    have hterm2 : ‖s₀ * ((x : ℂ) ^ (-s₁ - 1) - (x : ℂ) ^ (-s₀ - 1))‖ ≤
        (2 + |t|) * Real.log b * a ^ (-(2 : ℝ)) * (σ - 1) := by
      rw [hcpow_fac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖(x : ℂ) ^ (-s₀ - 1)‖ * |x ^ (-(σ - 1)) - 1| ≤
          a ^ (-(2 : ℝ)) * (Real.log b * (σ - 1)) :=
        mul_le_mul hnorm0 hreal_diff (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hs0_norm h1 (by positivity) (by positivity)
      linarith [show (2 + |t|) * (a ^ (-(2 : ℝ)) * (Real.log b * (σ - 1))) =
        (2 + |t|) * Real.log b * a ^ (-(2 : ℝ)) * (σ - 1) by ring]
    have htri := norm_add_le ((s₁ - s₀) * (x : ℂ) ^ (-s₁ - 1))
      (s₀ * ((x : ℂ) ^ (-s₁ - 1) - (x : ℂ) ^ (-s₀ - 1)))
    linarith [show (1 + (2 + |t|) * Real.log b) * a ^ (-(2 : ℝ)) * (σ - 1) =
      a ^ (-(2 : ℝ)) * (σ - 1) + (2 + |t|) * Real.log b * a ^ (-(2 : ℝ)) * (σ - 1) by ring]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hba : |b - a| = 1 := by dsimp [a, b]; norm_num
  rw [hba, mul_one] at hnorm_int
  exact hnorm_int

/-- Vertical-line Lipschitz continuity of Lchi3Complex at s = 1 + i*t:
    there exists M > 0 (depending only on t) such that for all sigma in [1, 2],
      ‖Lchi3Complex (sigma + i*t) - Lchi3Complex (1 + i*t)‖ <= M * (sigma - 1). -/
theorem exists_lipschitz_Lchi3Complex_vertical (t : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖Lchi3Complex ((σ : ℂ) + (t : ℂ) * Complex.I) -
        Lchi3Complex (1 + (t : ℂ) * Complex.I)‖ ≤ M * (σ - 1) := by
  -- Use log(n + 2) <= 8 * (n + 1)^(1/8) so (n + 1)^(3/4) * log(n + 2) * (n + 1)^(-2) <= 8 * (n + 1)^(-9/8)
  have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8)) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((9 : ℝ) / 8)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
  set S : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8)
  have hS_pos : 0 < S := by
    have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ ((9 : ℝ) / 8) := by norm_num
    have hle : 1 / (((0 : ℕ) : ℝ) + 1) ^ ((9 : ℝ) / 8) ≤ S :=
      hbase.le_tsum 0 (fun n _ => by positivity)
    linarith
  set M : ℝ := 50000 * (1 + 16 * (2 + |t|)) * S
  refine ⟨M, by positivity, fun σ hσ1 hσ2 => ?_⟩
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set s₀ : ℂ := 1 + (t : ℂ) * Complex.I
  have hs1 : Summable (Lchi3ComplexTerm s₁) :=
    summable_Lchi3ComplexTerm (by dsimp [s₁]; simp; linarith)
  have hs0 : Summable (Lchi3ComplexTerm s₀) :=
    summable_Lchi3ComplexTerm (by dsimp [s₀]; norm_num)
  have hsub : Lchi3Complex s₁ - Lchi3Complex s₀ =
      ∑' n : ℕ, (Lchi3ComplexTerm s₁ n - Lchi3ComplexTerm s₀ n) :=
    (hs1.tsum_sub hs0).symm
  rw [hsub]
  calc ‖∑' n : ℕ, (Lchi3ComplexTerm s₁ n - Lchi3ComplexTerm s₀ n)‖
      ≤ ∑' n : ℕ, ‖Lchi3ComplexTerm s₁ n - Lchi3ComplexTerm s₀ n‖ :=
        norm_tsum_le_tsum_norm (hs1.sub hs0).norm
    _ ≤ ∑' n : ℕ, (50000 * (1 + 16 * (2 + |t|)) * (σ - 1)) * (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8)) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (hs1.sub hs0).norm (hbase.mul_left _)
        unfold Lchi3ComplexTerm
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hA2 : |partialSumA (n + 1)| ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
          have hA := abs_partialSumA_le (n + 1)
          have h2le : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
          have hrpow1 := Real.rpow_le_rpow (by positivity) h2le (by positivity : (0 : ℝ) ≤ 3 / 4)
          have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
            calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          calc |partialSumA (n + 1)|
              ≤ 25000 * (((n + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 4) := hA
            _ ≤ 25000 * (2 * ((n : ℝ) + 1)) ^ ((3 : ℝ) / 4) := by linarith
            _ = 25000 * (2 : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
                rw [Real.mul_rpow (by positivity) (by positivity)]; ring
            _ ≤ 50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
                have : 0 ≤ ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
                nlinarith
        have hdiff := norm_cpow_diff_sub_le n t hσ1 hσ2
        -- log(n + 2) <= 16 * (n + 1)^(1/8)
        have hlog : Real.log ((n : ℝ) + 2) ≤ 16 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) := by
          have h2le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
          have hlog_le : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * ((n : ℝ) + 1)) :=
            Real.log_le_log (by positivity) h2le
          have hlog_pow : Real.log ((2 * ((n : ℝ) + 1)) ^ ((1 : ℝ) / 8)) ≤ (2 * ((n : ℝ) + 1)) ^ ((1 : ℝ) / 8) :=
            le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
          rw [Real.log_rpow (by positivity)] at hlog_pow
          have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          rw [Real.mul_rpow (by positivity) (by positivity)] at hlog_pow
          have : 0 ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) := by positivity
          nlinarith
        have h1_le_rpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) :=
          Real.one_le_rpow hge1 (by positivity)
        have hcoef : 1 + (2 + |t|) * Real.log ((n : ℝ) + 2) ≤
            (1 + 16 * (2 + |t|)) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) := by
          have h1 : (2 + |t|) * Real.log ((n : ℝ) + 2) ≤
              (2 + |t|) * (16 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          nlinarith
        have hexp : ((n : ℝ) + 1) ^ ((3 : ℝ) / 4) *
            (((n : ℝ) + 1) ^ ((1 : ℝ) / 8) * ((n : ℝ) + 1) ^ (-(2 : ℝ))) =
            1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
            show (3 : ℝ) / 4 + ((1 : ℝ) / 8 + -(2 : ℝ)) = -((9 : ℝ) / 8) by norm_num,
            Real.rpow_neg hpos.le, one_div]
        have hdiff2 : ‖(((n : ℂ) + 1) ^ (-s₁) - ((n : ℂ) + 2) ^ (-s₁)) -
            (((n : ℂ) + 1) ^ (-s₀) - ((n : ℂ) + 2) ^ (-s₀))‖ ≤
            (1 + 16 * (2 + |t|)) * (σ - 1) *
              (((n : ℝ) + 1) ^ ((1 : ℝ) / 8) * ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ ((n : ℝ) + 1) ^ (-(2 : ℝ)))
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ σ - 1 by linarith)
          linarith [show (1 + 16 * (2 + |t|)) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 8) *
              ((n : ℝ) + 1) ^ (-(2 : ℝ)) * (σ - 1) =
            (1 + 16 * (2 + |t|)) * (σ - 1) *
              (((n : ℝ) + 1) ^ ((1 : ℝ) / 8) * ((n : ℝ) + 1) ^ (-(2 : ℝ))) by ring]
        have hmul := mul_le_mul hA2 hdiff2 (norm_nonneg _) (by positivity)
        calc |partialSumA (n + 1)| *
              ‖(((n : ℂ) + 1) ^ (-s₁) - ((n : ℂ) + 2) ^ (-s₁)) -
                (((n : ℂ) + 1) ^ (-s₀) - ((n : ℂ) + 2) ^ (-s₀))‖
            ≤ (50000 * ((n : ℝ) + 1) ^ ((3 : ℝ) / 4)) *
                ((1 + 16 * (2 + |t|)) * (σ - 1) *
                  (((n : ℝ) + 1) ^ ((1 : ℝ) / 8) * ((n : ℝ) + 1) ^ (-(2 : ℝ)))) := hmul
          _ = (50000 * (1 + 16 * (2 + |t|)) * (σ - 1)) *
                (((n : ℝ) + 1) ^ ((3 : ℝ) / 4) *
                  (((n : ℝ) + 1) ^ ((1 : ℝ) / 8) * ((n : ℝ) + 1) ^ (-(2 : ℝ)))) := by ring
          _ = (50000 * (1 + 16 * (2 + |t|)) * (σ - 1)) *
                (1 / ((n : ℝ) + 1) ^ ((9 : ℝ) / 8)) := by rw [hexp]
    _ = (50000 * (1 + 16 * (2 + |t|)) * (σ - 1)) * S := tsum_mul_left
    _ = M * (σ - 1) := by dsimp [M]; ring

end HeathBrown2001
