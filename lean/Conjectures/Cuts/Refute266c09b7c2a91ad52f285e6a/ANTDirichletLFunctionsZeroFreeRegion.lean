import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.Order
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesEulerProduct
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesOperations
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTRiemannZetaFunctionalEquation
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTRiemannZetaPoleAndBounds
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsCharacters
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsCharacterSums
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsFunctionalEquation
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsZeroFreeRegionPart3

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions
section SiegelTheorem

private lemma isReal_mul_local {q : ℕ} {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) : IsReal (ψ₁ * ψ₂) := by
  intro x
  change (ψ₁ x * ψ₂ x).im = 0
  rw [Complex.mul_im, hr₁ x, hr₂ x, mul_zero, zero_mul, add_zero]

private noncomputable def realCharArith {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (ψ n).re, by simp⟩

private lemma realCharArith_isMultiplicative {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hr : IsReal ψ) : (realCharArith ψ).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [realCharArith]
  · intro m n _
    rcases eq_or_ne m 0 with rfl | hm
    · simp [realCharArith]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [realCharArith]
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
    simp only [realCharArith, ArithmeticFunction.coe_mk, hmn, hm, hn, ↓reduceIte,
      Nat.cast_mul, map_mul]
    rw [Complex.mul_re, hr (m : ZMod q), hr (n : ZMod q), mul_zero, sub_zero]

private lemma realCharArith_prime_pow {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hr : IsReal ψ) {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    realCharArith ψ (p ^ k) = (ψ p).re ^ k := by
  induction k with
  | zero => simp [realCharArith]
  | succ k ih =>
      have hpk1 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp
      have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp
      have ih' : (ψ ((p ^ k : ℕ) : ZMod q)).re = (ψ p).re ^ k := by
        simpa only [realCharArith, ArithmeticFunction.coe_mk, hpk, ↓reduceIte] using ih
      simp only [realCharArith, ArithmeticFunction.coe_mk, hpk1, ↓reduceIte]
      rw [pow_succ, Nat.cast_mul, map_mul, Complex.mul_re, hr ((p ^ k : ℕ) : ZMod q),
        hr (p : ZMod q), mul_zero, sub_zero, ih', ← pow_succ]

private lemma realCharArith_quad_val {q : ℕ} {ψ : DirichletCharacter ℂ q}
    (hr : IsReal ψ) (p : ℕ) :
    (ψ p).re = 0 ∨ (ψ p).re = 1 ∨ (ψ p).re = -1 := by
  have hsq : ψ ^ 2 = 1 := (isReal_iff_sq_eq_one ψ).mp hr
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq p with h | h | h
  · left; simpa using congrArg Complex.re h
  · right; left; simpa using congrArg Complex.re h
  · right; right; simpa using congrArg Complex.re h

private lemma arith_mul_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hik hp.pos]

private lemma geom_neg_one_sum_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i = if Even n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hn : Even n
      · have hodd : Odd (n + 1) := hn.add_one
        have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
        simp [hn, hnot, hodd.neg_one_pow]
      · have hev : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
        simp [hn, hev, hev.neg_one_pow]

private lemma geom_neg_one_sum_nonneg (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i := by
  rw [geom_neg_one_sum_eq]
  split_ifs <;> norm_num

private lemma mul_geom_neg_one_sum_nonneg (y : ℝ) (n : ℕ) :
    0 ≤ y ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i := by
  rw [geom_neg_one_sum_eq]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [mul_one, ← two_mul, pow_mul]
    exact pow_nonneg (sq_nonneg y) m
  · simp

private lemma geom_quad_sum_nonneg {y : ℝ} (hy : y = 0 ∨ y = 1 ∨ y = -1) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), y ^ i := by
  rcases hy with rfl | rfl | rfl
  · exact Finset.sum_nonneg fun i _ ↦ pow_nonneg le_rfl i
  · exact Finset.sum_nonneg fun i _ ↦ pow_nonneg zero_le_one i
  · exact geom_neg_one_sum_nonneg n

private noncomputable def fourFoldMulR {q : ℕ} (ψ₁ ψ₂ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℝ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₁) *
    (realCharArith ψ₂ * realCharArith (ψ₁ * ψ₂))

private lemma fourFoldMulR_isMultiplicative {q : ℕ} {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) :
    (fourFoldMulR ψ₁ ψ₂).IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      (realCharArith_isMultiplicative hr₁)).mul
    ((realCharArith_isMultiplicative hr₂).mul
      (realCharArith_isMultiplicative (isReal_mul_local hr₁ hr₂)))

private lemma fourFoldMulR_prime_pow_nonneg {q : ℕ} {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ fourFoldMulR ψ₁ ψ₂ (p ^ k) := by
  have hx := realCharArith_quad_val hr₁ p
  have hy := realCharArith_quad_val hr₂ p
  have hr₁₂ : IsReal (ψ₁ * ψ₂) := isReal_mul_local hr₁ hr₂
  have hprod_re : ((ψ₁ * ψ₂) p).re = (ψ₁ p).re * (ψ₂ p).re := by
    change (ψ₁ (p : ZMod q) * ψ₂ (p : ZMod q)).re = _
    rw [Complex.mul_re, hr₁ (p : ZMod q), hr₂ (p : ZMod q), mul_zero, sub_zero]
  have hz_pk : ∀ t : ℕ, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) = 1 :=
    fun t ↦ by
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        pow_ne_zero t hp.ne_zero, ↓reduceIte, Nat.cast_one]
  have h1_pk : ∀ t : ℕ, realCharArith ψ₁ (p ^ t) = (ψ₁ p).re ^ t :=
    fun t ↦ realCharArith_prime_pow hr₁ hp.ne_zero t
  have h2_pk : ∀ t : ℕ, realCharArith ψ₂ (p ^ t) = (ψ₂ p).re ^ t :=
    fun t ↦ realCharArith_prime_pow hr₂ hp.ne_zero t
  have h12_pk : ∀ t : ℕ, realCharArith (ψ₁ * ψ₂) (p ^ t) = ((ψ₁ p).re * (ψ₂ p).re) ^ t :=
    fun t ↦ by rw [realCharArith_prime_pow hr₁₂ hp.ne_zero t, hprod_re]
  rcases hx with hx0 | hx1 | hxm1
  · dsimp only [fourFoldMulR]
    rw [arith_mul_prime_pow _ _ hp k]
    have hA_eq : ∀ i : ℕ,
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₁) (p ^ i) = 1 := by
      intro i
      rw [arith_mul_prime_pow _ _ hp i]
      have hterm : ∀ t ∈ Finset.range (i + 1),
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) *
            realCharArith ψ₁ (p ^ (i - t)) = (0 : ℝ) ^ (i - t) := by
        intro t _
        rw [hz_pk t, h1_pk (i - t), hx0, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single i]
      · simp
      · intro t ht hti
        have hlt : 0 < i - t := by
          have := Finset.mem_range.mp ht
          omega
        exact zero_pow hlt.ne'
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_range.mpr (Nat.lt_succ_self i)))
    have hB_eq : ∀ j : ℕ,
        (realCharArith ψ₂ * realCharArith (ψ₁ * ψ₂)) (p ^ j) = (ψ₂ p).re ^ j := by
      intro j
      rw [arith_mul_prime_pow _ _ hp j]
      have hterm : ∀ b ∈ Finset.range (j + 1),
          realCharArith ψ₂ (p ^ b) * realCharArith (ψ₁ * ψ₂) (p ^ (j - b)) =
            (ψ₂ p).re ^ b * (0 : ℝ) ^ (j - b) := by
        intro b _
        rw [h2_pk b, h12_pk (j - b), hx0, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j]
      · simp
      · intro b hb hbj
        have hlt : 0 < j - b := by
          have := Finset.mem_range.mp hb
          omega
        simp [zero_pow hlt.ne']
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_range.mpr (Nat.lt_succ_self j)))
    have hsum_eq : ∑ i ∈ Finset.range (k + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₁) (p ^ i) *
          (realCharArith ψ₂ * realCharArith (ψ₁ * ψ₂)) (p ^ (k - i)) =
        ∑ i ∈ Finset.range (k + 1), (ψ₂ p).re ^ (k - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA_eq i, hB_eq (k - i), one_mul]
    rw [hsum_eq]
    have hrefl := Finset.sum_range_reflect (fun i ↦ (ψ₂ p).re ^ i) (k + 1)
    simp only [Nat.add_sub_cancel_right] at hrefl
    rw [hrefl]
    exact geom_quad_sum_nonneg hy k
  · have hcomm : fourFoldMulR ψ₁ ψ₂ =
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * realCharArith ψ₂) *
          (realCharArith ψ₁ * realCharArith (ψ₁ * ψ₂)) := by
      dsimp only [fourFoldMulR]
      ring
    rw [hcomm, arith_mul_prime_pow _ _ hp k]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ ?_
    · rw [arith_mul_prime_pow _ _ hp i]
      have hterm : ∀ t ∈ Finset.range (i + 1),
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) *
            realCharArith ψ₂ (p ^ (i - t)) = (ψ₂ p).re ^ (i - t) := by
        intro t _
        rw [hz_pk t, h2_pk (i - t), one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect (fun t ↦ (ψ₂ p).re ^ t) (i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact geom_quad_sum_nonneg hy i
    · rw [arith_mul_prime_pow _ _ hp (k - i)]
      have hterm : ∀ b ∈ Finset.range (k - i + 1),
          realCharArith ψ₁ (p ^ b) * realCharArith (ψ₁ * ψ₂) (p ^ (k - i - b)) =
            (ψ₂ p).re ^ (k - i - b) := by
        intro b _
        rw [h1_pk b, h12_pk (k - i - b), hx1, one_pow, one_mul, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect (fun b ↦ (ψ₂ p).re ^ b) (k - i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact geom_quad_sum_nonneg hy (k - i)
  · dsimp only [fourFoldMulR]
    rw [arith_mul_prime_pow _ _ hp k]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ ?_
    · rw [arith_mul_prime_pow _ _ hp i]
      have hterm : ∀ t ∈ Finset.range (i + 1),
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ t) *
            realCharArith ψ₁ (p ^ (i - t)) = (-1 : ℝ) ^ (i - t) := by
        intro t _
        rw [hz_pk t, h1_pk (i - t), hxm1, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect (fun t ↦ (-1 : ℝ) ^ t) (i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact geom_neg_one_sum_nonneg i
    · rw [arith_mul_prime_pow _ _ hp (k - i)]
      have hterm : ∀ b ∈ Finset.range (k - i + 1),
          realCharArith ψ₂ (p ^ b) * realCharArith (ψ₁ * ψ₂) (p ^ (k - i - b)) =
            (ψ₂ p).re ^ (k - i) * (-1 : ℝ) ^ (k - i - b) := by
        intro b hb
        have hble : b ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [h2_pk b, h12_pk (k - i - b), hxm1, mul_pow, ← mul_assoc, mul_comm ((ψ₂ p).re ^ b),
          mul_assoc, ← pow_add, show b + (k - i - b) = k - i by omega, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hrefl := Finset.sum_range_reflect (fun b ↦ (-1 : ℝ) ^ b) (k - i + 1)
      simp only [Nat.add_sub_cancel_right] at hrefl
      rw [hrefl]
      exact mul_geom_neg_one_sum_nonneg (ψ₂ p).re (k - i)

private lemma fourFoldMulR_nonneg {q : ℕ} {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (n : ℕ) :
    0 ≤ fourFoldMulR ψ₁ ψ₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (fourFoldMulR ψ₁ ψ₂)
    (fourFoldMulR_isMultiplicative hr₁ hr₂) hn, Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_nonneg fun p hp ↦
    fourFoldMulR_prime_pow_nonneg hr₁ hr₂ (Nat.prime_of_mem_primeFactors hp) _

private noncomputable def fourFoldMulC {q : ℕ} (ψ₁ ψ₂ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  fun n ↦ (fourFoldMulR ψ₁ ψ₂ n : ℂ)

private lemma fourFoldMulC_nonneg_real {q : ℕ} {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) (n : ℕ) :
    0 ≤ (fourFoldMulC ψ₁ ψ₂ n).re ∧ (fourFoldMulC ψ₁ ψ₂ n).im = 0 :=
  ⟨by simpa [fourFoldMulC] using fourFoldMulR_nonneg hr₁ hr₂ n, by simp [fourFoldMulC]⟩

private lemma fourFoldMulC_one {q : ℕ} {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) :
    fourFoldMulC ψ₁ ψ₂ 1 = 1 := by
  simp [fourFoldMulC, (fourFoldMulR_isMultiplicative hr₁ hr₂).map_one]

private lemma toC_mul_eq (f g : ArithmeticFunction ℝ) :
    (fun n ↦ ((f * g) n : ℂ)) = LSeries.convolution (fun n ↦ (f n : ℂ)) (fun n ↦ (g n : ℂ)) := by
  ext n
  simp [ArithmeticFunction.mul_apply, LSeries.convolution_def]

private lemma LSeriesSummable_toC_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) n : ℂ)) s := by
  refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mpr (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn, ↓reduceIte,
    Nat.cast_one, Complex.ofReal_one]

private lemma LSeriesSummable_toC_realCharArith {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (realCharArith ψ n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  by_cases hn : n = 0
  · simp [realCharArith, hn]
  · simp only [realCharArith, ArithmeticFunction.coe_mk, hn, ↓reduceIte, Complex.norm_real,
      Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_char_le_one ψ (n : ZMod q))

private lemma fourFoldMulC_summable {q : ℕ} (ψ₁ ψ₂ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fourFoldMulC ψ₁ ψ₂) s := by
  unfold fourFoldMulC fourFoldMulR
  rw [toC_mul_eq, toC_mul_eq, toC_mul_eq]
  exact ((LSeriesSummable_toC_zeta hs).convolution (LSeriesSummable_toC_realCharArith ψ₁ hs)).convolution
    ((LSeriesSummable_toC_realCharArith ψ₂ hs).convolution
      (LSeriesSummable_toC_realCharArith (ψ₁ * ψ₂) hs))

private lemma fourFoldMulC_abscissa {q : ℕ} (ψ₁ ψ₂ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv (fourFoldMulC ψ₁ ψ₂) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    fourFoldMulC_summable ψ₁ ψ₂ (by simpa using hy)

private lemma fourFoldMulC_LSeries_eq {q : ℕ} [NeZero q] {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s *
      (DirichletCharacter.LFunction ψ₁ s * DirichletCharacter.LFunction ψ₂ s *
        DirichletCharacter.LFunction (ψ₁ * ψ₂) s) =
      LSeries (fourFoldMulC ψ₁ ψ₂) s := by
  have hr₁₂ : IsReal (ψ₁ * ψ₂) := isReal_mul_local hr₁ hr₂
  have hz_eq : LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) n : ℂ)) s =
      riemannZeta s := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_congr (fun {n} hn ↦ by
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn, ↓reduceIte,
        Nat.cast_one, Complex.ofReal_one]) s
  have hchar_eq : ∀ (ψ : DirichletCharacter ℂ q), IsReal ψ →
      LSeries (fun n ↦ (realCharArith ψ n : ℂ)) s = DirichletCharacter.LFunction ψ s := by
    intro ψ hrψ
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
    refine LSeries_congr (fun {n} hn ↦ ?_) s
    simp only [realCharArith, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
    exact Complex.ext rfl (hrψ (n : ZMod q)).symm
  have hs0 := LSeriesSummable_toC_zeta hs
  have hs1 := LSeriesSummable_toC_realCharArith ψ₁ hs
  have hs2 := LSeriesSummable_toC_realCharArith ψ₂ hs
  have hs12 := LSeriesSummable_toC_realCharArith (ψ₁ * ψ₂) hs
  unfold fourFoldMulC fourFoldMulR
  rw [toC_mul_eq, toC_mul_eq, toC_mul_eq,
    LSeries_convolution' (hs0.convolution hs1) (hs2.convolution hs12),
    LSeries_convolution' hs0 hs1, LSeries_convolution' hs2 hs12,
    hz_eq, hchar_eq ψ₁ hr₁, hchar_eq ψ₂ hr₂, hchar_eq (ψ₁ * ψ₂) hr₁₂]
  ring

theorem exists_estermann_order_real_character_product :
    ∃ E : ℝ, 0<E ∧ ∀ {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q},
      IsReal χ → IsReal ψ → χ ≠ 1 → ψ ≠ 1 → χ*ψ ≠ 1 →
      ∀ {β : ℝ}, 3/4 ≤ β → β < 1 → DirichletCharacter.LFunction ψ (β:ℂ) = 0 →
      ∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ Real.log (12*(E*(1000*(q:ℝ)^2)^3+1))/Real.log (6/5)+2 ∧
      (1/2:ℝ) ≤ (DirichletCharacter.LFunction χ 1*DirichletCharacter.LFunction ψ 1*
        DirichletCharacter.LFunction (χ*ψ) 1).re * ((2-β)^N / (1-β)) := by
  obtain ⟨E,hE,hest⟩ := replayedZeroFreeRegionEstermann_taylor_half_lower_bound
  refine ⟨E,hE,fun {q} _ {χ ψ} hrχ hrψ hχ hψ hprod {β} hβ hβ' hz => ?_⟩
  let F := fun z => DirichletCharacter.LFunction χ z*DirichletCharacter.LFunction ψ z*
    DirichletCharacter.LFunction (χ*ψ) z
  have hF : Differentiable ℂ F := ((DirichletCharacter.differentiable_LFunction hχ).mul
    (DirichletCharacter.differentiable_LFunction hψ)).mul (DirichletCharacter.differentiable_LFunction hprod)
  let B := (1000*(q:ℝ)^2)^3
  have hball (z : ℂ) (hz : z ∈ Metric.closedBall (2:ℂ) (3/2:ℝ)) : ‖F z‖ ≤ B := by
    dsimp only [F,B]; rw [norm_mul,norm_mul]
    convert mul_le_mul (mul_le_mul (replayedZeroFreeRegionPage_LFunction_ball_bound hχ z hz) (replayedZeroFreeRegionPage_LFunction_ball_bound hψ z hz)
      (norm_nonneg _) (by positivity)) (replayedZeroFreeRegionPage_LFunction_ball_bound hprod z hz) (norm_nonneg _) (by positivity) using 1 <;> ring
  have hzero : (riemannZeta (β:ℂ)*F (β:ℂ)).re ≤ 0 := by simp [F,hz]
  exact hest F (fourFoldMulC χ ψ) B (by dsimp [B]; positivity) hF hball
    (fourFoldMulC_nonneg_real hrχ hrψ) (fourFoldMulC_one hrχ hrψ) (fourFoldMulC_abscissa χ ψ)
    (fun _ hs => fourFoldMulC_LSeries_eq hrχ hrψ hs) hβ hβ' hzero

private lemma harmonic_sum_le_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Finset.Icc 1 q, (m : ℝ)⁻¹ ≤ 1 + Real.log (q : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hexp := Real.add_one_le_exp (-((k + 1 : ℕ) : ℝ)⁻¹)
        have hratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -((k + 1 : ℕ) : ℝ)⁻¹ + 1 := by
          push_cast
          field_simp [hk1_pos.ne']
          ring
        rw [← hratio] at hexp
        have hlog := Real.log_le_log (div_pos hk_pos (by exact_mod_cast hk1_pos)) hexp
        rw [Real.log_div hk_pos.ne' (by positivity), Real.log_exp] at hlog
        linarith
      linarith

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) :
    ∀ {t : Finset ℕ}, p ∣ ∏ r ∈ t, r → ∃ r ∈ t, p ∣ r := by
  intro t
  induction t using Finset.induction_on with
  | empty =>
      simp [hp.not_dvd_one]
  | insert a s has ih =>
      rw [Finset.prod_insert has]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨r, hr, hpr⟩ := ih hs
        exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩

private lemma prod_primeFactors_one_add_inv_le (q : ℕ) (hq : 1 ≤ q) :
    ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) ≤ 1 + Real.log (q : ℝ) := by
  rw [Finset.prod_one_add]
  let g : Finset ℕ → ℕ := fun t ↦ ∏ p ∈ t, p
  have hval : ∀ t ∈ q.primeFactors.powerset, ∏ p ∈ t, (p : ℝ)⁻¹ = ((g t : ℕ) : ℝ)⁻¹ := by
    intro t _
    rw [Finset.prod_inv_distrib, Nat.cast_prod]
  have hmem : ∀ t ∈ q.primeFactors.powerset, g t ∈ Finset.Icc 1 q := by
    intro t ht
    have hsub : t ⊆ q.primeFactors := Finset.mem_powerset.mp ht
    have hdvd_pf : g t ∣ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hdvd : g t ∣ q := hdvd_pf.trans (Nat.prod_primeFactors_dvd q)
    have hpos : 0 < q := hq
    have hg_pos : 0 < g t := Nat.pos_of_dvd_of_pos hdvd hpos
    exact Finset.mem_Icc.mpr ⟨hg_pos, Nat.le_of_dvd hpos hdvd⟩
  have hinj : Set.InjOn g (q.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hs₁ := Finset.mem_powerset.mp ht₁
    have hs₂ := Finset.mem_powerset.mp ht₂
    ext p
    constructor
    · intro hp₁
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hs₁ hp₁)
      have hdvd : p ∣ g t₂ := by rw [← heq]; exact Finset.dvd_prod_of_mem _ hp₁
      obtain ⟨r, hr₂, hpr⟩ := prime_dvd_finset_prod hp hdvd
      have hr : r.Prime := Nat.prime_of_mem_primeFactors (hs₂ hr₂)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hr).mp hpr]
    · intro hp₂
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hs₂ hp₂)
      have hdvd : p ∣ g t₁ := by rw [heq]; exact Finset.dvd_prod_of_mem _ hp₂
      obtain ⟨r, hr₁, hpr⟩ := prime_dvd_finset_prod hp hdvd
      have hr : r.Prime := Nat.prime_of_mem_primeFactors (hs₁ hr₁)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hr).mp hpr]
  calc
    ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, (p : ℝ)⁻¹
      = ∑ t ∈ q.primeFactors.powerset, ((g t : ℕ) : ℝ)⁻¹ := Finset.sum_congr rfl hval
    _ = ∑ m ∈ q.primeFactors.powerset.image g, (m : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ)⁻¹)
          (fun t₁ ht₁ t₂ ht₂ h ↦ hinj ht₁ ht₂ h)).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 q, (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmem) (fun _ _ _ ↦ by positivity)
    _ ≤ 1 + Real.log (q : ℝ) := harmonic_sum_le_one_add_log q hq

private lemma telescoping_inv_diff (q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Finset.Ico 2 (q + 1), (((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹) = 1 - (q : ℝ)⁻¹ := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih]
      push_cast
      ring

private lemma prod_primeFactors_one_add_sq_inv_le (q : ℕ) (hq : 1 ≤ q) :
    ∏ p ∈ q.primeFactors, (1 + ((p : ℝ) ^ 2 - 1)⁻¹) ≤ Real.exp 1 := by
  have h1 : ∏ p ∈ q.primeFactors, (1 + ((p : ℝ) ^ 2 - 1)⁻¹) ≤
      ∏ p ∈ q.primeFactors, Real.exp (((p : ℝ) ^ 2 - 1)⁻¹) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    · linarith [Real.add_one_le_exp (((p : ℝ) ^ 2 - 1)⁻¹)]
  rw [← Real.exp_sum] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hterm : ∀ p ∈ q.primeFactors, ((p : ℝ) ^ 2 - 1)⁻¹ ≤ ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hmul : ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ = ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [hmul]
    exact inv_anti₀ (by nlinarith) (by nlinarith)
  have hsub : q.primeFactors ⊆ Finset.Ico 2 (q + 1) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_Ico.mpr ⟨hp_pr.two_le, Nat.lt_succ_of_le (Nat.le_of_dvd hq hdvd)⟩
  have hnonneg : ∀ m ∈ Finset.Ico 2 (q + 1), (0 : ℝ) ≤ ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have : (m : ℝ) - 1 ≤ m := by linarith
    exact sub_nonneg.mpr (inv_anti₀ (by linarith) this)
  have htel := telescoping_inv_diff q hq
  calc
    ∑ p ∈ q.primeFactors, ((p : ℝ) ^ 2 - 1)⁻¹
      ≤ ∑ p ∈ q.primeFactors, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Ico 2 (q + 1), (((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ ↦ hnonneg m hm)
    _ = 1 - (q : ℝ)⁻¹ := htel
    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (q : ℝ)⁻¹ by positivity]

private lemma euler_factor_prod_lower_bound {q : ℕ} (hq : 1 ≤ q) :
    1 / (Real.exp 1 * (1 + Real.log (q : ℝ))) ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hfac_pos : ∀ p ∈ q.primeFactors, 0 < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ (by norm_num) hp2).trans_eq (by norm_num)
    linarith
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_pos hfac_pos
  have hinv_eq : ∀ p ∈ q.primeFactors,
      (1 - (p : ℝ)⁻¹)⁻¹ = (1 + (p : ℝ)⁻¹) * (1 + ((p : ℝ) ^ 2 - 1)⁻¹) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h1p : 1 - (p : ℝ)⁻¹ ≠ 0 := (hfac_pos p hp).ne'
    field_simp [hp0, hp1, hp2_ne, h1p]
    ring
  have hinv_bd : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ ≤
      Real.exp 1 * (1 + Real.log (q : ℝ)) := by
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl hinv_eq, Finset.prod_mul_distrib]
    calc
      (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) *
          (∏ p ∈ q.primeFactors, (1 + ((p : ℝ) ^ 2 - 1)⁻¹))
        ≤ (1 + Real.log (q : ℝ)) * Real.exp 1 :=
          mul_le_mul (prod_primeFactors_one_add_inv_le q hq)
            (prod_primeFactors_one_add_sq_inv_le q hq)
            (Finset.prod_nonneg fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              have : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
              positivity)
            (by positivity)
      _ = Real.exp 1 * (1 + Real.log (q : ℝ)) := by ring
  rw [one_div]
  have hinv2 := inv_anti₀ (inv_pos.mpr hprod_pos) hinv_bd
  rwa [inv_inv] at hinv2

private lemma log_add_two_le_rpow {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) :
    Real.log ((q : ℝ) + 2) ≤ (2 / r) * (q : ℝ) ^ r := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hle : (q : ℝ) + 2 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hlog_sq : Real.log ((q : ℝ) + 2) ≤ 2 * Real.log (q : ℝ) := by
    calc
      Real.log ((q : ℝ) + 2) ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow]; ring
  have hlog_rpow : r * Real.log (q : ℝ) ≤ (q : ℝ) ^ r := by
    rw [← Real.log_rpow hq_pos]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos r)]
  have hlog_q : Real.log (q : ℝ) ≤ (1 / r) * (q : ℝ) ^ r := by
    calc
      Real.log (q : ℝ) = (1 / r) * (r * Real.log (q : ℝ)) := by field_simp [hr.ne']
      _ ≤ (1 / r) * (q : ℝ) ^ r := mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
  calc
    Real.log ((q : ℝ) + 2) ≤ 2 * Real.log (q : ℝ) := hlog_sq
    _ ≤ 2 * ((1 / r) * (q : ℝ) ^ r) := mul_le_mul_of_nonneg_left hlog_q (by norm_num)
    _ = (2 / r) * (q : ℝ) ^ r := by ring

private lemma log_mul_add_two_le_rpow {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    {r : ℝ} (hr : 0 < r) :
    Real.log ((q₁ : ℝ) * q₂ + 2) ≤ (Real.log ((q₂ : ℝ) + 2) + 1 / r) * (q₁ : ℝ) ^ r := by
  have hq₁_pos : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_pos : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hq₁_ge1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast (by omega : 1 ≤ q₁)
  have hmul : (q₁ : ℝ) * q₂ + 2 ≤ (q₁ : ℝ) * ((q₂ : ℝ) + 2) := by
    have : (2 : ℝ) ≤ 2 * (q₁ : ℝ) := by linarith
    nlinarith
  have hlog_rpow : Real.log (q₁ : ℝ) ≤ (1 / r) * (q₁ : ℝ) ^ r := by
    have h0 : r * Real.log (q₁ : ℝ) ≤ (q₁ : ℝ) ^ r := by
      rw [← Real.log_rpow hq₁_pos]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq₁_pos r)]
    calc
      Real.log (q₁ : ℝ) = (1 / r) * (r * Real.log (q₁ : ℝ)) := by field_simp [hr.ne']
      _ ≤ (1 / r) * (q₁ : ℝ) ^ r := mul_le_mul_of_nonneg_left h0 (by positivity)
  have hpow_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) ^ r := Real.one_le_rpow hq₁_ge1 hr.le
  calc
    Real.log ((q₁ : ℝ) * q₂ + 2) ≤ Real.log ((q₁ : ℝ) * ((q₂ : ℝ) + 2)) :=
        Real.log_le_log (by positivity) hmul
    _ = Real.log (q₁ : ℝ) + Real.log ((q₂ : ℝ) + 2) :=
        Real.log_mul hq₁_pos.ne' (by positivity)
    _ ≤ (1 / r) * (q₁ : ℝ) ^ r + Real.log ((q₂ : ℝ) + 2) * (q₁ : ℝ) ^ r := by
        refine add_le_add hlog_rpow ?_
        have hln : 0 ≤ Real.log ((q₂ : ℝ) + 2) := Real.log_nonneg (by linarith)
        exact le_mul_of_one_le_right hln hpow_ge1
    _ = (Real.log ((q₂ : ℝ) + 2) + 1 / r) * (q₁ : ℝ) ^ r := by ring

private lemma changeLevel_euler_factor_norm_le {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) :
    ‖∏ p ∈ (q₁ * q₂).primeFactors, (1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ)))‖ ≤
      (2 : ℝ) ^ q₂.primeFactors.card := by
  rw [norm_prod]
  let f : ℕ → ℝ := fun p ↦ if p ∈ q₂.primeFactors then 2 else 1
  have hle : ∀ p ∈ (q₁ * q₂).primeFactors,
      ‖1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ f p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp1 : p ∣ q₁
    · have hnu : ¬ IsUnit (p : ZMod q₁) := by
        rw [ZMod.isUnit_iff_coprime]
        exact hp_pr.dvd_iff_not_coprime.mp hp1
      rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero, norm_one]
      dsimp only [f]
      split_ifs <;> norm_num
    · have hpq12 : p ∣ q₁ * q₂ := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ∣ q₂ := (hp_pr.dvd_mul.mp hpq12).resolve_left hp1
      have hp2_mem : p ∈ q₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp2, NeZero.ne q₂⟩
      have hpinv : ‖(p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
        rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
        have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_pr.one_le
        exact inv_le_one_of_one_le₀ hp_ge1
      have hbd : ‖1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 2 := by
        calc
          ‖1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖ := norm_sub_le _ _
          _ = 1 + ‖χ₁ p‖ * ‖(p : ℂ) ^ (-(1 : ℂ))‖ := by rw [norm_one, norm_mul]
          _ ≤ 1 + 1 * 1 := add_le_add le_rfl (mul_le_mul (norm_char_le_one χ₁ _) hpinv
              (norm_nonneg _) zero_le_one)
          _ = 2 := by norm_num
      simpa only [f, hp2_mem, ↓reduceIte] using hbd
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (q₁ * q₂).primeFactors
    (fun p ↦ p ∈ q₂.primeFactors) f).symm
  have hnot : ∏ p ∈ (q₁ * q₂).primeFactors with p ∉ q₂.primeFactors, f p = 1 :=
    Finset.prod_eq_one fun p hp ↦ by simp only [f, (Finset.mem_filter.mp hp).2, ↓reduceIte]
  have hyes : ∏ p ∈ (q₁ * q₂).primeFactors with p ∈ q₂.primeFactors, f p =
      (2 : ℝ) ^ ((q₁ * q₂).primeFactors.filter (· ∈ q₂.primeFactors)).card := by
    have h2 : ∏ p ∈ (q₁ * q₂).primeFactors with p ∈ q₂.primeFactors, f p =
        ∏ _p ∈ (q₁ * q₂).primeFactors with _ ∈ q₂.primeFactors, (2 : ℝ) :=
      Finset.prod_congr rfl fun p hp ↦ by simp only [f, (Finset.mem_filter.mp hp).2, ↓reduceIte]
    rw [h2, Finset.prod_const]
  have hcard : ((q₁ * q₂).primeFactors.filter (· ∈ q₂.primeFactors)).card ≤ q₂.primeFactors.card :=
    Finset.card_le_card fun p hp ↦ (Finset.mem_filter.mp hp).2
  calc
    ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₁ p * (p : ℂ) ^ (-(1 : ℂ))‖
      ≤ ∏ p ∈ (q₁ * q₂).primeFactors, f p := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hle
    _ = (2 : ℝ) ^ ((q₁ * q₂).primeFactors.filter (· ∈ q₂.primeFactors)).card * 1 := by
        rw [hsplit, hnot, hyes]
    _ = (2 : ℝ) ^ ((q₁ * q₂).primeFactors.filter (· ∈ q₂.primeFactors)).card := mul_one _
    _ ≤ (2 : ℝ) ^ q₂.primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard

private lemma siegel_distinct_zero_case_bound {ε : ℝ} (hε : 0 < ε)
    {q₂ : ℕ} [NeZero q₂] (hq₂ : 2 ≤ q₂) {χ₂ : DirichletCharacter ℂ q₂}
    (hp₂ : χ₂.IsPrimitive) (hr₂ : IsReal χ₂) (hχ₂ : χ₂ ≠ 1)
    {β₂ : ℝ} (hβ₂_lo : 3 / 4 ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hβ₂_zero : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) :
    let ε₁ : ℝ := min ε (1 / 4)
    let δ₁ : ℝ := min (1 / 4) (ε₁ * Real.log (6 / 5) / 16)
    1 - δ₁ ≤ β₂ →
    ∃ C > 0, ∀ {q₁ : ℕ} [NeZero q₁], 2 ≤ q₁ → ∀ {χ₁ : DirichletCharacter ℂ q₁},
      χ₁.IsPrimitive → IsReal χ₁ → χ₁ ≠ 1 →
      (⟨q₁, χ₁⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ ⟨q₂, χ₂⟩ →
      C * (q₁ : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ₁ 1).re := by
  intro ε₁ δ₁ hβ₂_ge
  obtain ⟨C_E, hC_E, hhalf⟩ := replayedZeroFreeRegionEstermann_taylor_half_lower_bound
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hlog65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have h1β₂_pos : 0 < 1 - β₂ := by linarith
  let B₀ : ℝ := (1000 : ℝ) ^ 3 * (q₂ : ℝ) ^ 6
  have hB₀_pos : 0 < B₀ := by positivity
  let K₂ : ℝ := 12 * (C_E * B₀ + 1)
  have hK₂_ge : 12 ≤ K₂ := by dsimp only [K₂]; nlinarith
  let M₂ : ℝ := Real.log K₂ / Real.log (6 / 5) + 2
  have hM₂_pos : 0 < M₂ := by
    have : 0 < Real.log K₂ := Real.log_pos (by linarith)
    positivity
  let C_log : ℝ := 2 * (Real.log ((q₂ : ℝ) + 2) + 4 / ε₁)
  have hC_log_pos : 0 < C_log := by
    have : 0 ≤ Real.log ((q₂ : ℝ) + 2) := Real.log_nonneg (by linarith [show (2 : ℝ) ≤ q₂ by exact_mod_cast hq₂])
    positivity
  let C_big : ℝ := (2 : ℝ) ^ q₂.primeFactors.card * C_log ^ 2 * Real.exp (M₂ * δ₁) / (1 - β₂)
  have hC_big_pos : 0 < C_big := by positivity
  refine ⟨1 / (2 * C_big), by positivity, fun {q₁} _ hq₁ {χ₁} hp₁ hr₁ hχ₁ hneq ↦ ?_⟩
  let q : ℕ := q₁ * q₂
  have : NeZero q := inferInstance
  let ψ₁ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁
  let ψ₂ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
  obtain ⟨hψ₁, hψ₂, hψ₁₂⟩ := changeLevel_ne_one_of_distinct_primitive hp₁ hp₂ hr₁ hχ₁ hχ₂ hneq
  have hrψ₁ : IsReal ψ₁ := changeLevel_isReal (dvd_mul_right q₁ q₂) hr₁
  have hrψ₂ : IsReal ψ₂ := changeLevel_isReal (dvd_mul_left q₂ q₁) hr₂
  let F : ℂ → ℂ := fun s ↦ DirichletCharacter.LFunction ψ₁ s *
    DirichletCharacter.LFunction ψ₂ s * DirichletCharacter.LFunction (ψ₁ * ψ₂) s
  have hF_diff : Differentiable ℂ F :=
    ((DirichletCharacter.differentiable_LFunction hψ₁).mul
      (DirichletCharacter.differentiable_LFunction hψ₂)).mul
      (DirichletCharacter.differentiable_LFunction hψ₁₂)
  have hF_ball : ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ), ‖F z‖ ≤ B₀ * (q₁ : ℝ) ^ 6 := by
    intro z hz
    have h1 := replayedZeroFreeRegionPage_LFunction_ball_bound hψ₁ z hz
    have h2 := replayedZeroFreeRegionPage_LFunction_ball_bound hψ₂ z hz
    have h12 := replayedZeroFreeRegionPage_LFunction_ball_bound hψ₁₂ z hz
    dsimp only [F]
    rw [norm_mul, norm_mul]
    have hprod := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h12
      (norm_nonneg _) (by positivity)
    have heq : (1000 * (q : ℝ) ^ 2) * (1000 * (q : ℝ) ^ 2) * (1000 * (q : ℝ) ^ 2) =
        B₀ * (q₁ : ℝ) ^ 6 := by
      dsimp only [B₀, q]
      push_cast
      ring
    exact hprod.trans_eq heq
  have hF_zero : (riemannZeta (β₂ : ℂ) * F (β₂ : ℂ)).re ≤ 0 := by
    have hψ₂_zero : DirichletCharacter.LFunction ψ₂ (β₂ : ℂ) = 0 := by
      dsimp only [ψ₂]
      rw [LFunction_changeLevel_eq (dvd_mul_left q₂ q₁) χ₂ (Or.inl hχ₂), hβ₂_zero, zero_mul]
    have hFz : F (β₂ : ℂ) = 0 := by dsimp only [F]; rw [hψ₂_zero, mul_zero, zero_mul]
    rw [hFz, mul_zero, Complex.zero_re]
  obtain ⟨N, _, hN_le, hhalf_bd⟩ := hhalf F (fourFoldMulC ψ₁ ψ₂) (B₀ * (q₁ : ℝ) ^ 6)
    (by positivity) hF_diff hF_ball (fourFoldMulC_nonneg_real hrψ₁ hrψ₂)
    (fourFoldMulC_one hrψ₁ hrψ₂) (fourFoldMulC_abscissa ψ₁ ψ₂)
    (fun s hs ↦ fourFoldMulC_LSeries_eq hrψ₁ hrψ₂ hs) hβ₂_lo hβ₂_lt hF_zero
  have hq₁_ge2 : (2 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hq₁_ge1 : (1 : ℝ) ≤ q₁ := by linarith
  have hN_bound : (N : ℝ) ≤ M₂ + (6 / Real.log (6 / 5)) * Real.log (q₁ : ℝ) := by
    have h1_le : (1 : ℝ) ≤ (q₁ : ℝ) ^ 6 := by exact one_le_pow₀ hq₁_ge1
    have harg : 12 * (C_E * (B₀ * (q₁ : ℝ) ^ 6) + 1) ≤ K₂ * (q₁ : ℝ) ^ 6 := by
      dsimp only [K₂]
      nlinarith
    have hlog_arg : Real.log (12 * (C_E * (B₀ * (q₁ : ℝ) ^ 6) + 1)) ≤
        Real.log K₂ + 6 * Real.log (q₁ : ℝ) := by
      calc
        Real.log (12 * (C_E * (B₀ * (q₁ : ℝ) ^ 6) + 1))
          ≤ Real.log (K₂ * (q₁ : ℝ) ^ 6) := Real.log_le_log (by positivity) harg
        _ = Real.log K₂ + Real.log ((q₁ : ℝ) ^ 6) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log K₂ + 6 * Real.log (q₁ : ℝ) := by rw [Real.log_pow]; ring
    calc
      (N : ℝ) ≤ Real.log (12 * (C_E * (B₀ * (q₁ : ℝ) ^ 6) + 1)) / Real.log (6 / 5) + 2 := hN_le
      _ ≤ (Real.log K₂ + 6 * Real.log (q₁ : ℝ)) / Real.log (6 / 5) + 2 := by
          gcongr
      _ = M₂ + (6 / Real.log (6 / 5)) * Real.log (q₁ : ℝ) := by dsimp only [M₂]; ring
  have hpow_bd : (2 - β₂) ^ N ≤ Real.exp (M₂ * δ₁) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁) := by
    have hadd : 2 - β₂ ≤ Real.exp δ₁ := by
      have : 2 - β₂ ≤ Real.exp (1 - β₂) := by linarith [Real.add_one_le_exp (1 - β₂)]
      exact this.trans (Real.exp_le_exp.mpr (by linarith))
    have hexp_mul : (N : ℝ) * δ₁ ≤ M₂ * δ₁ + (6 * δ₁ / Real.log (6 / 5)) * Real.log (q₁ : ℝ) := by
      calc
        (N : ℝ) * δ₁ ≤ (M₂ + (6 / Real.log (6 / 5)) * Real.log (q₁ : ℝ)) * δ₁ :=
            mul_le_mul_of_nonneg_right hN_bound hδ₁_pos.le
        _ = M₂ * δ₁ + (6 * δ₁ / Real.log (6 / 5)) * Real.log (q₁ : ℝ) := by ring
    have hcoeff_exp : 6 * δ₁ / Real.log (6 / 5) ≤ (3 / 8 : ℝ) * ε₁ := by
      have hδ₁_le : δ₁ ≤ ε₁ * Real.log (6 / 5) / 16 := min_le_right _ _
      calc
        6 * δ₁ / Real.log (6 / 5) ≤ 6 * (ε₁ * Real.log (6 / 5) / 16) / Real.log (6 / 5) := by
            gcongr
        _ = (3 / 8 : ℝ) * ε₁ := by field_simp [hlog65.ne']; ring
    calc
      (2 - β₂) ^ N ≤ (Real.exp δ₁) ^ N := pow_le_pow_left₀ (by linarith) hadd N
      _ = Real.exp ((N : ℝ) * δ₁) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (M₂ * δ₁ + (6 * δ₁ / Real.log (6 / 5)) * Real.log (q₁ : ℝ)) :=
          Real.exp_le_exp.mpr hexp_mul
      _ = Real.exp (M₂ * δ₁) * Real.exp ((6 * δ₁ / Real.log (6 / 5)) * Real.log (q₁ : ℝ)) :=
          Real.exp_add _ _
      _ = Real.exp (M₂ * δ₁) * (q₁ : ℝ) ^ (6 * δ₁ / Real.log (6 / 5)) := by
          rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < q₁), mul_comm (Real.log (q₁ : ℝ))]
      _ ≤ Real.exp (M₂ * δ₁) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq₁_ge1 hcoeff_exp)
            (Real.exp_pos _).le
  have hL1_pos : 0 < (DirichletCharacter.LFunction χ₁ 1).re := LFunction_one_pos_of_isReal hχ₁ hr₁
  have hL1_norm : ‖DirichletCharacter.LFunction χ₁ 1‖ = (DirichletCharacter.LFunction χ₁ 1).re := by
    have him : (DirichletCharacter.LFunction χ₁ 1).im = 0 := LFunction_real_im_zero hχ₁ hr₁ 1
    have hre_eq : DirichletCharacter.LFunction χ₁ 1 = ((DirichletCharacter.LFunction χ₁ 1).re : ℂ) :=
      Complex.ext rfl him
    rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le, Complex.ofReal_re]
  have hψ₁_bd : ‖DirichletCharacter.LFunction ψ₁ 1‖ ≤
      (DirichletCharacter.LFunction χ₁ 1).re * (2 : ℝ) ^ q₂.primeFactors.card := by
    dsimp only [ψ₁]
    rw [LFunction_changeLevel_eq (dvd_mul_right q₁ q₂) χ₁ (Or.inl hχ₁), norm_mul, hL1_norm]
    exact mul_le_mul_of_nonneg_left (changeLevel_euler_factor_norm_le χ₁) hL1_pos.le
  have hψ₂_bd : ‖DirichletCharacter.LFunction ψ₂ 1‖ ≤ C_log * (q₁ : ℝ) ^ (ε₁ / 4) := by
    have hlog_bd := log_mul_add_two_le_rpow hq₁ hq₂ (by positivity : 0 < ε₁ / 4)
    have heq_r : 2 * (Real.log ((q₂ : ℝ) + 2) + 1 / (ε₁ / 4)) = C_log := by
      dsimp only [C_log]
      ring
    calc
      ‖DirichletCharacter.LFunction ψ₂ 1‖ ≤ 2 * Real.log ((q : ℝ) + 2) :=
          norm_LFunction_one_le hψ₂
      _ ≤ 2 * ((Real.log ((q₂ : ℝ) + 2) + 1 / (ε₁ / 4)) * (q₁ : ℝ) ^ (ε₁ / 4)) := by
          dsimp only [q]; push_cast; exact mul_le_mul_of_nonneg_left hlog_bd (by norm_num)
      _ = C_log * (q₁ : ℝ) ^ (ε₁ / 4) := by rw [← mul_assoc, heq_r]
  have hψ₁₂_bd : ‖DirichletCharacter.LFunction (ψ₁ * ψ₂) 1‖ ≤ C_log * (q₁ : ℝ) ^ (ε₁ / 4) := by
    have hlog_bd := log_mul_add_two_le_rpow hq₁ hq₂ (by positivity : 0 < ε₁ / 4)
    have heq_r : 2 * (Real.log ((q₂ : ℝ) + 2) + 1 / (ε₁ / 4)) = C_log := by
      dsimp only [C_log]
      ring
    calc
      ‖DirichletCharacter.LFunction (ψ₁ * ψ₂) 1‖ ≤ 2 * Real.log ((q : ℝ) + 2) :=
          norm_LFunction_one_le hψ₁₂
      _ ≤ 2 * ((Real.log ((q₂ : ℝ) + 2) + 1 / (ε₁ / 4)) * (q₁ : ℝ) ^ (ε₁ / 4)) := by
          dsimp only [q]; push_cast; exact mul_le_mul_of_nonneg_left hlog_bd (by norm_num)
      _ = C_log * (q₁ : ℝ) ^ (ε₁ / 4) := by rw [← mul_assoc, heq_r]
  have hF1_bd : (F 1).re ≤ (DirichletCharacter.LFunction χ₁ 1).re *
      ((2 : ℝ) ^ q₂.primeFactors.card * C_log ^ 2) * (q₁ : ℝ) ^ (ε₁ / 2) := by
    have hre : (F 1).re ≤ ‖F 1‖ := Complex.re_le_norm (F 1)
    have hnormF : ‖F 1‖ = ‖DirichletCharacter.LFunction ψ₁ 1‖ *
        ‖DirichletCharacter.LFunction ψ₂ 1‖ * ‖DirichletCharacter.LFunction (ψ₁ * ψ₂) 1‖ := by
      dsimp only [F]
      rw [norm_mul, norm_mul]
    have hpow_add : (q₁ : ℝ) ^ (ε₁ / 4) * (q₁ : ℝ) ^ (ε₁ / 4) = (q₁ : ℝ) ^ (ε₁ / 2) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc
      (F 1).re ≤ ‖F 1‖ := hre
      _ = ‖DirichletCharacter.LFunction ψ₁ 1‖ * ‖DirichletCharacter.LFunction ψ₂ 1‖ *
          ‖DirichletCharacter.LFunction (ψ₁ * ψ₂) 1‖ := hnormF
      _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re * (2 : ℝ) ^ q₂.primeFactors.card) *
          (C_log * (q₁ : ℝ) ^ (ε₁ / 4)) * (C_log * (q₁ : ℝ) ^ (ε₁ / 4)) :=
          mul_le_mul (mul_le_mul hψ₁_bd hψ₂_bd (norm_nonneg _) (by positivity))
            hψ₁₂_bd (norm_nonneg _) (by positivity)
      _ = (DirichletCharacter.LFunction χ₁ 1).re *
          ((2 : ℝ) ^ q₂.primeFactors.card * C_log ^ 2) *
          ((q₁ : ℝ) ^ (ε₁ / 4) * (q₁ : ℝ) ^ (ε₁ / 4)) := by ring
      _ = (DirichletCharacter.LFunction χ₁ 1).re *
          ((2 : ℝ) ^ q₂.primeFactors.card * C_log ^ 2) * (q₁ : ℝ) ^ (ε₁ / 2) := by rw [hpow_add]
  have hmain_bd : 1 / 2 ≤ (DirichletCharacter.LFunction χ₁ 1).re * C_big * (q₁ : ℝ) ^ ε := by
    have hpow_comb : (q₁ : ℝ) ^ (ε₁ / 2) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁) ≤ (q₁ : ℝ) ^ ε := by
      rw [← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hq₁_ge1 ?_
      have : ε₁ ≤ ε := min_le_left _ _
      linarith
    have hF1_nn : 0 ≤ (DirichletCharacter.LFunction χ₁ 1).re *
        ((2 : ℝ) ^ q₂.primeFactors.card * C_log ^ 2) * (q₁ : ℝ) ^ (ε₁ / 2) := by positivity
    have hpow_div : (2 - β₂) ^ N / (1 - β₂) ≤
        (Real.exp (M₂ * δ₁) / (1 - β₂)) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁) := by
      calc
        (2 - β₂) ^ N / (1 - β₂) ≤ (Real.exp (M₂ * δ₁) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁)) / (1 - β₂) :=
            div_le_div_of_nonneg_right hpow_bd h1β₂_pos.le
        _ = (Real.exp (M₂ * δ₁) / (1 - β₂)) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁) := by ring
    have hF1_re_nn : 0 ≤ (F 1).re := by
      by_contra hneg
      push Not at hneg
      have hnonpos : (F 1).re * ((2 - β₂) ^ N / (1 - β₂)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (div_nonneg (pow_nonneg (by linarith) _) h1β₂_pos.le)
      linarith
    calc
      1 / 2 ≤ (F 1).re * ((2 - β₂) ^ N / (1 - β₂)) := hhalf_bd
      _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re *
            ((2 : ℝ) ^ q₂.primeFactors.card * C_log ^ 2) * (q₁ : ℝ) ^ (ε₁ / 2)) *
          ((Real.exp (M₂ * δ₁) / (1 - β₂)) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁)) :=
          mul_le_mul hF1_bd hpow_div (div_nonneg (pow_nonneg (by linarith) _) h1β₂_pos.le) hF1_nn
      _ = (DirichletCharacter.LFunction χ₁ 1).re * C_big *
          ((q₁ : ℝ) ^ (ε₁ / 2) * (q₁ : ℝ) ^ ((3 / 8 : ℝ) * ε₁)) := by
          dsimp only [C_big]
          ring
      _ ≤ (DirichletCharacter.LFunction χ₁ 1).re * C_big * (q₁ : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
  have hq_pow_pos : 0 < (q₁ : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  rw [Real.rpow_neg (by linarith)]
  calc
    1 / (2 * C_big) * ((q₁ : ℝ) ^ ε)⁻¹ = (1 / 2) / (C_big * (q₁ : ℝ) ^ ε) := by
        field_simp [hC_big_pos.ne', hq_pow_pos.ne']
    _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re * C_big * (q₁ : ℝ) ^ ε) / (C_big * (q₁ : ℝ) ^ ε) :=
        div_le_div_of_nonneg_right hmain_bd (by positivity)
    _ = (DirichletCharacter.LFunction χ₁ 1).re := by
        have hne : C_big * (q₁ : ℝ) ^ ε ≠ 0 := by positivity
        field_simp [hne]

theorem siegel_theorem_primitive (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → IsReal χ → χ ≠ 1 →
      C * (q : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ 1).re := by
  obtain ⟨c_P, hc_P, hnozero⟩ := page_theorem_of_no_zero
  let ε₁ : ℝ := min ε (1 / 4)
  let δ₁ : ℝ := min (1 / 4) (ε₁ * Real.log (6 / 5) / 16)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hlog65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_le : δ₁ ≤ 1 / 4 := min_le_left _ _
  by_cases hEx : ∃ (q₂ : ℕ) (_ : NeZero q₂), 2 ≤ q₂ ∧
      ∃ χ₂ : DirichletCharacter ℂ q₂, χ₂.IsPrimitive ∧ IsReal χ₂ ∧ χ₂ ≠ 1 ∧
        ∃ β₂ ∈ Set.Icc (1 - δ₁) 1, DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0
  · obtain ⟨q₂, hnz₂, hq₂, χ₂, hp₂, hr₂, hχ₂, β₂, hβ₂_mem, hβ₂_zero⟩ := hEx
    have hβ₂_lo : 3 / 4 ≤ β₂ := by linarith [hβ₂_mem.1]
    have hβ₂_lt : β₂ < 1 := by
      rcases eq_or_lt_of_le hβ₂_mem.2 with rfl | hlt
      · exact False.elim (LFunction_ne_zero_on_re_one χ₂ (by norm_num) (Or.inl hχ₂) hβ₂_zero)
      · exact hlt
    obtain ⟨C_diff, hC_diff_pos, hdiff⟩ := siegel_distinct_zero_case_bound hε hq₂ hp₂ hr₂ hχ₂
      hβ₂_lo hβ₂_lt hβ₂_zero hβ₂_mem.1
    have hL2_pos : 0 < (DirichletCharacter.LFunction χ₂ 1).re := LFunction_one_pos_of_isReal hχ₂ hr₂
    let C_eq : ℝ := (DirichletCharacter.LFunction χ₂ 1).re * (q₂ : ℝ) ^ ε
    have hC_eq_pos : 0 < C_eq := by positivity
    refine ⟨min C_diff C_eq, lt_min hC_diff_pos hC_eq_pos, fun {q₁} _ hq₁ {χ₁} hp₁ hr₁ hχ₁ ↦ ?_⟩
    by_cases hsame : (⟨q₁, χ₁⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = ⟨q₂, χ₂⟩
    · have hq_eq : q₁ = q₂ := congrArg Sigma.fst hsame
      subst hq_eq
      have hχ_eq : χ₁ = χ₂ := eq_of_heq (Sigma.ext_iff.mp hsame).2
      subst hχ_eq
      calc
        min C_diff C_eq * (q₁ : ℝ) ^ (-ε) ≤ C_eq * (q₁ : ℝ) ^ (-ε) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (DirichletCharacter.LFunction χ₁ 1).re * ((q₁ : ℝ) ^ ε * (q₁ : ℝ) ^ (-ε)) := by
            dsimp only [C_eq]; ring
        _ = (DirichletCharacter.LFunction χ₁ 1).re := by
            rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < q₁)), add_neg_cancel,
              Real.rpow_zero, mul_one]
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (hdiff hq₁ hp₁ hr₁ hχ₁ hsame)
  · let C₁ : ℝ := c_P * min δ₁ 1 * (ε / 2)
    have hC₁_pos : 0 < C₁ := by positivity
    refine ⟨C₁, hC₁_pos, fun {q} _ hq {χ} hp hr hχ ↦ ?_⟩
    have hL_ge1 : 1 ≤ Real.log ((q : ℝ) + 2) := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hexp : Real.exp 1 ≤ (q : ℝ) + 2 := Real.exp_one_lt_d9.le.trans (by linarith)
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
    have hno : ∀ σ ∈ Set.Icc (1 - δ₁ / Real.log ((q : ℝ) + 2)) 1,
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
      intro σ hσ hσ_zero
      have hdiv : δ₁ / Real.log ((q : ℝ) + 2) ≤ δ₁ := div_le_self hδ₁_pos.le hL_ge1
      have hmem : σ ∈ Set.Icc (1 - δ₁) 1 := ⟨by linarith [hσ.1], hσ.2⟩
      exact hEx ⟨q, inferInstance, hq, χ, hp, hr, hχ, σ, hmem, hσ_zero⟩
    have hpage := hnozero hq hχ hr δ₁ hδ₁_pos hno
    have hlog_bd := log_add_two_le_rpow hq hε
    have hlog_pos : 0 < Real.log ((q : ℝ) + 2) := by linarith
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    calc
      C₁ * (q : ℝ) ^ (-ε) = c_P * min δ₁ 1 / ((2 / ε) * (q : ℝ) ^ ε) := by
          rw [Real.rpow_neg hq_pos.le]
          dsimp only [C₁]
          field_simp [hε.ne']
      _ ≤ c_P * min δ₁ 1 / Real.log ((q : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_bd
      _ ≤ (DirichletCharacter.LFunction χ 1).re := hpage

theorem siegel_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      IsReal χ → χ ≠ 1 →
      C * (q : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ 1).re := by
  obtain ⟨C₀, hC₀_pos, hsieg⟩ := siegel_theorem_primitive (ε / 2) (by positivity)
  let C_log : ℝ := Real.exp 1 * (1 + 4 / ε)
  have hC_log_pos : 0 < C_log := by positivity
  refine ⟨C₀ / C_log, by positivity, fun {q} _ hq {χ} hr hχ ↦ ?_⟩
  let d : ℕ := χ.conductor
  have hd : d ∣ q := χ.conductor_dvd_level
  have : NeZero d := ⟨fun h ↦ NeZero.ne q (by simpa [h] using hd)⟩
  let χs : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hχ_eq : χ = DirichletCharacter.changeLevel hd χs :=
    (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
  have hχs_prim : χs.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hχs_ne : χs ≠ 1 := fun h ↦ hχ (by rw [hχ_eq, h, map_one])
  have hds_ge3 : 3 ≤ d := three_le_conductor_of_ne_one hχ
  have hds_ge2 : 2 ≤ d := by omega
  have hχs_real : IsReal χs := by
    rw [isReal_iff_sq_eq_one]
    apply DirichletCharacter.changeLevel_injective hd
    rw [map_pow, ← hχ_eq, (isReal_iff_sq_eq_one χ).mp hr, map_one]
  have hsieg_d : C₀ * (d : ℝ) ^ (-(ε / 2)) ≤ (DirichletCharacter.LFunction χs 1).re :=
    hsieg hds_ge2 hχs_prim hχs_real hχs_ne
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_le_q : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hd
  have hpow_dq : (q : ℝ) ^ (-(ε / 2)) ≤ (d : ℝ) ^ (-(ε / 2)) := by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_neg hd_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos _)
      (Real.rpow_le_rpow hd_pos.le hd_le_q (by positivity))
  have hsieg_q : C₀ * (q : ℝ) ^ (-(ε / 2)) ≤ (DirichletCharacter.LFunction χs 1).re :=
    (mul_le_mul_of_nonneg_left hpow_dq hC₀_pos.le).trans hsieg_d
  have hL_fac : DirichletCharacter.LFunction χ 1 = DirichletCharacter.LFunction χs 1 *
      ∏ p ∈ q.primeFactors, (1 - χs p * (p : ℂ) ^ (-(1 : ℂ))) := by
    conv_lhs => rw [hχ_eq]
    exact LFunction_changeLevel_eq hd χs (Or.inl hχs_ne)
  let fac : ℕ → ℝ := fun p ↦ 1 - (χs p).re * (p : ℝ)⁻¹
  have hfac_prod_eq : ∏ p ∈ q.primeFactors, (1 - χs p * (p : ℂ) ^ (-(1 : ℂ))) =
      ((∏ p ∈ q.primeFactors, fac p : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Complex.cpow_neg_one]
    apply Complex.ext
    · simp [fac, Complex.mul_re, hχs_real (p : ZMod d)]
    · simp [Complex.mul_im, hχs_real (p : ZMod d)]
  have hre_eq : (DirichletCharacter.LFunction χ 1).re =
      (DirichletCharacter.LFunction χs 1).re * ∏ p ∈ q.primeFactors, fac p := by
    rw [hL_fac, hfac_prod_eq, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hfac_ge : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ q.primeFactors, fac p := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · have hχ_re : (χs p).re ≤ 1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans
        (norm_char_le_one χs (p : ZMod d)))).2
      have hpinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      dsimp only [fac]
      nlinarith
  have heuler := euler_factor_prod_lower_bound (by omega : 1 ≤ q)
  have hlog_bd : Real.exp 1 * (1 + Real.log (q : ℝ)) ≤ C_log * (q : ℝ) ^ (ε / 2) := by
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (ε / 2) := Real.one_le_rpow hq_ge1 (by positivity)
    have hlog_rpow : Real.log (q : ℝ) ≤ (2 / ε) * (q : ℝ) ^ (ε / 2) := by
      have h0 : (ε / 2) * Real.log (q : ℝ) ≤ (q : ℝ) ^ (ε / 2) := by
        rw [← Real.log_rpow hq_pos]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos (ε / 2))]
      calc
        Real.log (q : ℝ) = (2 / ε) * ((ε / 2) * Real.log (q : ℝ)) := by field_simp [hε.ne']
        _ ≤ (2 / ε) * (q : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left h0 (by positivity)
    have hsum_bd : 1 + Real.log (q : ℝ) ≤ (1 + 4 / ε) * (q : ℝ) ^ (ε / 2) := by
      calc
        1 + Real.log (q : ℝ) ≤ 1 * (q : ℝ) ^ (ε / 2) + (2 / ε) * (q : ℝ) ^ (ε / 2) := add_le_add (by simpa using hpow_ge1) hlog_rpow
        _ ≤ (1 + 4 / ε) * (q : ℝ) ^ (ε / 2) := by
            rw [← add_mul]
            have h24 : 2 / ε ≤ 4 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
            refine mul_le_mul_of_nonneg_right (by linarith only [h24])
              (by positivity)
    dsimp only [C_log]
    calc
      Real.exp 1 * (1 + Real.log (q : ℝ)) ≤ Real.exp 1 * ((1 + 4 / ε) * (q : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos 1).le
      _ = Real.exp 1 * (1 + 4 / ε) * (q : ℝ) ^ (ε / 2) := by ring
  have heuler2 : (1 / C_log) * (q : ℝ) ^ (-(ε / 2)) ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq_pow_pos : 0 < (q : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hq_pos (ε / 2)
    have hlog_pos : 0 < Real.exp 1 * (1 + Real.log (q : ℝ)) := by
      have hln : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      exact mul_pos (Real.exp_pos 1) (by linarith)
    calc
      (1 / C_log) * (q : ℝ) ^ (-(ε / 2)) = 1 / (C_log * (q : ℝ) ^ (ε / 2)) := by
          rw [Real.rpow_neg hq_pos.le]
          field_simp [hC_log_pos.ne', hq_pow_pos.ne']
      _ ≤ 1 / (Real.exp 1 * (1 + Real.log (q : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one hlog_pos hlog_bd
      _ ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := heuler
  have heuler_fac : (1 / C_log) * (q : ℝ) ^ (-(ε / 2)) ≤ ∏ p ∈ q.primeFactors, fac p :=
    heuler2.trans hfac_ge
  have hprod_ge : (C₀ / C_log) * (q : ℝ) ^ (-ε) =
      (C₀ * (q : ℝ) ^ (-(ε / 2))) * ((1 / C_log) * (q : ℝ) ^ (-(ε / 2))) := by
    have hpow_eq : (q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2)) = (q : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hq_pos]
      ring_nf
    calc
      (C₀ / C_log) * (q : ℝ) ^ (-ε) = (C₀ * (1 / C_log)) * ((q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2))) := by
          rw [hpow_eq]; ring
      _ = (C₀ * (q : ℝ) ^ (-(ε / 2))) * ((1 / C_log) * (q : ℝ) ^ (-(ε / 2))) := by ring
  rw [hre_eq, hprod_ge]
  exact mul_le_mul hsieg_q heuler_fac (by positivity) (LFunction_one_pos_of_isReal hχs_ne hχs_real).le

theorem siegel_zero_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ c > 0, ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      IsReal χ → χ ≠ 1 → ∀ β : ℝ,
      DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      β ≤ 1 - c * (q : ℝ) ^ (-ε) := by
  obtain ⟨C_S, hC_S, hsieg⟩ := siegel_theorem (ε / 3) (by positivity)
  obtain ⟨C_d, hC_d, hderiv⟩ := norm_deriv_LFunction_near_one_le
  let K_sq : ℝ := (6 / ε) ^ 2
  have hK_sq_pos : 0 < K_sq := by positivity
  let c : ℝ := min (1 / (4 * (6 / ε))) (C_S / (C_d * K_sq))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun {q} _ hq {χ} hr hχ β hzero ↦ ?_⟩
  have hβ_lt : β < 1 := by
    by_contra hge
    push Not at hge
    exact LFunction_ne_zero_on_re_one χ (by simpa using hge) (Or.inl hχ) hzero
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog_ge1 : 1 ≤ Real.log ((q : ℝ) + 2) := by
    have hexp : Real.exp 1 ≤ (q : ℝ) + 2 := Real.exp_one_lt_d9.le.trans (by linarith)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hlog_pos : 0 < Real.log ((q : ℝ) + 2) := by linarith
  have hlog_rpow := log_add_two_le_rpow hq (by positivity : 0 < ε / 3)
  by_cases hnear : β < 1 - 1 / (4 * Real.log ((q : ℝ) + 2))
  · have hlog_le : Real.log ((q : ℝ) + 2) ≤ (6 / ε) * (q : ℝ) ^ ε := by
      have hle : (q : ℝ) ^ (ε / 3) ≤ (q : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have heq : 2 / (ε / 3) = 6 / ε := by ring
      rw [heq] at hlog_rpow
      exact hlog_rpow.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have hdiv_ge : c * (q : ℝ) ^ (-ε) ≤ 1 / (4 * Real.log ((q : ℝ) + 2)) := by
      rw [Real.rpow_neg hq_pos.le]
      calc
        c * ((q : ℝ) ^ ε)⁻¹ ≤ (1 / (4 * (6 / ε))) * ((q : ℝ) ^ ε)⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 / (4 * ((6 / ε) * (q : ℝ) ^ ε)) := by ring
        _ ≤ 1 / (4 * Real.log ((q : ℝ) + 2)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
    linarith
  · push Not at hnear
    let g : ℝ → ℂ := fun t ↦ DirichletCharacter.LFunction χ (t : ℂ)
    have hg_diff : ∀ t : ℝ, HasDerivAt g (deriv (DirichletCharacter.LFunction χ) (t : ℂ)) t :=
      fun t ↦ (DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt.comp_ofReal
    have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hg_diff t).differentiableAt)
      (fun t ht ↦ by rw [(hg_diff t).deriv]; exact hderiv hq hχ t ht.1 ht.2)
      ⟨hnear, hβ_lt.le⟩ ⟨by linarith [show 0 < 1 / (4 * Real.log ((q : ℝ) + 2)) by positivity], le_rfl⟩
    have hL1_pos : 0 < (DirichletCharacter.LFunction χ 1).re := LFunction_one_pos_of_isReal hχ hr
    have hL1_norm : ‖g 1 - g β‖ = (DirichletCharacter.LFunction χ 1).re := by
      dsimp only [g]
      rw [hzero, sub_zero]
      have him : (DirichletCharacter.LFunction χ 1).im = 0 := LFunction_real_im_zero hχ hr 1
      have h1 : DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ) =
          ((DirichletCharacter.LFunction χ 1).re : ℂ) := by
        rw [Complex.ofReal_one]
        exact Complex.ext rfl him
      rw [h1, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le]
    rw [hL1_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hβ_lt.le)] at hmvt
    have hsieg_bd := hsieg hq hr hχ
    have hlog_sq_bd : (Real.log ((q : ℝ) + 2)) ^ 2 ≤ K_sq * (q : ℝ) ^ (2 * ε / 3) := by
      have heq_e : (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) = (q : ℝ) ^ (2 * ε / 3) := by
        rw [← Real.rpow_add hq_pos]
        ring_nf
      calc
        (Real.log ((q : ℝ) + 2)) ^ 2 ≤ ((6 / ε) * (q : ℝ) ^ (ε / 3)) ^ 2 := by
            have hle : Real.log ((q : ℝ) + 2) ≤ (6 / ε) * (q : ℝ) ^ (ε / 3) :=
              hlog_rpow.trans_eq (by ring)
            exact pow_le_pow_left₀ hlog_pos.le hle 2
        _ = K_sq * ((q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3)) := by dsimp only [K_sq]; ring
        _ = K_sq * (q : ℝ) ^ (2 * ε / 3) := by rw [heq_e]
    have hmain : C_S * (q : ℝ) ^ (-(ε / 3)) ≤ C_d * K_sq * (q : ℝ) ^ (2 * ε / 3) * (1 - β) := by
      calc
        C_S * (q : ℝ) ^ (-(ε / 3)) ≤ (DirichletCharacter.LFunction χ 1).re := hsieg_bd
        _ ≤ C_d * (Real.log ((q : ℝ) + 2)) ^ 2 * (1 - β) := hmvt
        _ ≤ C_d * (K_sq * (q : ℝ) ^ (2 * ε / 3)) * (1 - β) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq_bd hC_d.le)
              (sub_nonneg.mpr hβ_lt.le)
        _ = C_d * K_sq * (q : ℝ) ^ (2 * ε / 3) * (1 - β) := by ring
    have h1β_ge : c * (q : ℝ) ^ (-ε) ≤ 1 - β := by
      have hden_pos : 0 < C_d * K_sq * (q : ℝ) ^ (2 * ε / 3) := by positivity
      calc
        c * (q : ℝ) ^ (-ε) ≤ (C_S / (C_d * K_sq)) * (q : ℝ) ^ (-ε) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (C_S * (q : ℝ) ^ (-(ε / 3))) / (C_d * K_sq * (q : ℝ) ^ (2 * ε / 3)) := by
            rw [Real.rpow_neg hq_pos.le, Real.rpow_neg hq_pos.le]
            have hadd_e : (q : ℝ) ^ ε = (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (2 * ε / 3) := by
              rw [← Real.rpow_add hq_pos]; ring_nf
            rw [hadd_e]
            field_simp [hC_d.ne', hK_sq_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
        _ ≤ (C_d * K_sq * (q : ℝ) ^ (2 * ε / 3) * (1 - β)) / (C_d * K_sq * (q : ℝ) ^ (2 * ε / 3)) :=
            div_le_div_of_nonneg_right hmain hden_pos.le
        _ = 1 - β := by field_simp [hden_pos.ne']
    linarith

end SiegelTheorem
