import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max
namespace ExplicitAngularProof


/-!
The finite Goldbach Selberg sieve and smooth-number Euler product bounds below are adapted
from OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
The modules are combined for verification with the pinned toolchain. The cutoff and denominator estimates are derived here.
-/

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergOptimal

namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace Problem337.SelbergOptimal

/-- Complementation turns a sum over multiples among divisors into a divisor sum. -/
theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

/-- Inverse of the upper divisor-sum transform, expressed through ordinary
Möbius inversion after complementing divisors. -/
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

/-- The positive finite normalizing sum of the optimal Selberg weights. -/
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)

/-- The diagonal coordinates attaining the constrained minimum. -/
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

/-- Selberg weights obtained by upper Möbius inversion. -/
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

/-- The diagonalized main term at the optimal weights is exactly the
reciprocal of the finite Selberg normalizer. -/
theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

/-- The Selberg upper-bound sieve with its main term optimized. -/
theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

/-- No optimal weight lies above the chosen truncation. -/
theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

/-- Upper Möbius inversion does not increase the crude full-divisor
absolute-mass bound. This estimate is independent of squarefreeness. -/
theorem abs_upperInverse_le (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    |upperInverse P y d| ≤ ∑ e ∈ P.divisors, |y e| := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b))]
  calc
    _ ≤ ∑ e ∈ (P / d).divisors, |(μ ((P / d) / e) : ℝ) * y (P / e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (P / d).divisors, |y (P / e)| := by
      apply Finset.sum_le_sum
      intro e he
      have hmu : |(μ ((P / d) / e) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (P / d) / e)
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hmu (abs_nonneg (y (P / e)))
    _ ≤ ∑ e ∈ P.divisors, |y (P / e)| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd hd), hP⟩
      · intro e he hnot
        exact abs_nonneg _
    _ = _ := Nat.sum_div_divisors P (fun e => |y e|)

/-- The optimal diagonal coordinates have total absolute mass one. -/
theorem sum_abs_optimalDiagonal (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalDiagonal s z d|) = 1 := by
  have hG := normalizer_pos s hz
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hg := s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)
      have hmu : |(μ d : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs
      · rw [abs_div, abs_mul, hmu, abs_of_pos hg, abs_of_pos hG, one_mul]
      · simp
    _ = 1 := div_self hG.ne'

/-- A coefficient bound adequate for polynomial-error applications of the sieve. -/
theorem abs_optimalWeight_le (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) :
    |optimalWeight s z d| ≤ (s.nu d)⁻¹ := by
  rw [optimalWeight, ite_eq_left hd, abs_div, abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := abs_upperInverse_le s.prodPrimes d s.prodPrimes_ne_zero hd
    (optimalDiagonal s z)
  rw [sum_abs_optimalDiagonal s hz] at h
  simpa only [one_div] using div_le_div_of_nonneg_right h
    (s.nu_pos_of_dvd_prodPrimes hd).le

/-- The upper inverse in the more usual sum-over-multiples form. -/
theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl

/-- Divisor multiples are parametrized by the complementary quotient. -/
theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt

/-- The two Möbius signs from upper inversion collapse on squarefree divisors. -/
theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]

/-- The truncated normalizer on complementary divisors. -/
def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0

/-- Explicit classical formula for the optimal coefficient. In particular,
the sign is the Möbius sign and the remaining factors are nonnegative. -/
theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergWeightBound

namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

/-- Summation over the divisors of a coprime product has no multiplicities. -/
theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)

/-- The complementary divisor of a squarefree integer is coprime to it. -/
theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree

/-- Split the finite Selberg normalizer at a divisor of the sieving product. -/
theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]

theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h

/-- The positive numerator of an optimal Selberg weight is a subsum of the
normalizer, after splitting into complementary divisor coordinates. -/
theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity

/-- The same bound in the quotient-cutoff form used in the explicit weights. -/
theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd

/-- The normalized explicit optimal-weight expression has absolute value at
most one. This bound is independent of the local sieve dimension. -/
theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd

end Problem337.SelbergOptimal

end

end OAI

open Finset
namespace AngularExclusion

/-- Expand the actual Selberg square on a weighted finite sample. -/
theorem divisorSquare {A : Type*} [Fintype A] (D : Finset ℕ) (coeff : ℕ → ℝ)
    (k : A → ℕ) (w : A → ℝ) :
    (∑ x, w x * (∑ d ∈ D, if d ∣ k x then coeff d else 0)^2) =
    ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
      (∑ x, if Nat.lcm d e ∣ k x then w x else 0) := by
  classical
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro x _
  by_cases hd : d ∣ k x <;> by_cases he : e ∣ k x <;>
    simp [Nat.lcm_dvd_iff, hd, he]
  ring

/-- A uniform error for the actual lcm divisibility counts costs at most |D|² E. -/
theorem divisorSquareUpper {A : Type*} [Fintype A] (D : Finset ℕ) (coeff : ℕ → ℝ)
    (k : A → ℕ) (w : A → ℝ) (X E : ℝ) (g : ℕ → ℝ)
    (hcoeff : ∀ d ∈ D, |coeff d| ≤ 1)
    (hrem : ∀ d ∈ D, ∀ e ∈ D,
      |(∑ x, if Nat.lcm d e ∣ k x then w x else 0) - X * g (Nat.lcm d e)| ≤ E) :
    (∑ x, w x * (∑ d ∈ D, if d ∣ k x then coeff d else 0)^2) ≤
    X * (∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * g (Nat.lcm d e)) + (D.card : ℝ)^2 * E := by
  classical
  rw [divisorSquare]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (X * (coeff d * coeff e * g (Nat.lcm d e)) + E) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      have hab : |coeff d * coeff e| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (hcoeff d hd) (hcoeff e he) (abs_nonneg _) zero_le_one
      have ht := mul_le_mul hab (hrem d hd e he) (abs_nonneg _) zero_le_one
      rw [← abs_mul, one_mul] at ht
      have h := (le_abs_self _).trans ht
      linarith only [h]
    _ = _ := by simp_rw [sum_add_distrib, ← mul_sum]; simp; ring


/-- Every prime complement above the cutoff receives square weight exactly one. -/
theorem siftLargePrimeComplements {A : Type*} [Fintype A] (D : Finset ℕ) (z : ℕ)
    (coeff : ℕ → ℝ) (k : A → ℕ) (w : A → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h1 : 1 ∈ D) (hc : coeff 1 = 1) (hz : ∀ d ∈ D, d ≤ z) :
    (∑ x, if (k x).Prime ∧ z < k x then w x else 0) ≤
      ∑ x, w x * (∑ d ∈ D, if d ∣ k x then coeff d else 0)^2 := by
  apply sum_le_sum
  intro x _
  split_ifs with hk
  · have hs : (∑ d ∈ D, if d ∣ k x then coeff d else 0) = 1 := by
      rw [sum_eq_single_of_mem 1 h1]
      · simp [hc]
      · intro d hd hd1
        apply if_neg
        intro h
        have hd' := ((Nat.dvd_prime hk.1).mp h).resolve_left hd1
        exact (not_lt_of_ge (hz d hd)) (hd' ▸ hk.2)
    simp [hs]
  · exact mul_nonneg (hw x) (sq_nonneg _)

end AngularExclusion

open Finset ArithmeticFunction OAI.Problem337.SelbergOptimal
namespace AngularExclusion
noncomputable section

def sievePrimes (N z : ℕ) := (Icc 2 z).filter fun p => p.Prime ∧ ¬ p ∣ N
def sieveProduct (N z : ℕ) := ∏ p ∈ sievePrimes N z, p

private theorem supportPrime {N z p : ℕ} (h : p ∈ sievePrimes N z) : p.Prime :=
  (mem_filter.mp h).2.1

theorem productSquarefree (N z : ℕ) : Squarefree (sieveProduct N z) := by
  exact squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (supportPrime hp)
      (supportPrime hq)).mpr hpq)) (fun p hp => (supportPrime hp).prime.squarefree)

private theorem largePrime {N z p : ℕ} (he : Even N) (hp : p.Prime) (hd : p ∣ sieveProduct N z) :
    2 < p := by
  have hm := hp.mem_primeFactors hd (productSquarefree N z).ne_zero
  rw [sieveProduct, Nat.primeFactors_prod fun _ h => supportPrime h] at hm
  have hnot := (mem_filter.mp hm).2.2
  have := hp.two_le
  by_contra h
  have : p = 2 := by omega
  exact hnot (this ▸ even_iff_two_dvd.mp he)

def totientDensity : ArithmeticFunction ℝ where
  toFun n := (n.totient : ℝ)⁻¹
  map_zero' := by simp

private theorem densityMult : totientDensity.IsMultiplicative := by
  constructor
  · change ((1:ℕ).totient:ℝ)⁻¹ = 1
    simp
  · intro a b hab
    change ((a*b).totient:ℝ)⁻¹ = _ * _
    simp [totientDensity, Nat.totient_mul hab, mul_comm]

def rectangleSieve (N z : ℕ) (he : Even N) : BoundingSieve where
  support := ∅
  prodPrimes := sieveProduct N z
  prodPrimes_squarefree := productSquarefree N z
  weights := fun _ => 0
  weights_nonneg := by simp
  totalMass := 0
  nu := totientDensity
  nu_mult := densityMult
  nu_pos_of_prime p hp _ := by change 0 < (p.totient:ℝ)⁻¹; positivity [Nat.totient_pos.mpr hp.pos]
  nu_lt_one_of_prime p hp hd := by
    change (p.totient:ℝ)⁻¹ < 1
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    apply inv_lt_one_of_one_lt₀
    have h : (2:ℝ) < p := by exact_mod_cast largePrime he hp hd
    linarith

theorem localTerms {N z d : ℕ} (he : Even N) (hd : d ∣ sieveProduct N z) :
    (rectangleSieve N z he).selbergTerms d = ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2) := by
  have hsq := (productSquarefree N z).squarefree_of_dvd hd
  have hphi := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hsq, mul_comm d _] at hphi
  have hphi' := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hsq.ne_zero) hphi
  rw [BoundingSieve.selbergTerms_apply]
  change (d.totient:ℝ)⁻¹ * (∏ p ∈ d.primeFactors, (1-(p.totient:ℝ)⁻¹)⁻¹) = _
  rw [hphi', Nat.cast_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h : (2:ℝ) < p := by exact_mod_cast largePrime he hprime ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
  have hs : 1-((p:ℝ)-1)⁻¹ = ((p:ℝ)-2)/((p:ℝ)-1) := by
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    ring
  rw [hs, inv_div]
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith, show (p:ℝ)-2 ≠ 0 by linarith]


def siftSupport (N z : ℕ) := (sieveProduct N z).divisors.filter (fun d => d ≤ z)

theorem supportEq (N z : ℕ) :
    siftSupport N z = ((Icc 1 z).filter (fun d => d.Coprime N)).filter Squarefree := by
  have hcop : (sieveProduct N z).Coprime N := Nat.Coprime.prod_left fun p hp =>
    (supportPrime hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
  ext d
  constructor
  · intro hd
    obtain ⟨hd', hz⟩ := mem_filter.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hd'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd',hz⟩,
      hcop.coprime_dvd_left hdiv⟩,(productSquarefree N z).squarefree_of_dvd hdiv⟩
  · intro hd
    obtain ⟨hd0,hsq⟩ := mem_filter.mp hd
    obtain ⟨hi,hcop'⟩ := mem_filter.mp hd0
    have hsub : d.primeFactors ⊆ sievePrimes N z := by
      intro p hp
      have hpri := Nat.prime_of_mem_primeFactors hp
      have hnot := hcop'.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpri.two_le,(Nat.le_of_mem_primeFactors hp).trans
        (mem_Icc.mp hi).2⟩,hpri,hpri.coprime_iff_not_dvd.mp hnot⟩
    have hdiv := prod_dvd_prod_of_subset _ _ id hsub
    change (∏ p ∈ d.primeFactors, p) ∣ sieveProduct N z at hdiv
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hdiv
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,(productSquarefree N z).ne_zero⟩,(mem_Icc.mp hi).2⟩

theorem normalizerEq (N z : ℕ) (he : Even N) :
    normalizer (rectangleSieve N z he) z =
    ∑ d ∈ ((Icc 1 z).filter (fun d => d.Coprime N)).filter Squarefree,
      ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2) := by
  rw [← supportEq]
  unfold normalizer
  rw [← sum_filter]
  apply sum_congr rfl
  intro d hd
  exact localTerms he (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)

theorem optimalMain (N z : ℕ) (he : Even N) (hz : 1 ≤ z) :
    let s := rectangleSieve N z he
    let w := optimalWeight s z
    (∑ d ∈ siftSupport N z, ∑ e ∈ siftSupport N z, w d * w e / ((d.lcm e).totient:ℝ)) =
      1/normalizer s z := by
  intro s w
  have expand (f : ℕ → ℝ) (h : ∀ d ∈ (sieveProduct N z).divisors, z < d → f d = 0) :
      ∑ d ∈ siftSupport N z, f d = ∑ d ∈ (sieveProduct N z).divisors, f d := by
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    exact h d hd (lt_of_not_ge fun hl => hnot (mem_filter.mpr ⟨hd,hl⟩))
  rw [← mainSum_optimalWeight s hz, s.mainSum_lambdaSquared_eq_sum_sum_mul]
  rw [expand _ (by intro d hd hdz; simp [w, optimalWeight_eq_zero_of_lt s hdz])]
  apply sum_congr rfl
  intro d hd
  rw [expand _ (by intro e he hez; simp [w, optimalWeight_eq_zero_of_lt s hez])]
  apply sum_congr rfl
  intro e he'
  have hg := s.nu_pos_of_dvd_prodPrimes ((Nat.gcd_dvd_left d e).trans (Nat.dvd_of_mem_divisors hd))
  change w d * w e * s.nu (d.lcm e) = _
  rw [s.nu_mult.map_lcm hg.ne']
  dsimp only [w]; ring


theorem existsAngularWeights (N z : ℕ) (he : Even N) (hz : 1 ≤ z) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d ∈ siftSupport N z, |w d| ≤ 1) ∧
      (∑ d ∈ siftSupport N z, ∑ e ∈ siftSupport N z, w d * w e / ((d.lcm e).totient : ℝ)) =
      1/(∑ d ∈ ((Icc 1 z).filter (fun d => d.Coprime N)).filter Squarefree,
        ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2)) := by
  let s := rectangleSieve N z he
  refine ⟨optimalWeight s z, optimalWeight_one s hz, ?_, ?_⟩
  · intro d hd
    have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    rw [optimalWeight_formula s z d hdiv]
    convert abs_normalized_complement_le_one s hz hdiv using 1
    unfold complementNormalizer
    congr 1
    ring
  · simpa only [normalizerEq] using optimalMain N z he hz

end
end AngularExclusion
namespace AngularExclusion
open Finset
theorem primeSieveFromLcmErrors {A : Type*} [Fintype A] (N z : ℕ) (he : Even N) (hz : 1 ≤ z)
    (k : A → ℕ) (v : A → ℝ) (hv : ∀ x, 0 ≤ v x) (X E : ℝ) (hE : 0 ≤ E)
    (hrem : ∀ d ∈ siftSupport N z, ∀ e ∈ siftSupport N z,
      |(∑ x, if d.lcm e ∣ k x then v x else 0) - X * (1/((d.lcm e).totient:ℝ))| ≤ E) :
    (∑ x, if (k x).Prime ∧ z < k x then v x else 0) ≤
      X / (∑ d ∈ ((Icc 1 z).filter (fun d => d.Coprime N)).filter Squarefree,
        ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2)) + (z:ℝ)^2*E := by
  obtain ⟨w,hw1,hw,hmain⟩ := existsAngularWeights N z he hz
  have h1 : 1 ∈ siftSupport N z := by simp [siftSupport, Nat.mem_divisors, (productSquarefree N z).ne_zero, hz]
  have hcut : ∀ d ∈ siftSupport N z, d ≤ z := fun d hd => (mem_filter.mp hd).2
  apply (siftLargePrimeComplements _ z w k v hv h1 hw1 hcut).trans
  apply (divisorSquareUpper _ w k v X E (fun m => 1/(m.totient:ℝ)) hw hrem).trans
  simp_rw [mul_one_div, hmain]
  rw [mul_one_div]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ hE
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
  exact_mod_cast (show (siftSupport N z).card ≤ z by
    rw [supportEq]
    calc
      _ ≤ (Icc 1 z).card := card_le_card (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).1)
      _ = _ := by simp [Nat.card_Icc])
end AngularExclusion

open scoped BigOperators

namespace AngularExclusion

/-- Pairing two residue counts after an invertible change of the second residue.
    The two first-order errors cancel exactly. -/
theorem pairedCountError {ι : Type*} [Fintype ι] [Nonempty ι]
    (π : Equiv.Perm ι) (f g : ι → ℝ) (A B : ℝ)
    (hf : ∀ i, |f i - (∑ j, f j) / Fintype.card ι| ≤ A)
    (hg : ∀ i, |g i - (∑ j, g j) / Fintype.card ι| ≤ B) :
    |(∑ i, f i * g (π i)) - (∑ i, f i) * (∑ i, g i) / Fintype.card ι|
      ≤ Fintype.card ι * A * B := by
  classical
  let m : ℝ := Fintype.card ι
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u := (∑ j, f j) / m
  let v := (∑ j, g j) / m
  have hu : m * u = ∑ j, f j := by dsimp [u]; field_simp
  have hv : m * v = ∑ j, g j := by dsimp [v]; field_simp
  have hπ : (∑ i, g (π i)) = ∑ i, g i := Equiv.sum_comp π g
  have hid : (∑ i, (f i - u) * (g (π i) - v)) =
      (∑ i, f i * g (π i)) - (∑ j, f j) * (∑ j, g j) / m := by
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hπ]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ - _ - (_ - m * (u * v)) = _
    rw [← hu, ← hv]
    field_simp
    ring
  change |_ - _ / m| ≤ m * A * B
  rw [← hid]
  calc
    _ ≤ ∑ i, |(f i - u) * (g (π i) - v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, A * B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hf i) (hg (π i)) (abs_nonneg _) ((abs_nonneg _).trans (hf i))
    _ = _ := by simp [m, mul_assoc]

/-- From bounds relative to a common analytic main term to bounds relative
    to the actual mean over reduced residue classes. -/
private theorem centeredBound {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (c A : ℝ) (h : ∀ i, |f i - c| ≤ A) (i : ι) :
    |f i - (∑ j, f j) / Fintype.card ι| ≤ 2 * A := by
  classical
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hab : |∑ j, (f j - c)| ≤ m * A := calc
    _ ≤ ∑ j, |f j - c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, A := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [m]
  have hmean : |(∑ j, f j) / m - c| ≤ A := by
    rw [div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm]
    simpa [Finset.sum_sub_distrib, m, mul_comm] using hab
  calc
    _ = |(f i - c) - ((∑ j, f j) / m - c)| := by congr 1; ring
    _ ≤ |f i - c| + |(∑ j, f j) / m - c| := abs_sub _ _
    _ ≤ A + A := add_le_add (h i) hmean
    _ = _ := by ring

/-- Specialize G to the unit group of ZMod d and n to the residue of N.
    The hypothesis then consists of one prime-count error per invertible class. -/
theorem invertibleProductCountError {G : Type*} [CommGroup G] [Fintype G]
    (n : G) (f g : G → ℝ) (c₁ c₂ E₁ E₂ : ℝ)
    (hf : ∀ i, |f i - c₁| ≤ E₁) (hg : ∀ i, |g i - c₂| ≤ E₂) :
    |(∑ i, f i * g (n * i⁻¹)) - (∑ i, f i) * (∑ i, g i) / Fintype.card G|
      ≤ 4 * Fintype.card G * E₁ * E₂ := by
  let π : Equiv.Perm G :=
    { toFun := fun i => n * i⁻¹
      invFun := fun i => n * i⁻¹
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
  calc
    _ ≤ Fintype.card G * (2 * E₁) * (2 * E₂) :=
      pairedCountError π f g _ _ (centeredBound f _ _ hf) (centeredBound g _ _ hg)
    _ = _ := by ring

/-- Count ordered pairs in two finite columns by the congruence on their product. -/
theorem columnPairCount {R Q G : Type*} [Fintype R] [Fintype Q] [Fintype G]
    [CommGroup G] [DecidableEq G] (r : R → G) (q : Q → G) (n : G) :
    (∑ x : R, ∑ y : Q, if r x * q y = n then (1 : ℝ) else 0) =
    ∑ a : G, (∑ x : R, if r x = a then (1 : ℝ) else 0) *
      (∑ y : Q, if q y = n * a⁻¹ then (1 : ℝ) else 0) := by
  classical
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro y _
  have h : r x * q y = n ↔ q y = n * (r x)⁻¹ := by
    constructor
    · rintro rfl
      simp
    · intro hy
      rw [hy]
      simp [mul_left_comm]
  simp only [h]

/-- Sum weights of ordered pairs in two finite columns by the congruence on their product. -/
theorem weightedColumnPairCount {R Q G : Type*} [Fintype R] [Fintype Q] [Fintype G]
    [CommGroup G] [DecidableEq G] (r : R → G) (q : Q → G) (n : G) (w : R → ℝ) (v : Q → ℝ) :
    (∑ x : R, ∑ y : Q, if r x * q y = n then w x * v y else 0) =
    ∑ a : G, (∑ x : R, if r x = a then w x else 0) *
      (∑ y : Q, if q y = n * a⁻¹ then v y else 0) := by
  classical
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h : r x * q y = n ↔ q y = n * (r x)⁻¹ := by
    constructor
    · rintro rfl
      simp
    · intro hy
      rw [hy]
      simp [mul_left_comm]
  simp [h, mul_ite]


private theorem sumClassMass {m : ℕ} [NeZero m] {A : Type*} [Fintype A] (f : A → (ZMod m)ˣ) (b : A → ℝ) :
    (∑ a, ∑ i, if f i = a then b i else 0) = ∑ i, b i := by
  rw [Finset.sum_comm]
  simp

/-- The actual divisor remainder of a weighted rectangle, including pairs above N. -/
theorem rectangleDivisorError {R Q : Type*} [Fintype R] [Fintype Q]
    (N m : ℕ) [NeZero m] (hN : N.Coprime m) (r : R → ℕ) (q : Q → ℕ)
    (hr : ∀ x, (r x).Coprime m) (hq : ∀ y, (q y).Coprime m)
    (w : R → ℝ) (v : Q → ℝ) (c₁ c₂ E₁ E₂ : ℝ)
    (h₁ : ∀ a : (ZMod m)ˣ, |(∑ x, if ZMod.unitOfCoprime (r x) (hr x) = a then w x else 0) - c₁| ≤ E₁)
    (h₂ : ∀ a : (ZMod m)ˣ, |(∑ y, if ZMod.unitOfCoprime (q y) (hq y) = a then v y else 0) - c₂| ≤ E₂) :
    |(∑ x, ∑ y, if m ∣ ((N : ℤ) - (r x * q y : ℕ)).natAbs then w x * v y else 0) -
      (∑ x, w x) * (∑ y, v y) / m.totient| ≤ 4 * m.totient * E₁ * E₂ := by
  classical
  let u := fun x => ZMod.unitOfCoprime (r x) (hr x)
  let t := fun y => ZMod.unitOfCoprime (q y) (hq y)
  let n := ZMod.unitOfCoprime N hN
  have hd (x : R) (y : Q) : m ∣ ((N : ℤ) - (r x * q y : ℕ)).natAbs ↔ u x * t y = n := by
    change (m : ℤ).natAbs ∣ _ ↔ _
    rw [Int.natAbs_dvd_natAbs, ← Nat.modEq_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
    rw [← Units.val_inj]
    simp [u, t, n]
  simp_rw [hd]
  rw [weightedColumnPairCount]
  have h := invertibleProductCountError n
    (fun a => ∑ x, if u x = a then w x else 0)
    (fun a => ∑ y, if t y = a then v y else 0) c₁ c₂ E₁ E₂ h₁ h₂
  simpa only [sumClassMass u w, sumClassMass t v, ZMod.card_units_eq_totient] using h

end AngularExclusion

open Finset
namespace AngularExclusion

def permitted (M : ℕ) (P : Finset ℕ) :=
  (Icc 1 M).filter fun n => ∀ p ∈ P, ¬p ∣ n

noncomputable def reciprocalMass (M : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ n ∈ permitted M P, (n : ℝ)⁻¹

theorem removeFactor (M p : ℕ) (hp : 0 < p) (P : Finset ℕ) :
    (1 - (p : ℝ)⁻¹) * reciprocalMass M P ≤ reciprocalMass M (insert p P) := by
  classical
  let S := permitted M P
  have hsub : S.filter (fun n => p ∣ n) ⊆ S.image (p * ·) := by
    intro n hn
    obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
    obtain ⟨hk, hP⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left h1, (Nat.le_mul_of_pos_left k hp).trans h2⟩,
      fun q hq hd => hP q hq (dvd_mul_of_dvd_right hd p)⟩, rfl⟩
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)] at hb
  simp only [Nat.cast_mul, mul_inv_rev] at hb
  rw [← sum_mul] at hb
  have he : permitted M (insert p P) = S.filter (fun n => ¬p ∣ n) := by
    ext n
    simp [S, permitted, and_assoc, and_left_comm, and_comm]
  have hs := sum_filter_add_sum_filter_not S (fun n => p ∣ n) (fun n => (n : ℝ)⁻¹)
  unfold reciprocalMass
  rw [he]
  change (1 - _) * (∑ n ∈ S, _) ≤ _
  linarith only [hb, hs]

theorem reciprocalMassLower (M : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 1 ≤ p) :
    (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * reciprocalMass M ∅ ≤ reciprocalMass M P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hnot ih =>
    have hpos := hp p (mem_insert_self ..)
    have hz : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have h : (1 : ℝ) ≤ p := by exact_mod_cast hpos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
    rw [prod_insert hnot, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun q hq => hp q (mem_insert_of_mem hq))) hz).trans
      (removeFactor M p hpos P)

-- Harmonic bound from the platform LargeSieve module (lixiang90, Apache-2.0).
theorem sum_inv_ge_log_succ (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hlog_step : Real.log (((k : ℕ) + 1 : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hdiv : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) > 0 := div_pos hk2 hk1
      rw [Nat.cast_add, Nat.cast_one, ← Real.log_div hk2.ne' hk1.ne']
      calc
        Real.log (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1))
            ≤ ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos hdiv
        _ = ((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']; ring
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    push_cast at hlog_step ⊢
    linarith

 


theorem coprimeHarmonicLog (M N : ℕ) (hN : N ≠ 0) :
    (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) * Real.log ((M : ℝ) + 1) ≤
      ∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime N), (n : ℝ)⁻¹ := by
  have hP : ∀ p ∈ N.primeFactors, 1 ≤ p := fun _ hp => Nat.pos_of_mem_primeFactors hp
  have hz : 0 ≤ ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hP p hp))
  have hA : permitted M N.primeFactors = (Icc 1 M).filter (fun n => n.Coprime N) := by
    ext n
    simp only [permitted, mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h
      by_contra hc
      obtain ⟨p, hp, hn, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact h p (hp.mem_primeFactors hd hN) hn
    · intro hc p hp hn
      exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt hn
        (Nat.dvd_of_mem_primeFactors hp) hc
  have h := reciprocalMassLower M N.primeFactors hP
  unfold reciprocalMass at h
  rw [hA] at h
  exact (mul_le_mul_of_nonneg_left (sum_inv_ge_log_succ M) hz).trans (by simpa [permitted] using h)


theorem singularSeriesHarmonic (M N : ℕ) (hN : N ≠ 0) (he : Even N) :
    Real.log ((M : ℝ) + 1) ≤
      (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (((p : ℝ)-1)/((p : ℝ)-2))) *
      (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime N), (n : ℝ)⁻¹) := by
  classical
  let P := N.primeFactors.filter (fun p => 2 < p)
  let S := ∏ p ∈ P, (((p : ℝ)-1)/((p : ℝ)-2))
  let V := ∏ p ∈ P, (1-(p : ℝ)⁻¹)
  have heq : N.primeFactors = insert 2 P := by
    ext p
    constructor
    · intro hp
      have ht := (Nat.prime_of_mem_primeFactors hp).two_le
      by_cases hh : p = 2
      · simp [hh]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hp, by omega⟩)
    · intro hp
      rcases mem_insert.mp hp with rfl | hp
      · exact Nat.prime_two.mem_primeFactors (even_iff_two_dvd.mp he) hN
      · exact (mem_filter.mp hp).1
  have h2 : 2 ∉ P := by simp [P]
  have hpgt {p : ℕ} (hp : p ∈ P) : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have hs : 0 ≤ S := prod_nonneg fun p hp => by
    have := hpgt hp
    exact div_nonneg (by linarith) (by linarith)
  have hsv : 1 ≤ S * V := by
    unfold S V
    rw [← prod_mul_distrib]
    apply one_le_prod₀
    intro p hp
    have ht := hpgt hp
    have hpos : 0 < (p : ℝ) := by linarith
    field_simp [show 0 < (p : ℝ)-2 by linarith, hpos]
    nlinarith
  have h := coprimeHarmonicLog M N hN
  rw [heq, prod_insert h2] at h
  change (1-(2 : ℝ)⁻¹)*V*_ ≤ _ at h
  have hlog : 0 ≤ Real.log ((M : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
  calc
    _ ≤ (S * V) * Real.log ((M : ℝ)+1) := le_mul_of_one_le_left hlog hsv
    _ = (2*S) * (((1-(2 : ℝ)⁻¹)*V)*Real.log ((M : ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)



-- From the platform LargeSieve module, lixiang90, Apache-2.0.
open scoped BigOperators
private theorem sum_image_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (φ : α → β) (f : β → ℝ) (hf : ∀ x ∈ s, 0 ≤ f (φ x)) :
    ∑ y ∈ s.image φ, f y ≤ ∑ x ∈ s, f (φ x) := by
  have hfib : ∑ x ∈ s, f (φ x) =
      ∑ y ∈ s.image φ, ∑ x ∈ s with φ x = y, f (φ x) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem φ hx)
      (fun x => f (φ x))).symm
  rw [hfib]
  refine Finset.sum_le_sum fun y hy => ?_
  rcases Finset.mem_image.mp hy with ⟨x0, hx0, rfl⟩
  have hmem : x0 ∈ s.filter (fun x => φ x = φ x0) := Finset.mem_filter.mpr ⟨hx0, rfl⟩
  exact Finset.single_le_sum (fun x hx => hf x (Finset.mem_filter.mp hx).1) hmem

private theorem one_sub_mul_geom_sum (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ e ∈ Finset.range n, r ^ e = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem squarefree_prod_primes_set {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp_not ih =>
    rw [Finset.prod_insert hp_not]
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : Squarefree (∏ q ∈ S, q) := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hS q (Finset.mem_insert_of_mem hq)
      exact (hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hp_not ((((Nat.dvd_prime hqp).mp hdvd).resolve_left hp.ne_one) ▸ hq))
    exact Nat.squarefree_mul hcop |>.mpr ⟨hp.squarefree, hS'⟩

 

theorem totient_squarefree_eq_prod {s : ℕ} (hs_pos : 0 < s) (hsq : Squarefree s) :
    s.totient = ∏ p ∈ s.primeFactors, (p - 1) := by
  have hprod := Nat.totient_mul_prod_primeFactors s
  have hsf : ∏ p ∈ s.primeFactors, p = s := Nat.prod_primeFactors_of_squarefree hsq
  rw [hsf, mul_comm s _] at hprod
  exact Nat.eq_of_mul_eq_mul_right hs_pos hprod

private theorem sum_inv_primeFactors_subset_le (M : ℕ) :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T), (k : ℝ)⁻¹ ≤
        ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have hf : (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ ∅) =
        if 1 ≤ M then {1} else ∅ := by
      ext k
      split_ifs with hM
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hk, hpf⟩
          have hk0 : k ≠ 0 := by omega
          rcases Nat.primeFactors_eq_empty.mp hpf with rfl | rfl <;> omega
        · rintro rfl
          exact ⟨⟨le_rfl, hM⟩, Nat.primeFactors_one⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨hk, _⟩
        omega
    rw [hf, Finset.prod_empty]
    split_ifs <;> simp
  | @insert p T hp_not ih =>
    intro hT
    have hp : p.Prime := hT p (Finset.mem_insert_self p T)
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have ih' := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not]
    let S_ins := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ insert p T)
    let S_T := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T)
    let E := Finset.range (M + 1)
    let φ : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hmem_im : ∀ k ∈ S_ins,
        ∃ x ∈ E ×ˢ S_T, φ x = k := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk'.1).1
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk'.1).2
      have hk0 : k ≠ 0 := by omega
      let e := k.factorization p
      let k' := k / p ^ e
      have hdvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      have hk_eq : p ^ e * k' = k := Nat.mul_div_cancel' hdvd
      have he_le : e ≤ M := by
        have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have he2 : e ≤ 2 ^ e := (Nat.lt_pow_self (by decide)).le
        have hpe_le : p ^ e ≤ k := Nat.le_of_dvd (by omega) hdvd
        exact le_trans (le_trans (le_trans he2 h2e) hpe_le) hkM
      have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd hk1 hdvd) (pow_pos hp.pos e)
      have hk'_le : k' ≤ M := (Nat.div_le_self k (p ^ e)).trans hkM
      have hndvd_p : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp hk0
      have hk'_pf : k'.primeFactors ⊆ T := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have hq_k : q ∈ k.primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨hq.1, hq.2.1.trans (hk_eq ▸ dvd_mul_left k' (p ^ e)), hk0⟩
        have hq_ins := hk'.2 hq_k
        rcases Finset.mem_insert.mp hq_ins with rfl | hqT
        · exact absurd hq.2.1 hndvd_p
        · exact hqT
      refine ⟨(e, k'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le⟩, hk'_pf⟩⟩, hk_eq⟩
    have hsum_le_prod :
        ∑ k ∈ S_ins, (k : ℝ)⁻¹ ≤
          (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) * ∑ k' ∈ S_T, (k' : ℝ)⁻¹ := by
      have h1 : ∑ k ∈ S_ins, (k : ℝ)⁻¹ ≤
          ∑ x ∈ E ×ˢ S_T, (φ x : ℝ)⁻¹ := by
        have himg : S_ins ⊆ (E ×ˢ S_T).image φ := by
          intro k hk
          rcases hmem_im k hk with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        calc
          ∑ k ∈ S_ins, (k : ℝ)⁻¹
              ≤ ∑ k ∈ (E ×ˢ S_T).image φ, (k : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          _ ≤ ∑ x ∈ E ×ˢ S_T, (φ x : ℝ)⁻¹ :=
                sum_image_le_sum_of_nonneg (E ×ˢ S_T) φ (fun k : ℕ => (k : ℝ)⁻¹)
                  (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      have h2 : ∑ x ∈ E ×ˢ S_T, (φ x : ℝ)⁻¹ =
          (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) * ∑ k' ∈ S_T, (k' : ℝ)⁻¹ := by
        rw [Finset.sum_product]
        have hterm : ∀ e : ℕ, ∀ k' : ℕ, (φ (e, k') : ℝ)⁻¹ = ((p : ℝ) ^ e)⁻¹ * (k' : ℝ)⁻¹ := by
          intro e k'
          dsimp [φ]
          rw [Nat.cast_mul, Nat.cast_pow, mul_inv]
        simp_rw [hterm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
      exact h1.trans_eq h2
    have hgeom : ∑ e ∈ E, ((p : ℝ) ^ e)⁻¹ ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have h1_r : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      have hsum_eq : (1 - (p : ℝ)⁻¹) * ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e =
          1 - ((p : ℝ)⁻¹) ^ (M + 1) :=
        one_sub_mul_geom_sum (p : ℝ)⁻¹ (M + 1)
      have hgeom_id : (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) =
          ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e := by
        refine Finset.sum_congr rfl fun e _ => by rw [inv_pow]
      rw [hgeom_id, ← mul_le_mul_iff_of_pos_left h1_r]
      have hle1 : (1 - (p : ℝ)⁻¹) * ∑ e ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ e ≤ 1 := by
        rw [hsum_eq]
        have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (M + 1) := pow_nonneg (inv_nonneg.mpr hp_pos.le) _
        linarith
      have hEq : (1 - (p : ℝ)⁻¹) * ((p : ℝ) / ((p : ℝ) - 1)) = 1 := by
        field_simp [hp_pos.ne', hp_sub_pos.ne']
      linarith
    calc
      ∑ k ∈ S_ins, (k : ℝ)⁻¹
          ≤ (∑ e ∈ E, ((p : ℝ) ^ e)⁻¹) * ∑ k' ∈ S_T, (k' : ℝ)⁻¹ := hsum_le_prod
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ T, (q : ℝ) / ((q : ℝ) - 1) := by
            gcongr

 

theorem sum_squarefree_coprime_inv_totient_ge_harmonic (M k₀ : ℕ) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime k₀), (m : ℝ)⁻¹ ≤
      ∑ s ∈ ((Finset.Icc 1 M).filter (fun m => m.Coprime k₀)).filter Squarefree, (s.totient : ℝ)⁻¹ := by
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  let SF := ((Finset.Icc 1 M).filter (fun m => m.Coprime k₀)).filter Squarefree
  let A := (Finset.Icc 1 M).filter (fun m => m.Coprime k₀)
  have hrad_mem : ∀ m ∈ A, rad m ∈ SF := by
    intro m hm
    have hma := Finset.mem_filter.mp hm
    have hm' := Finset.mem_Icc.mp hma.1
    have hsq : Squarefree (rad m) := squarefree_prod_primes_set fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hpos : 1 ≤ rad m := Nat.pos_of_ne_zero hsq.ne_zero
    have hle : rad m ≤ M := (Nat.le_of_dvd (by omega) hdvd).trans hm'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,hma.2.coprime_dvd_left hdvd⟩, hsq⟩
  have hfiber : ∑ m ∈ A, (m : ℝ)⁻¹ =
      ∑ s ∈ SF, ∑ m ∈ A.filter (fun m => rad m = s), (m : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  change ∑m∈A,(m:ℝ)⁻¹≤_
  rw [hfiber]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' := Finset.mem_filter.mp hs
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs'.1).1).1
  have hs_sq : Squarefree s := hs'.2
  have hs_pos : 0 < s := by omega
  let T := s.primeFactors
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hsub_fib :
      ∑ m ∈ A.filter (fun m => rad m = s), (m : ℝ)⁻¹ ≤
        (s : ℝ)⁻¹ * ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T), (k : ℝ)⁻¹ := by
    let F_k := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T)
    let F_m := A.filter (fun m => rad m = s)
    have hinj : ∀ m ∈ F_m, ∃ k ∈ F_k, s * k = m := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm'.1).1
      have hrad_eq : rad m = s := hm'.2
      have hs_dvd : s ∣ m := hrad_eq ▸ Nat.prod_primeFactors_dvd m
      let k := m / s
      have hk_eq : s * k = m := Nat.mul_div_cancel' hs_dvd
      have hm1 : 1 ≤ m := hm_icc.1
      have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hm1 hs_dvd) hs_pos
      have hk_le : k ≤ M := (Nat.div_le_self m s).trans hm_icc.2
      have hk_pf : k.primeFactors ⊆ T := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        have hp_m : p ∈ m.primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨hp.1, hp.2.1.trans (hk_eq ▸ dvd_mul_left k s), (by omega)⟩
        have hp_rad : p ∣ rad m := Finset.dvd_prod_of_mem _ hp_m
        rw [hrad_eq] at hp_rad
        exact Nat.mem_primeFactors.mpr ⟨hp.1, hp_rad, hs_pos.ne'⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_pf⟩, hk_eq⟩
    have himg : F_m ⊆ F_k.image (fun k => s * k) := by
      intro m hm
      rcases hinj m hm with ⟨k, hk, rfl⟩
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    calc
      ∑ m ∈ F_m, (m : ℝ)⁻¹
          ≤ ∑ m ∈ F_k.image (fun k => s * k), (m : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ k ∈ F_k, ((s * k : ℕ) : ℝ)⁻¹ :=
            sum_image_le_sum_of_nonneg F_k (fun k => s * k) (fun m : ℕ => (m : ℝ)⁻¹)
              (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (s : ℝ)⁻¹ * ∑ k ∈ F_k, (k : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul, mul_inv]
  have hprod_id :
      (s : ℝ)⁻¹ * ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) = (s.totient : ℝ)⁻¹ := by
    have hs_prod : (s : ℝ) = ∏ p ∈ T, (p : ℝ) := by
      have := Nat.prod_primeFactors_of_squarefree hs_sq
      rw [← this]
      simp [T]
    have hφ_prod : (s.totient : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
      rw [totient_squarefree_eq_prod hs_pos hs_sq, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hT_prime p hp).one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    have hprod_inv : (s : ℝ)⁻¹ = ∏ p ∈ T, (p : ℝ)⁻¹ := by
      rw [hs_prod, Finset.prod_inv_distrib]
    rw [hprod_inv, ← Finset.prod_mul_distrib, hφ_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hT_prime p hp).pos
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hT_prime p hp).two_le
      linarith
    field_simp [hp_pos.ne', hp_sub]
  calc
    ∑ m ∈ A.filter (fun m => rad m = s), (m : ℝ)⁻¹
        ≤ (s : ℝ)⁻¹ * ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ T), (k : ℝ)⁻¹ :=
          hsub_fib
    _ ≤ (s : ℝ)⁻¹ * ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) := by
          gcongr
          exact sum_inv_primeFactors_subset_le M T hT_prime
    _ = (s.totient : ℝ)⁻¹ := hprod_id

 

/-- Uniform sieve denominator with the frozen singular series. -/
theorem sieveDenominatorLog (M N : ℕ) (hN : N ≠ 0) (he : Even N)
:
    Real.log ((M : ℝ) + 1) ≤
      (2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (((p : ℝ)-1)/((p : ℝ)-2))) *
      ∑ s ∈ ((Icc 1 M).filter (fun s => s.Coprime N)).filter Squarefree,
        ∏ p ∈ s.primeFactors, (1 / ((p : ℝ)-2)) := by
  apply (singularSeriesHarmonic M N hN he).trans
  apply mul_le_mul_of_nonneg_left
  · apply (sum_squarefree_coprime_inv_totient_ge_harmonic M N).trans
    apply sum_le_sum
    intro s hs
    obtain ⟨hc, hsq⟩ := mem_filter.mp hs
    obtain ⟨hi, hc⟩ := mem_filter.mp hc
    have hspos := (mem_Icc.mp hi).1
    have hf := Nat.totient_mul_prod_primeFactors s
    rw [Nat.prod_primeFactors_of_squarefree hsq, mul_comm s _] at hf
    rw [Nat.eq_of_mul_eq_mul_right hspos hf, Nat.cast_prod, ← prod_inv_distrib]
    apply prod_le_prod₀
    · intro p hp
      positivity
    · intro p hp
      have htwo := (Nat.prime_of_mem_primeFactors hp).two_le
      have hn2 : p ≠ 2 := by
        rintro rfl
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp he) hc
      have hgt : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, one_div]
      exact inv_anti₀ (by linarith) (by linarith)
  · apply mul_nonneg (by norm_num)
    apply prod_nonneg
    intro p hp
    have hgt : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)

end AngularExclusion


open Finset
namespace AngularExclusion

/-- Remove prime powers in one residue class using their total weight in all classes. -/
theorem primeClassEndpoint (B : Finset ℕ) (m a : ℕ) (weightFn : ℕ → ℝ)
    (μ E H : ℝ) (hweightFn : ∀ n, 0 ≤ weightFn n)
    (hprime : ∀ p : ℕ, p.Prime → weightFn p = Real.log p)
    (hψ : |(∑ n ∈ B.filter (fun n => Nat.ModEq m n a), weightFn n) - μ| ≤ E)
    (hpow : (∑ n ∈ B.filter (fun n => ¬n.Prime), weightFn n) ≤ H) :
    |(∑ n ∈ B.filter (fun n => Nat.ModEq m n a ∧ n.Prime), Real.log n) - μ| ≤ E + H := by
  classical
  let C := B.filter (fun n => Nat.ModEq m n a)
  have hs := sum_filter_add_sum_filter_not C Nat.Prime weightFn
  have hf : C.filter Nat.Prime = B.filter (fun n => Nat.ModEq m n a ∧ n.Prime) := by
    ext n
    simp [C, and_assoc]
  have hlog : (∑ n ∈ C.filter Nat.Prime, weightFn n) = ∑ n ∈ C.filter Nat.Prime, Real.log n :=
    sum_congr rfl fun n hn => hprime n (mem_filter.mp hn).2
  have hsub : C.filter (fun n => ¬ n.Prime) ⊆ B.filter (fun n => ¬ n.Prime) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have hsmall := (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hweightFn n)).trans hpow
  have hn : 0 ≤ ∑ n ∈ C.filter (fun n => ¬ n.Prime), weightFn n := sum_nonneg (fun n _ => hweightFn n)
  rw [hlog,hf] at hs
  change |(∑ n ∈ C, weightFn n) - μ| ≤ E at hψ
  obtain ⟨hl,hu⟩ := abs_le.mp hψ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two endpoint discrepancies give the normalized logarithmic column estimate. -/
theorem primeColumnError (θ : ℝ → ℝ) (R Y F L : ℝ)
    (hR : 0 < R) (hRY : R ≤ Y) (hlo : 0.46 * L ≤ Real.log R)
    (hhi : Real.log Y ≤ L) (hL : 0 < L)
    (hθ : ∀ x ∈ ({R, Y} : Finset ℝ), |θ x - x/F| ≤ 2 * Real.sqrt x * (Real.log x)^2) :
    |(θ Y - θ R)/Real.log R - ((Y-R)/F)/Real.log R| ≤ 9*L*Real.sqrt Y := by
  have hlogR : 0 < Real.log R := by linarith
  have hlogRY := Real.log_le_log hR hRY
  have hroot := Real.sqrt_le_sqrt hRY
  have hY : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hend (x : ℝ) (hx : x ∈ ({R, Y} : Finset ℝ)) (hxpos : 0 ≤ Real.log x)
      (hxs : Real.sqrt x ≤ Real.sqrt Y) (hxl : Real.log x ≤ L) :
      |θ x - x/F| ≤ 2 * Real.sqrt Y * L^2 := by
    apply (hθ x hx).trans
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hxpos hxl 2) (sq_nonneg _) (by positivity)
  have hr := hend R (by simp) hlogR.le hroot (hlogRY.trans hhi)
  have hy := hend Y (by simp) (hlogR.le.trans hlogRY) le_rfl hhi
  rw [← sub_div, abs_div, abs_of_pos hlogR, div_le_iff₀ hlogR]
  have herr : |(θ Y - θ R) - (Y - R)/F| ≤ 4 * Real.sqrt Y * L^2 := by
    rw [sub_div]
    obtain ⟨h1,h2⟩ := abs_le.mp hr
    obtain ⟨h3,h4⟩ := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply herr.trans
  have ht : 4*L ≤ 9*Real.log R := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ht (mul_nonneg hL.le hY)]


/-- Every higher prime power has base at most sqrt x. For a fixed prime base,
    every contributing power divides the largest one in its fibre. -/
theorem nonprimeMangoldtMass (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) ≤
      Real.sqrt x * Real.log x := by
  classical
  let B := (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime)
  let T := B.filter IsPrimePow
  have hsame : (∑ n ∈ B, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ T, ArithmeticFunction.vonMangoldt n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hn'
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun h => hn' (mem_filter.mpr ⟨hn,h⟩)
  have hmem {n : ℕ} (hn : n ∈ T) : 1 ≤ n ∧ (n:ℝ) ≤ x ∧ ¬n.Prime ∧ IsPrimePow n := by
    obtain ⟨hn',hp⟩ := mem_filter.mp hn
    obtain ⟨hi,hp'⟩ := mem_filter.mp hn'
    exact ⟨(mem_Icc.mp hi).1, (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (mem_Icc.mp hi).2,hp',hp⟩
  let P := Icc 1 ⌊Real.sqrt x⌋₊
  have hmap (n : ℕ) (hn : n ∈ T) : n.minFac ∈ P := by
    obtain ⟨hn0,hnx,hnp,_⟩ := hmem hn
    have hs : (n.minFac:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast Nat.minFac_sq_le_self hn0 hnp
    exact mem_Icc.mpr ⟨Nat.minFac_pos _,Nat.le_floor (Real.le_sqrt_of_sq_le (hs.trans hnx))⟩
  change (∑ n ∈ B, _) ≤ _
  rw [hsame, ← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _p ∈ P, Real.log x := by
      apply sum_le_sum
      intro p hp
      let F := T.filter (fun n => n.minFac = p)
      change (∑ n ∈ F, _) ≤ _
      by_cases hf : F.Nonempty
      · let t := F.max' hf
        have htf : t ∈ F := F.max'_mem hf
        obtain ⟨htt,htp⟩ := mem_filter.mp htf
        obtain ⟨ht0,htx,_,htpow⟩ := hmem htt
        have htEq := htpow.minFac_pow_factorization_eq
        rw [htp] at htEq
        have hp1 : 1 < p := htp ▸ (Nat.minFac_prime (fun hh => not_isPrimePow_one (hh ▸ htpow))).one_lt
        have hsub : F ⊆ t.divisors := by
          intro n hn
          obtain ⟨hnt,hnp⟩ := mem_filter.mp hn
          have hnEq := (hmem hnt).2.2.2.minFac_pow_factorization_eq
          rw [hnp] at hnEq
          have hle := F.le_max' n hn
          change n ≤ t at hle
          rw [← hnEq, ← htEq] at hle
          have hd := pow_dvd_pow p ((pow_le_pow_iff_right₀ hp1).mp hle)
          exact Nat.mem_divisors.mpr ⟨by simpa only [hnEq,htEq] using hd, Nat.ne_of_gt ht0⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
          ((ArithmeticFunction.vonMangoldt_sum (n := t)).le.trans (Real.log_le_log (by exact_mod_cast ht0) htx))
      · rw [not_nonempty_iff_eq_empty.mp hf, sum_empty]
        exact Real.log_nonneg hx
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, P, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Real.log_nonneg hx)

theorem primeEndpointFromExplicitPsi (x : ℝ) (m a : ℕ) (hm : 1 ≤ m)
    (ht : 4 ≤ Real.log x) (hmx : (m : ℝ) ≤ x)
    (hψ : |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq m n a),
      ArithmeticFunction.vonMangoldt n) - x / m.totient| ≤ Real.sqrt x *
      ((Real.log x)^2/(8*Real.pi) + Real.log m*Real.log x/(2*Real.pi) +
      (3/4 : ℝ)*Real.log x + (1/2 : ℝ)*Real.log m))
 :
    |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq m n a ∧ n.Prime),
       Real.log n) - x / m.totient| ≤ 2*Real.sqrt x*(Real.log x)^2 := by
  have hx1 : 1 ≤ x := (le_trans (by exact_mod_cast hm : (1:ℝ) ≤ m) hmx)
  have hpow := (nonprimeMangoldtMass x hx1).trans (show Real.sqrt x*Real.log x ≤ 2*Real.sqrt x*Real.log x by
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx1)])
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmt := Real.log_le_log (by linarith : 0 < (m : ℝ)) hmx
  have hp := Real.two_le_pi
  have ht0 : 0 ≤ Real.log x := by linarith
  have hnum : Real.log m * Real.log x ≤ (Real.log x)^2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hmt ht0
  have hA : (Real.log x)^2/(8*Real.pi) ≤ (Real.log x)^2/8 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have hB : Real.log m*Real.log x/(2*Real.pi) ≤ (Real.log x)^2/2 :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith))
  have hpsi' := hψ.trans (mul_le_mul_of_nonneg_left
    (show (Real.log x)^2/(8*Real.pi) + Real.log m*Real.log x/(2*Real.pi) +
        (3/4 : ℝ)*Real.log x + (1/2 : ℝ)*Real.log m ≤ (Real.log x)^2 by
      nlinarith [mul_nonneg (show 0 ≤ Real.log x - 4 by linarith) ht0])
    (Real.sqrt_nonneg x))
  apply (primeClassEndpoint _ _ _ _ _ _ _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    (fun _ hp => ArithmeticFunction.vonMangoldt_apply_prime hp) hpsi' hpow).trans
  nlinarith [mul_nonneg (Real.sqrt_nonneg x)
    (mul_nonneg (show 0 ≤ Real.log x - 2 by linarith) ht0)]


noncomputable def primeColumn (R Y : ℝ) := (Ioc ⌊R⌋₊ ⌊Y⌋₊).filter Nat.Prime
noncomputable def thetaClass (m a : ℕ) (x : ℝ) :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq m n a ∧ n.Prime), Real.log n

theorem actualColumnMass (m a : ℕ) (R Y : ℝ) (hRY : R ≤ Y) :
    (∑ p : primeColumn R Y, if Nat.ModEq m p.val a then Real.log p.val / Real.log R else 0) =
      (thetaClass m a Y - thetaClass m a R)/Real.log R := by
  classical
  let initialSet := fun x : ℝ => (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq m n a ∧ n.Prime)
  have hs : initialSet R ⊆ initialSet Y := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans
      (Nat.floor_mono hRY)⟩,hp⟩
  have heq : (primeColumn R Y).filter (fun n => Nat.ModEq m n a) = initialSet Y \ initialSet R := by
    ext n
    simp only [primeColumn, initialSet, mem_filter, mem_Ioc, mem_sdiff, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,hp⟩,ha⟩
      exact ⟨⟨⟨by omega,h2⟩,ha,hp⟩,fun h => (not_lt_of_ge h.1.2) h1⟩
    · rintro ⟨⟨⟨h1,h2⟩,ha,hp⟩,hnot⟩
      exact ⟨⟨⟨lt_of_not_ge fun ht => hnot ⟨⟨h1,ht⟩,ha,hp⟩,h2⟩,hp⟩,ha⟩
  rw [Finset.sum_coe_sort (primeColumn R Y) (fun n : ℕ => if Nat.ModEq m n a then Real.log n / Real.log R else 0), ← Finset.sum_filter, heq, ← Finset.sum_div]
  congr 1
  apply eq_sub_of_add_eq
  exact sum_sdiff hs

theorem actualColumnClassError (m a : ℕ) (R Y L : ℝ) (hR : 0 < R) (hRY : R ≤ Y)
    (hlo : 0.46*L ≤ Real.log R) (hhi : Real.log Y ≤ L) (hL : 0 < L)
    (hend : ∀ x ∈ ({R,Y} : Finset ℝ),
      |thetaClass m a x - x/m.totient| ≤ 2*Real.sqrt x*(Real.log x)^2) :
    |(∑ p : primeColumn R Y, if Nat.ModEq m p.val a then Real.log p.val/Real.log R else 0) -
        ((Y-R)/m.totient)/Real.log R| ≤ 9*L*Real.sqrt Y := by
  rw [actualColumnMass m a R Y hRY]
  exact primeColumnError _ _ _ _ _ hR hRY hlo hhi hL hend


/-- The additive endpoint error is at most one ten-thousandth of the mesh mass. -/
theorem columnRelativeError (R Y L : ℝ) (hL : 4600 ≤ L) (hR : 0 < R)
    (hmesh : Y = R * Real.exp 0.0001) (hlo : 0.46*L ≤ Real.log R)
    (hhi : Real.log Y ≤ L) :
    9*L*Real.sqrt Y ≤ 0.0001*((Y-R)/Real.log R) := by
  have hL0 : 0 ≤ L := by linarith
  have hRlog : 0 < Real.log R := by linarith
  have hex := Real.add_one_le_exp (0.0001:ℝ)
  have hY : 0 < Y := hmesh ▸ mul_pos hR (Real.exp_pos _)
  have hgap : 0.00005*Y ≤ Y-R := by
    rw [hmesh]
    nlinarith only [mul_le_mul_of_nonneg_left hex hR.le, hR]
  have hRY : R ≤ Y := by linarith
  have hlog := Real.log_le_log hR hRY
  have hl6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4600) hL 6
  have hT := Real.pow_div_factorial_le_exp (0.23*L) (by positivity) 8
  have hcoef : (1800000000:ℝ) ≤ 0.23^8 * 4600^6 / (Nat.factorial 8 : ℝ) := by norm_num [Nat.factorial]
  have hroot : 1800000000*L^2 ≤ Real.sqrt Y := calc
    _ ≤ (0.23^8 * 4600^6 / (Nat.factorial 8 : ℝ))*L^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg L)
    _ ≤ (0.23^8 * L^6 / (Nat.factorial 8 : ℝ))*L^2 := by gcongr
    _ = (0.23*L)^8/(Nat.factorial 8 : ℝ) := by ring
    _ ≤ _ := hT
    _ ≤ Real.exp (Real.log Y / 2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_half, Real.exp_log hY]
  rw [mul_div_assoc', le_div_iff₀ hRlog]
  have hbound := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg Y)
  have hm := mul_le_mul_of_nonneg_left (hlog.trans hhi) (show 0 ≤ 9*L*Real.sqrt Y by positivity)
  nlinarith only [hbound, Real.sq_sqrt hY.le, hm, hgap]

theorem actualColumnTotalUpper (R Y L : ℝ) (hL : 4600 ≤ L) (hR : 0 < R)
    (hmesh : Y = R * Real.exp 0.0001) (hlo : 0.46*L ≤ Real.log R)
    (hhi : Real.log Y ≤ L) (hend : ∀ x ∈ ({R,Y} : Finset ℝ),
      |thetaClass 1 0 x - x| ≤ 2*Real.sqrt x*(Real.log x)^2) :
    (∑ p : primeColumn R Y, Real.log p.val / Real.log R) ≤ 1.0001*((Y-R)/Real.log R) := by
  have hRY : R ≤ Y := by
    rw [hmesh]
    exact le_mul_of_one_le_right hR.le (Real.one_le_exp (by norm_num))
  have h := actualColumnClassError 1 0 R Y L hR hRY hlo hhi (by linarith)
    (by simpa using hend)
  simp only [Nat.modEq_one, ite_true, Nat.totient_one, Nat.cast_one, div_one] at h
  have h' := (le_abs_self _).trans h
  linarith only [h',columnRelativeError R Y L hL hR hmesh hlo hhi]



theorem totalThetaFromPsi (x : ℝ) (hx : 1 ≤ x) (ht : 4 ≤ Real.log x)
    (hψ : |(∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
      Real.sqrt x*(Real.log x)^2/(8*Real.pi)) :
    |thetaClass 1 0 x - x| ≤ 2*Real.sqrt x*(Real.log x)^2 := by
  have hA : Real.sqrt x*(Real.log x)^2/(8*Real.pi) ≤ Real.sqrt x*(Real.log x)^2 :=
    div_le_self (by positivity) (by linarith [Real.two_le_pi])
  have hψ' := hψ.trans hA
  have h := primeClassEndpoint (Icc 1 ⌊x⌋₊) 1 0 ArithmeticFunction.vonMangoldt x _ _
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    (fun _ hp => ArithmeticFunction.vonMangoldt_apply_prime hp) (by simpa [Nat.modEq_one] using hψ')
    (nonprimeMangoldtMass x hx)
  apply h.trans
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (mul_nonneg (Real.log_nonneg hx)
    (show 0 ≤ Real.log x - 1 by linarith))]

end AngularExclusion

open Finset
namespace AngularExclusion

/-- Grid coordinates are in units of one mesh width. -/
theorem cellIndexSector (i j : ℕ) (x y b : ℝ)
    (hx : (i : ℝ) < x) (hx' : x ≤ i+1) (hy : (j : ℝ) < y) (hy' : y ≤ j+1)
    (hxy : x < y) (hbxy : b*y < x) (hb : 0 ≤ b) :
    i ≤ j ∧ b*j < i+1 := by
  constructor
  · by_contra h
    have hh : j+1 ≤ i := by omega
    have hc : (j:ℝ)+1 ≤ i := by exact_mod_cast hh
    linarith
  · linarith [mul_le_mul_of_nonneg_left hy.le hb]

/-- Bound the number of columns on a fixed diagonal without a change of variables. -/
theorem diagonalCard (I : Finset ℕ) (k : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : ∀ i ∈ I, 2*i ≤ k ∧ b*(k:ℝ) - 1 ≤ (1+b)*i) :
    (I.card : ℝ) ≤ (k:ℝ)*(1-b)/(2*(1+b)) + 2 := by
  classical
  by_cases hn : I.Nonempty
  · let a := I.min' hn
    let c := I.max' hn
    have ha := hs a (I.min'_mem hn)
    have hc := hs c (I.max'_mem hn)
    have hac : a ≤ c := I.le_max' _ (I.min'_mem hn)
    have sub : I ⊆ Icc a c := fun i hi => mem_Icc.mpr ⟨I.min'_le _ hi,I.le_max' _ hi⟩
    have hh := card_le_card sub
    rw [Nat.card_Icc] at hh
    have hc' : (2:ℝ)*c ≤ k := by exact_mod_cast hc.1
    have hlen : I.card + a ≤ c + 1 := by omega
    have hlen' : (I.card:ℝ)+a ≤ c+1 := by exact_mod_cast hlen
    have hpos : 0 < 2*(1+b) := by linarith
    rw [← sub_le_iff_le_add, le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right hlen' (show 0 ≤ 2*(1+b) by linarith),
      mul_le_mul_of_nonneg_right hc' (show 0 ≤ 1+b by linarith), ha.2]
  · have hI := not_nonempty_iff_eq_empty.mp hn
    subst I
    simp only [card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hb1)) (by positivity)) (by norm_num)


theorem diagonalMass (I : Finset ℕ) (k : ℕ) (b : ℝ) (hk : 1000 ≤ k)
    (hb : 0.9985 ≤ b) (hb1 : b ≤ 1)
    (hs : ∀ i ∈ I, 2*i ≤ k ∧ b*(k:ℝ) - 1 ≤ (1+b)*i) :
    (∑ i ∈ I, 1/((i:ℝ)*((k:ℝ)-i))) ≤
      (1.01*((1-b)/b) + 8.04/(k:ℝ))/(k:ℝ) := by
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hb0 : 0 < b := by linarith
  have hcard := diagonalCard I k b hb0.le hb1 hs
  calc
    _ ≤ ∑ _i ∈ I, 4.02/(k:ℝ)^2 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hc, hlow⟩ := hs i hi
      have hc' : (2:ℝ)*i ≤ k := by exact_mod_cast hc
      have hi0 := Nat.cast_nonneg (α := ℝ) i
      have hi' : 0.498*(k:ℝ) ≤ i := by
        nlinarith [mul_le_mul_of_nonneg_right hb hk0.le, mul_le_mul_of_nonneg_right hb1 hi0]
      have hj' : 0.5*(k:ℝ) ≤ (k:ℝ)-i := by linarith
      have hd : 0 < (i:ℝ)*((k:ℝ)-i) := mul_pos (by linarith) (by linarith)
      rw [div_le_div_iff₀ hd (sq_pos_of_pos hk0)]
      nlinarith [mul_le_mul hi' hj' (by positivity) hi0, sq_nonneg (k:ℝ)]
    _ = (I.card:ℝ) * (4.02/(k:ℝ)^2) := by simp
    _ ≤ ((k:ℝ)*(1-b)/(2*(1+b))+2) * (4.02/(k:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      have hcomp : 4.02*b ≤ 1.01*(2*(1+b)) := by linarith
      have ht := mul_le_mul_of_nonneg_right hcomp (mul_nonneg hk0.le (sub_nonneg.mpr hb1))
      field_simp [hk0.ne', hb0.ne', show 0 < 1+b by linarith]
      nlinarith only [ht]


private theorem radialSum (K : ℕ) (L : ℝ) (hK : (K:ℝ)*0.0001 ≤ L) :
    (∑ k ∈ range (K+1), Real.exp ((k:ℝ)*0.0001)) ≤ 10010*Real.exp L := by
  let h : ℝ := 0.0001
  have he : Real.exp h ≤ 1/(1-h) := Real.exp_bound_div_one_sub_of_interval (by norm_num [h]) (by norm_num [h])
  have hex : Real.exp h ≤ 1.001 := by norm_num [h] at he ⊢; linarith
  have hlo : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hx := geom_sum_mul (Real.exp h) (K+1)
  simp_rw [← Real.exp_nat_mul] at hx
  have hs : 0 ≤ ∑ k ∈ range (K+1), Real.exp ((k:ℝ)*h) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hm := mul_le_mul_of_nonneg_left hlo hs
  rw [hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add] at hm
  have hxL := Real.exp_le_exp.mpr hK
  have hu := mul_le_mul hxL hex (Real.exp_pos h).le (Real.exp_pos L).le
  change (∑ k ∈ range (K+1), Real.exp ((k:ℝ)*h)) ≤ _
  dsimp [h] at hm hu ⊢
  linarith only [hm, hu]

/-- Total reciprocal-log mass before the common mesh-width and prime-density factors. -/
theorem gridMass (K : ℕ) (D : Finset ℕ) (I : ℕ → Finset ℕ) (L b : ℝ)
    (hL : 4600 ≤ L) (hb : 0.9985 ≤ b) (hb1 : b ≤ 1)
    (hK : (K:ℝ)*0.0001 ≤ L) (hD : D ⊆ range (K+1))
    (hlo : ∀ k ∈ D, 0.93*L ≤ (k:ℝ)*0.0001)
    (hs : ∀ k ∈ D, ∀ i ∈ I k, 2*i ≤ k ∧ b*(k:ℝ) - 1 ≤ (1+b)*i) :
    (∑ k ∈ D, Real.exp ((k:ℝ)*0.0001) * ∑ i ∈ I k, 1/((i:ℝ)*((k:ℝ)-i))) ≤
    (10010*Real.exp L) * ((1.01*((1-b)/b) + 8.04*(0.0001/(0.93*L))) *
      (0.0001/(0.93*L))) := by
  let t := 0.0001/(0.93*L)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hb0 : 0 < b := by linarith
  have hterm : 0 ≤ (1.01*((1-b)/b)+8.04*t)*t :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hb1) hb0.le)) (by positivity)) ht
  calc
    _ ≤ ∑ k ∈ D, Real.exp ((k:ℝ)*0.0001) * ((1.01*((1-b)/b)+8.04*t)*t) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := hlo k hk
      have hkr : (1000:ℝ) ≤ k := by linarith
      have hkp : 0 < (k:ℝ) := by linarith
      have hki : (k:ℝ)⁻¹ ≤ t := by
        dsimp [t]
        rw [← one_div, div_le_div_iff₀ hkp (by linarith : 0 < 0.93*L)]
        linarith
      apply (diagonalMass (I k) k b (by exact_mod_cast hkr) hb hb1 (hs k hk)).trans
      simp only [div_eq_mul_inv]
      apply mul_le_mul _ hki (inv_nonneg.mpr hkp.le)
      · exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hb1) (inv_nonneg.mpr hb0.le))) (by positivity)
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hki (by norm_num : (0:ℝ) ≤ 8.04))
    _ = _ := by rw [← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg hD (fun k _ _ => (Real.exp_pos ((k:ℝ)*0.0001)).le)).trans (radialSum K L hK)) hterm


/-- Includes the column mass inflation, the sieve denominator and the discrete edge cost. -/
theorem gridBudget (L b : ℝ) (hL : 4600 ≤ L) (hb : 0.9985 ≤ b) (hb1 : b ≤ 1) :
    (2/0.115) * 1.0001^2 * ((Real.exp 0.0001 - 1)/0.0001)^2 *
      (10010*0.0001/0.93) * (1.01*((1-b)/b)+8.04*(0.0001/(0.93*L))) ≤
    18.94*((1-b)/b)+0.000004 := by
  have hx := Real.exp_bound_div_one_sub_of_interval (x := 0.0001) (by norm_num) (by norm_num)
  have hx0 := Real.add_one_le_exp (0.0001 : ℝ)
  have hr : 0 ≤ (Real.exp 0.0001 - 1)/0.0001 := by apply div_nonneg _ (by norm_num); linarith only [hx0]
  have hr' : (Real.exp 0.0001 - 1)/0.0001 ≤ 1.0002 := by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.0001)]; apply sub_le_iff_le_add.mpr; exact hx.trans (by norm_num)
  have hcoef : (2/0.115:ℝ) * 1.0001^2 * ((Real.exp 0.0001 - 1)/0.0001)^2 *
      (10010*0.0001/0.93) ≤ 18.75 := by
    linarith only [pow_le_pow_left₀ hr hr' 2]
  have ht : 0.0001/(0.93*L) ≤ 0.0001/(0.93*4600) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hb' : 0 ≤ (1-b)/b := div_nonneg (by linarith) (by linarith)
  have hz : 0 ≤ 1.01*((1-b)/b)+8.04*(0.0001/(0.93*L)) := by positivity
  have h := mul_le_mul_of_nonneg_right hcoef hz
  linarith only [h, ht, hb']


/-- Right-closed logarithmic columns, including exact mesh boundaries. -/
noncomputable def logIndex (r : ℕ) : ℕ := ⌈10000 * Real.log r⌉₊ - 1

theorem logIndex_bounds (r : ℕ) (hr : 1 < r) :
    (logIndex r : ℝ)*0.0001 < Real.log r ∧
      Real.log r ≤ ((logIndex r : ℝ)+1)*0.0001 := by
  have hpos : 0 < Real.log (r:ℝ) := Real.log_pos (by exact_mod_cast hr)
  have hx : 0 < 10000 * Real.log (r:ℝ) := by positivity
  have h1 := Nat.le_ceil (10000 * Real.log (r:ℝ))
  have h2 := Nat.ceil_lt_add_one hx.le
  have hn : 1 ≤ ⌈10000 * Real.log (r:ℝ)⌉₊ := Nat.ceil_pos.mpr hx
  unfold logIndex
  rw [Nat.cast_sub hn, Nat.cast_one]
  constructor <;> linarith

theorem representationGrid (N p r q : ℕ) (b : ℝ) (hr : r.Prime) (hq : q.Prime)
    (hn : p+r*q=N) (hrq : r < q) (hang : (q:ℝ)^b < r)
    (hcut : (N:ℝ)^(0.47:ℝ) ≤ r) (hL : 4600 ≤ Real.log N) (hb : 0.9985 ≤ b) :
    let i := logIndex r
    let j := logIndex q
    let k := i+j
    2*i ≤ k ∧ b*(k:ℝ)-1 ≤ (1+b)*i ∧
      0.93*Real.log N ≤ (k:ℝ)*0.0001 ∧ (k:ℝ)*0.0001 ≤ Real.log N ∧
      0.46*Real.log N ≤ (i:ℝ)*0.0001 ∧ ((j:ℝ)+1)*0.0001 ≤ 0.55*Real.log N := by
  dsimp only
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hprod : r*q ≤ N := by omega
  have hprod' : (r:ℝ)*(q:ℝ) ≤ N := by exact_mod_cast hprod
  have hn0 : 0 < (N:ℝ) := lt_of_lt_of_le (mul_pos hr0 hq0) hprod'
  have hlogs := Real.log_le_log (mul_pos hr0 hq0) hprod'
  rw [Real.log_mul hr0.ne' hq0.ne'] at hlogs
  have ha := Real.log_lt_log (Real.rpow_pos_of_pos hq0 _) hang
  have hlow := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hcut
  rw [Real.log_rpow hq0] at ha
  rw [Real.log_rpow hn0] at hlow
  have horder := Real.log_lt_log hr0 (show (r:ℝ) < q by exact_mod_cast hrq)
  obtain ⟨hi,hi'⟩ := logIndex_bounds r hr.one_lt
  obtain ⟨hj,hj'⟩ := logIndex_bounds q hq.one_lt
  have hsec := cellIndexSector (logIndex r) (logIndex q)
    (10000*Real.log r) (10000*Real.log q) b
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by nlinarith only [ha]) (by linarith)
  obtain ⟨hij,hang'⟩ := hsec
  push_cast
  exact ⟨by omega, by nlinarith only [hang'], by linarith, by linarith, by linarith, by linarith⟩


open scoped Classical

/-- Distinct small-factor source primes are bounded by the image of a finite rectangle. -/
theorem smallFactorSources (N : ℕ) (b : ℝ) (hN : 1 ≤ N) (hb : 0.9985 ≤ b) :
    let bad := (Ico 2 N).filter fun p => p.Prime ∧ ∃ r q : ℕ,
      r.Prime ∧ q.Prime ∧ r < q ∧ p+r*q=N ∧ (q:ℝ)^b < r ∧ (r:ℝ) < (N:ℝ)^(0.47:ℝ)
    (bad.card:ℝ) ≤ (N:ℝ)^(0.942:ℝ) := by
  classical
  intro bad
  let A := (N:ℝ)^(0.47:ℝ)
  let B := (N:ℝ)^(0.472:ℝ)
  let box := (Icc 1 ⌊A⌋₊) ×ˢ (Icc 1 ⌊B⌋₊)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  have hsub : bad ⊆ box.image (fun z : ℕ × ℕ => N - z.1*z.2) := by
    intro p hp
    obtain ⟨_, _, r,q,hr,hq,_,he,hang,hrA⟩ := mem_filter.mp hp
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have ha := Real.log_lt_log (Real.rpow_pos_of_pos hq0 _) (lt_trans hang hrA)
    rw [Real.log_rpow hq0, Real.log_rpow hn0] at ha
    have hscaled : 0.47*Real.log N ≤ b*(0.472*Real.log N) := by
      nlinarith [mul_nonneg (show 0 ≤ b-0.9985 by linarith) (Real.log_nonneg hn1),
        Real.log_nonneg hn1]
    have hqlog := (mul_lt_mul_iff_right₀ hb0).mp (ha.trans_le hscaled)
    have hqB : (q:ℝ) ≤ B := by
      apply (Real.log_le_log_iff hq0 (Real.rpow_pos_of_pos hn0 _)).mp
      simpa [B, Real.log_rpow hn0] using hqlog.le
    exact mem_image.mpr ⟨(r,q), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hr.pos,Nat.le_floor hrA.le⟩,
       mem_Icc.mpr ⟨hq.pos,Nat.le_floor hqB⟩⟩, by dsimp; omega⟩
  have hc := (card_le_card hsub).trans card_image_le
  have hsize : box.card = ⌊A⌋₊ * ⌊B⌋₊ := by simp [box, Nat.card_Icc]
  rw [hsize] at hc
  calc
    _ ≤ (⌊A⌋₊:ℝ) * (⌊B⌋₊:ℝ) := by exact_mod_cast hc
    _ ≤ A*B := mul_le_mul (Nat.floor_le (Real.rpow_nonneg hn0.le _))
      (Nat.floor_le (Real.rpow_nonneg hn0.le _)) (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)
    _ = _ := by unfold A B; rw [← Real.rpow_add hn0]; norm_num

/-- Absorb the full polynomial modulus-and-grid error uniformly from the frozen cutoff. -/
theorem normalizedSieveError (L : ℝ) (hL : 4600 ≤ L) :
    2000000000000 * L^6 * Real.exp (-(0.04*L)) ≤ 0.000000001 := by
  have h0 : 0 ≤ L := by linarith
  have h := Real.pow_div_factorial_le_exp (0.04*L) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.04) h0) 50
  have h44 : (4600:ℝ)^44 ≤ L^44 := pow_le_pow_left₀ (by norm_num) hL 44
  have hcoeff : (2000000000000000000000:ℝ) ≤
      (0.04:ℝ)^50 * 4600^44 / (Nat.factorial 50 : ℝ) := by norm_num [Nat.factorial]
  have hscaled : 2000000000000000000000 * L^6 ≤ (0.04*L)^50 / (Nat.factorial 50 : ℝ) := calc
    _ ≤ ((0.04:ℝ)^50 * 4600^44 / (Nat.factorial 50 : ℝ))*L^6 :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ ≤ ((0.04:ℝ)^50 * L^44 / (Nat.factorial 50 : ℝ))*L^6 := by gcongr
    _ = _ := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hscaled.trans h]


theorem cutoffBudget (L : ℝ) (hL : 4600 ≤ L) :
    L^2 * (Real.exp (-(0.885*L)) + Real.exp (-(0.058*L))) ≤ 0.000000001 := by
  have h0 : 0 ≤ L := by linarith
  have h1 : 1 ≤ L^4 := one_le_pow₀ (by linarith) 
  have hpoly : 2*L^2 ≤ 2000000000000*L^6 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg L), sq_nonneg (L^3)]
  have hA : Real.exp (-(0.885*L)) ≤ Real.exp (-(0.04*L)) := Real.exp_le_exp.mpr (by linarith)
  have hB : Real.exp (-(0.058*L)) ≤ Real.exp (-(0.04*L)) := Real.exp_le_exp.mpr (by linarith)
  apply le_trans _ (normalizedSieveError L hL)
  calc
    _ ≤ L^2 * (Real.exp (-(0.04*L))+Real.exp (-(0.04*L))) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (sq_nonneg _)
    _ = (2*L^2)*Real.exp (-(0.04*L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le


/-- Sum the actual rectangle error coefficient over a finite set of mesh cells. -/
theorem gridRemainder (cells : Finset (ℕ × ℕ)) (L : ℝ) (z K : ℕ) (hL : 4600 ≤ L)
    (hz : (z:ℝ) ≤ Real.exp (0.115*L)) (hK : (K:ℝ)*0.0001 ≤ L)
    (hs : ∀ c ∈ cells, c.1+c.2 ≤ K) :
    (∑ c ∈ cells, 324*(z:ℝ)^4*L^2 *
      (Real.sqrt (Real.exp (((c.1:ℝ)+1)*0.0001)) *
       Real.sqrt (Real.exp (((c.2:ℝ)+1)*0.0001)))) ≤
    0.000000001 * Real.exp L / L^2 := by
  have h0 : 0 < L := by linarith
  have h4 : (z:ℝ)^4 ≤ Real.exp (0.46*L) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hz 4
    rw [← Real.exp_nat_mul] at h
    convert h using 2 <;> norm_num <;> ring
  have hmesh : Real.exp 0.0001 ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.0001) (by norm_num)).trans (by norm_num)
  have hsub : cells ⊆ range (K+1) ×ˢ range (K+1) := by
    intro c hc
    have := hs c hc
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hc : (cells.card:ℝ) ≤ (10002*L)^2 := by
    have hh := card_le_card hsub
    simp only [card_product, card_range] at hh
    calc
      _ ≤ ((K:ℝ)+1)^2 := by simpa [pow_two] using (show (cells.card:ℝ) ≤ ((K:ℝ)+1)*((K:ℝ)+1) by exact_mod_cast hh)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc
    _ ≤ ∑ _c ∈ cells, 648*L^2*Real.exp (0.96*L) := by
      apply sum_le_sum
      intro c hcin
      have hsum : (c.1:ℝ)+c.2 ≤ K := by exact_mod_cast hs c hcin
      rw [← Real.exp_half, ← Real.exp_half, ← Real.exp_add]
      have he : Real.exp (((((c.1:ℝ)+1)*0.0001)/2) + (((c.2:ℝ)+1)*0.0001)/2) ≤
          Real.exp (0.5*L)*2 := calc
        _ ≤ Real.exp (0.5*L+0.0001) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hmesh (Real.exp_pos _).le
      have h := mul_le_mul h4 he (Real.exp_pos _).le (Real.exp_pos _).le
      have heq : Real.exp (0.46*L)*Real.exp (0.5*L) = Real.exp (0.96*L) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L), congrArg (fun x : ℝ => L^2*x) heq]
    _ ≤ (10002*L)^2 * (648*L^2*Real.exp (0.96*L)) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (sq_pos_of_pos h0)]
      have heq : Real.exp (0.96*L) = Real.exp (-(0.04*L))*Real.exp L := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have h := mul_le_mul_of_nonneg_right (normalizedSieveError L hL) (Real.exp_pos L).le
      nlinarith only [h, show 0 ≤ L^6*Real.exp (-(0.04*L))*Real.exp L by positivity]

end AngularExclusion

open Finset
namespace AngularExclusion
noncomputable section

private theorem unitClass {m n : ℕ} [NeZero m] (hn : n.Coprime m) (a : (ZMod m)ˣ) :
    ZMod.unitOfCoprime n hn = a ↔ Nat.ModEq m n (a : ZMod m).val := by
  rw [← Units.val_inj, ← ZMod.natCast_eq_natCast_iff]
  simp

/-- Ordinary congruence-class estimates for the two columns imply an upper bound for
    their large prime complements, including the error of the whole Selberg square. -/
theorem primeRectangleUpper {R Q : Type*} [Fintype R] [Fintype Q]
    (N z : ℕ) (he : Even N) (hN : N ≠ 0) (hz : 1 ≤ z)
    (r : R → ℕ) (q : Q → ℕ)
    (hr : ∀ x, (r x).Prime ∧ z^2 < r x) (hq : ∀ y, (q y).Prime ∧ z^2 < q y)
    (w : R → ℝ) (v : Q → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (E₁ E₂ : ℝ) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hclassR : ∀ m : ℕ, 1 ≤ m → m ≤ z^2 → N.Coprime m → ∃ c : ℝ,
      ∀ a : ℕ, a.Coprime m → |(∑ x, if Nat.ModEq m (r x) a then w x else 0) - c| ≤ E₁)
    (hclassQ : ∀ m : ℕ, 1 ≤ m → m ≤ z^2 → N.Coprime m → ∃ c : ℝ,
      ∀ a : ℕ, a.Coprime m → |(∑ y, if Nat.ModEq m (q y) a then v y else 0) - c| ≤ E₂) :
    let k := fun xy : R × Q => ((N:ℤ) - (r xy.1*q xy.2 : ℕ)).natAbs
    let S := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    (∑ xy : R × Q, if (k xy).Prime ∧ z < k xy then w xy.1 * v xy.2 else 0) ≤
      ((∑ x, w x)*(∑ y, v y)) * (2*S)/Real.log ((z:ℝ)+1) +
      4*(z:ℝ)^4*E₁*E₂ := by
  classical
  intro k S
  let X := (∑ x, w x)*(∑ y, v y)
  have hX : 0 ≤ X := mul_nonneg (sum_nonneg fun x _ => hw x) (sum_nonneg fun y _ => hv y)
  have h := primeSieveFromLcmErrors N z he hz k (fun xy => w xy.1*v xy.2)
    (fun xy => mul_nonneg (hw _) (hv _)) X (4*(z:ℝ)^2*E₁*E₂) (by positivity)
  have hrem : ∀ d ∈ siftSupport N z, ∀ e ∈ siftSupport N z,
      |(∑ xy, if d.lcm e ∣ k xy then w xy.1*v xy.2 else 0) - X*(1/((d.lcm e).totient:ℝ))|
        ≤ 4*(z:ℝ)^2*E₁*E₂ := by
    intro d hd e hmem
    have hd' := mem_filter.mp hd
    have he' := mem_filter.mp hmem
    have hmdiv := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd'.1) (Nat.dvd_of_mem_divisors he'.1)
    let m := d.lcm e
    have hm : 0 < m := Nat.lcm_pos (Nat.pos_of_mem_divisors hd'.1) (Nat.pos_of_mem_divisors he'.1)
    have hmul : m ∣ d*e := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have hbound : m ≤ z^2 := (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd'.1)
      (Nat.pos_of_mem_divisors he'.1)) hmul).trans (by simpa [pow_two] using Nat.mul_le_mul hd'.2 he'.2)
    have hcop : (sieveProduct N z).Coprime N := Nat.Coprime.prod_left fun p hp =>
      (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
    have hn : N.Coprime m := (hcop.coprime_dvd_left hmdiv).symm
    let _ : NeZero m := ⟨hm.ne'⟩
    have hrc (x : R) := (hr x).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (hbound.trans_lt (hr x).2))
    have hqc (y : Q) := (hq y).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (hbound.trans_lt (hq y).2))
    obtain ⟨c,hc⟩ := hclassR m hm hbound hn
    obtain ⟨c',hc'⟩ := hclassQ m hm hbound hn
    have pair := rectangleDivisorError N m hn r q hrc hqc w v c c' E₁ E₂
      (fun a => by simpa only [unitClass] using hc (a : ZMod m).val (ZMod.val_coe_unit_coprime a))
      (fun a => by simpa only [unitClass] using hc' (a : ZMod m).val (ZMod.val_coe_unit_coprime a))
    have hphi : (m.totient:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast (Nat.totient_le m).trans hbound
    simpa only [Fintype.sum_prod_type, mul_one_div, k, X] using
      pair.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi (by norm_num : (0:ℝ) ≤ 4)) hE₁) hE₂)
  have hden := sieveDenominatorLog z N hN he
  let G := ∑ d ∈ ((Icc 1 z).filter (fun d => d.Coprime N)).filter Squarefree,
    ∏ p ∈ d.primeFactors, 1/((p:ℝ)-2)
  change Real.log ((z:ℝ)+1) ≤ (2*S)*G at hden
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hlog : 0 < Real.log ((z:ℝ)+1) := Real.log_pos (by linarith)
  have hG : 0 < G := by
    rw [show G = _ from (normalizerEq N z he).symm]
    exact OAI.Problem337.SelbergOptimal.normalizer_pos _ hz
  apply (h hrem).trans
  apply add_le_add
  · change X/G ≤ X*(2*S)/_
    rw [div_le_div_iff₀ hG hlog]
    nlinarith only [mul_le_mul_of_nonneg_left hden hX]
  · apply le_of_eq; ring


def columnFactor (R Y : ℝ) := (Y-R)/Real.log R
def columnWeight (R : ℝ) (p : ℕ) := Real.log p/Real.log R

structure ColumnConditions (N z : ℕ) (R Y L : ℝ) : Prop where
  positive : 0 < R
  mesh : Y = R * Real.exp 0.0001
  lowerLog : 0.46*L ≤ Real.log R
  upperLog : Real.log Y ≤ L
  threshold : (z:ℝ)^2 ≤ R
  endpoint : ∀ m : ℕ, 1 ≤ m → m ≤ z^2 → N.Coprime m → ∀ a : ℕ, a.Coprime m →
    ∀ x ∈ ({R,Y} : Finset ℝ),
      |thetaClass m a x - x/m.totient| ≤ 2*Real.sqrt x*(Real.log x)^2

private theorem columnEstimates {N z : ℕ} {R Y L : ℝ} (hL : 4600 ≤ L) (hz : 1 ≤ z)
    (h : ColumnConditions N z R Y L) :
    (∀ p : primeColumn R Y, p.val.Prime ∧ z^2 < p.val) ∧
    (∀ p : primeColumn R Y, 1 ≤ columnWeight R p.val) ∧
    (∑ p : primeColumn R Y, columnWeight R p.val) ≤ 1.0001 * columnFactor R Y ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ z^2 → N.Coprime m → ∃ c : ℝ, ∀ a : ℕ, a.Coprime m →
      |(∑ p : primeColumn R Y, if Nat.ModEq m p.val a then columnWeight R p.val else 0) - c|
        ≤ 9*L*Real.sqrt Y) := by
  have hlog : 0 < Real.log R := by linarith [h.lowerLog]
  have hRY : R ≤ Y := by rw [h.mesh]; exact le_mul_of_one_le_right h.positive.le (Real.one_le_exp (by norm_num))
  have hmem (p : primeColumn R Y) : R < p.val := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp p.property).1).1
  refine ⟨fun p => ⟨(mem_filter.mp p.property).2, ?_⟩,fun p => ?_,?_,?_⟩
  · exact_mod_cast h.threshold.trans_lt (hmem p)
  · exact (one_le_div hlog).mpr (Real.log_le_log h.positive (hmem p).le)
  · apply actualColumnTotalUpper R Y L hL h.positive h.mesh h.lowerLog h.upperLog
    simpa using h.endpoint 1 le_rfl (by simpa using Nat.one_le_pow 2 z hz) (by simp) 0 (by simp)
  · intro m hm hmz hNm
    refine ⟨((Y-R)/m.totient)/Real.log R, fun a ha => ?_⟩
    exact actualColumnClassError m a R Y L h.positive hRY h.lowerLog h.upperLog (by linarith)
      (h.endpoint m hm hmz hNm a ha)

def primeComplement (N r q : ℕ) := ((N:ℤ) - (r*q:ℕ)).natAbs

theorem actualRectangleCount (N z : ℕ) (he : Even N) (hN : N ≠ 0) (hz : 1 ≤ z)
    (R Y T U L : ℝ) (hL : 4600 ≤ L)
    (hR : ColumnConditions N z R Y L) (hT : ColumnConditions N z T U L) :
    let S := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let pairs := (primeColumn R Y ×ˢ primeColumn T U).filter fun xy =>
      (primeComplement N xy.1 xy.2).Prime ∧ z < primeComplement N xy.1 xy.2
    (pairs.card:ℝ) ≤ (1.0001^2 * columnFactor R Y * columnFactor T U) * (2*S) /
      Real.log ((z:ℝ)+1) + 324*(z:ℝ)^4*L^2 * (Real.sqrt Y * Real.sqrt U) := by
  classical
  intro S pairs
  obtain ⟨hr,hw,hwr,her⟩ := columnEstimates hL hz hR
  obtain ⟨hq,hv,hvq,heq⟩ := columnEstimates hL hz hT
  have h0 : 0 ≤ L := by linarith
  let w := fun p : primeColumn R Y => columnWeight R p.val
  let v := fun p : primeColumn T U => columnWeight T p.val
  have hw0 : ∀ p, 0 ≤ w p := fun p => zero_le_one.trans (hw p)
  have hv0 : ∀ p, 0 ≤ v p := fun p => zero_le_one.trans (hv p)
  have sieve := primeRectangleUpper N z he hN hz Subtype.val Subtype.val hr hq w v hw0 hv0
    (9*L*Real.sqrt Y) (9*L*Real.sqrt U) (by positivity) (by positivity) her heq
  dsimp only at sieve
  apply le_trans _ (le_trans sieve ?_)
  · let good := fun r q => (primeComplement N r q).Prime ∧ z < primeComplement N r q
    have hc : (pairs.card:ℝ) = ∑ xy : primeColumn R Y × primeColumn T U,
        if good xy.1.val xy.2.val then (1:ℝ) else 0 := by
      change (((primeColumn R Y ×ˢ primeColumn T U).filter _).card:ℝ) = _
      rw [← sum_boole, sum_product, Fintype.sum_prod_type]
      rw [sum_coe_sort (primeColumn R Y) (fun r => ∑ q : primeColumn T U, if good r q.val then (1:ℝ) else 0)]
      apply sum_congr rfl
      intro r _
      exact (sum_coe_sort (primeColumn T U) (fun q => if good r q then (1:ℝ) else 0)).symm
    rw [hc]
    apply sum_le_sum
    intro xy _
    change (if good _ _ then (1:ℝ) else 0) ≤ (if good _ _ then w xy.1*v xy.2 else 0)
    split_ifs
    · exact one_le_mul_of_one_le_of_one_le (hw _) (hv _)
    · exact le_rfl
  · have hS : 0 ≤ S := prod_nonneg fun p hp => by
      have ht : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    have hcmp := mul_le_mul hwr hvq (sum_nonneg fun p _ => hv0 p)
      ((sum_nonneg fun p _ => hw0 p).trans hwr)
    have hprod : (∑ p, w p)*(∑ p, v p) ≤ 1.0001^2 * columnFactor R Y * columnFactor T U :=
      hcmp.trans_eq (by ring)
    apply add_le_add
    · apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by positivity))
      apply Real.log_nonneg
      linarith [Nat.cast_nonneg (α := ℝ) z]
    · exact le_of_eq (by ring)

end
end AngularExclusion


namespace AngularExclusion
open Finset
open scoped Classical
noncomputable section

def edge (i : ℕ) := Real.exp ((i:ℝ)*0.0001)

def cellsFor (L b : ℝ) : Finset (ℕ × ℕ) :=
  let K := ⌊10000*L⌋₊
  (range (K+1) ×ˢ range (K+1)).filter fun (i,j) =>
    i+j ≤ K ∧ i ≤ j ∧ b*((i:ℝ)+j)-1 ≤ (1+b)*i ∧
    0.93*L ≤ ((i:ℝ)+j)*0.0001 ∧ 0.46*L ≤ (i:ℝ)*0.0001 ∧ ((j:ℝ)+1)*0.0001 ≤ 0.55*L

def cellPairs (N z : ℕ) (c : ℕ × ℕ) :=
  (primeColumn (edge c.1) (edge (c.1+1)) ×ˢ primeColumn (edge c.2) (edge (c.2+1))).filter
    fun xy => (primeComplement N xy.1 xy.2).Prime ∧ z < primeComplement N xy.1 xy.2

private theorem primeInColumn {p : ℕ} (hp : p.Prime) :
    p ∈ primeColumn (edge (logIndex p)) (edge (logIndex p+1)) := by
  obtain ⟨hl,hu⟩ := logIndex_bounds p hp.one_lt
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ?_,Nat.le_floor ?_⟩,hp⟩
  · exact (Real.exp_lt_exp.mpr hl).trans_eq (Real.exp_log hpos)
  · simpa [edge,Real.exp_log hpos] using Real.exp_le_exp.mpr hu

theorem sourceCountReduction (N z : ℕ) (b : ℝ) (hL : 4600 ≤ Real.log N) (hb : 0.9985 ≤ b) :
    let bad := (Ico 2 N).filter fun p => p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧
      r<q ∧ p+r*q=N ∧ (q:ℝ)^b < r
    (bad.card:ℝ) ≤ z + (N:ℝ)^(0.942:ℝ) +
      ∑ c ∈ cellsFor (Real.log N) b, ((cellPairs N z c).card:ℝ) := by
  intro bad
  let small := (Ico 2 N).filter fun p => p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧
    r<q ∧ p+r*q=N ∧ (q:ℝ)^b < r ∧ (r:ℝ)<(N:ℝ)^(0.47:ℝ)
  let C := cellsFor (Real.log N) b
  let sources := fun c => (cellPairs N z c).image (fun xy => N-xy.1*xy.2)
  have hn : 1 ≤ N := by
    by_contra! h
    have : N=0 := by omega
    norm_num [this] at hL
  have hsub : bad ⊆ (Icc 1 z ∪ small) ∪ C.biUnion sources := by
    intro p hp
    obtain ⟨hi,hp',r,q,hr,hq,hrq,he,hang⟩ := mem_filter.mp hp
    by_cases hz : p ≤ z
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp'.pos,hz⟩))
    by_cases hcut : (r:ℝ)<(N:ℝ)^(0.47:ℝ)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hp',r,q,hr,hq,hrq,he,hang,hcut⟩))
    apply mem_union_right
    apply mem_biUnion.mpr
    let i := logIndex r
    let j := logIndex q
    obtain ⟨hij,ha,hlo,hhi,hrlo,hqhi⟩ := representationGrid N p r q b hr hq he hrq hang (le_of_not_gt hcut) hL hb
    have hK : i+j ≤ ⌊10000*Real.log N⌋₊ := Nat.le_floor (by change (↑(logIndex r + logIndex q):ℝ) ≤ _; linarith only [hhi])
    have hij' : i ≤ j := by change 2*i ≤ i+j at hij; omega
    refine ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩,hK,hij',by simpa [i,j] using ha, by simpa [i,j] using hlo, hrlo,hqhi⟩, ?_⟩
    have hc : primeComplement N r q = p := by
      unfold primeComplement
      rw [← he, Nat.cast_add, add_sub_cancel_right, Int.natAbs_natCast]
    exact mem_image.mpr ⟨(r,q), mem_filter.mpr ⟨mem_product.mpr ⟨primeInColumn hr,primeInColumn hq⟩,
      hc ▸ hp', hc ▸ lt_of_not_ge hz⟩, by dsimp; omega⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hs := card_union_le (Icc 1 z) small
  have hu := card_biUnion_le (s := C) (t := sources)
  have hu' : (C.biUnion sources).card ≤ ∑ c ∈ C, (cellPairs N z c).card :=
    hu.trans (sum_le_sum fun c _ => card_image_le)
  have hnat : bad.card ≤ z + small.card + ∑ c ∈ C, (cellPairs N z c).card := by
    simp [Nat.card_Icc] at hs
    omega
  have hr : (bad.card:ℝ) ≤ z + (small.card:ℝ) + ∑ c ∈ C, ((cellPairs N z c).card:ℝ) := by exact_mod_cast hnat
  exact hr.trans (by gcongr; exact smallFactorSources N b hn hb)

def meshMass (i : ℕ) := columnFactor (edge i) (edge (i+1))

private theorem meshMassEq (i : ℕ) :
    meshMass i = ((Real.exp 0.0001-1)/0.0001)*edge i/(i:ℝ) := by
  simp only [meshMass,columnFactor,edge,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    Real.exp_add,Real.log_exp]
  ring

theorem actualGridMass (L b : ℝ) (hL : 4600 ≤ L) (hb : 0.9985 ≤ b) (hb1 : b ≤ 1) :
    (∑ c ∈ cellsFor L b, meshMass c.1 * meshMass c.2) ≤
    ((Real.exp 0.0001-1)/0.0001)^2 * (10010*Real.exp L) *
    ((1.01*((1-b)/b)+8.04*(0.0001/(0.93*L))) * (0.0001/(0.93*L))) := by
  let C := cellsFor L b
  let K := ⌊10000*L⌋₊
  let f := fun c : ℕ × ℕ => c.1+c.2
  let D := C.image f
  let F := fun k => C.filter (fun c => f c = k)
  let I := fun k => (F k).image Prod.fst
  have hK : (K:ℝ)*0.0001 ≤ L := by
    have ht := Nat.floor_le (show 0 ≤ 10000*L by linarith)
    dsimp [K]; linarith
  have hD : D ⊆ range (K+1) := by
    intro k hk
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hc).2.1)
  have hlo : ∀ k ∈ D, 0.93*L ≤ (k:ℝ)*0.0001 := by
    intro k hk
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
    simpa [f] using (mem_filter.mp hc).2.2.2.2.1
  have hs : ∀ k ∈ D, ∀ i ∈ I k, 2*i ≤ k ∧ b*(k:ℝ)-1 ≤ (1+b)*i := by
    intro k _ i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    obtain ⟨hc,hck⟩ := mem_filter.mp hc
    obtain ⟨_,hij,ha,_⟩ := (mem_filter.mp hc).2
    dsimp [f] at hck
    exact ⟨by omega,by simpa [← hck] using ha⟩
  let A := (Real.exp 0.0001-1)/0.0001
  have hf (k : ℕ) : (∑ c ∈ F k, meshMass c.1 * meshMass c.2) =
      A^2 * (Real.exp ((k:ℝ)*0.0001) * ∑ i ∈ I k, 1/((i:ℝ)*((k:ℝ)-i))) := by
    unfold I
    rw [sum_image]
    · simp_rw [mul_sum]
      apply sum_congr rfl
      intro c hc
      have he : c.1+c.2 = k := (mem_filter.mp hc).2
      rw [← he,Nat.cast_add,add_sub_cancel_left,add_mul,Real.exp_add,meshMassEq,meshMassEq]
      dsimp [edge,A]
      ring
    · intro c hc d hd he
      have h1 : c.1+c.2=k := (mem_filter.mp hc).2
      have h2 : d.1+d.2=k := (mem_filter.mp hd).2
      exact Prod.ext he (by change c.1=d.1 at he; omega)
  have heq : (∑ c ∈ C, meshMass c.1*meshMass c.2) =
      A^2 * ∑ k ∈ D, Real.exp ((k:ℝ)*0.0001) * ∑ i ∈ I k, 1/((i:ℝ)*((k:ℝ)-i)) := by
    rw [← sum_fiberwise_of_maps_to (fun c hc => (mem_image_of_mem f hc : f c ∈ D))]
    rw [mul_sum]
    exact sum_congr rfl (fun k _ => hf k)
  rw [heq]
  exact (mul_le_mul_of_nonneg_left (gridMass K D I L b hL hb hb1 hK hD hlo hs) (sq_nonneg A)).trans_eq
    (by dsimp [A]; ring)

theorem actualMainBudget (L b S den : ℝ) (hL : 4600 ≤ L) (hb : 0.9985 ≤ b) (hb1 : b ≤ 1)
    (hS : 0 ≤ S) (hd : 0.115*L ≤ den) :
    (∑ c ∈ cellsFor L b, (1.0001^2*meshMass c.1*meshMass c.2)*(2*S)/den) ≤
    (18.94*((1-b)/b)+0.000004)*S*Real.exp L/L^2 := by
  have h0 : 0 < L := by linarith
  let A := (Real.exp 0.0001-1)/0.0001
  let B := 1.01*((1-b)/b)+8.04*(0.0001/(0.93*L))
  have hB : 0 ≤ B := by
    dsimp [B]
    have := sub_nonneg.mpr hb1
    have : 0 < b := by linarith
    positivity
  have hd0 : 0 < den := by linarith
  have fac : 0 ≤ 1.0001^2*(2*S)/den := by positivity
  have hmass := mul_le_mul_of_nonneg_left (actualGridMass L b hL hb hb1) fac
  have hg := gridBudget L b hL hb hb1
  change (2/0.115)*1.0001^2*A^2*(10010*0.0001/0.93)*B ≤ _ at hg
  calc
    _ = (1.0001^2*(2*S)/den) * (∑ c ∈ cellsFor L b, meshMass c.1*meshMass c.2) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ _ := hmass
    _ ≤ (1.0001^2*(2*S)/(0.115*L))*(A^2*(10010*Real.exp L)*(B*(0.0001/(0.93*L)))) := by
      apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)
      change 0 ≤ A^2*(10010*Real.exp L)*(B*(0.0001/(0.93*L)))
      positivity
    _ = ((2/0.115)*1.0001^2*A^2*(10010*0.0001/0.93)*B) * (S*Real.exp L/L^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hg (show 0 ≤ S*Real.exp L/L^2 by positivity)).trans_eq (by ring)

def EndpointInput : Prop :=
  ∀ (x : ℝ) (m a : ℕ), 100 ≤ x → 4 ≤ Real.log x → 1 ≤ m → m ≠ 2 → (m:ℝ) ≤ x →
    a.Coprime m → |thetaClass m a x - x/m.totient| ≤ 2*Real.sqrt x*(Real.log x)^2

def sieveCut (L : ℝ) := ⌊Real.exp (0.115*L)⌋₊

theorem meshConditions (input : EndpointInput) (N : ℕ) (he : Even N) (L : ℝ) (i : ℕ)
    (hL : 4600 ≤ L) (hl : 0.46*L ≤ (i:ℝ)*0.0001) (hu : ((i:ℝ)+1)*0.0001 ≤ L) :
    ColumnConditions N (sieveCut L) (edge i) (edge (i+1)) L := by
  have h0 : 0 ≤ L := by linarith
  have hz : (sieveCut L:ℝ)^2 ≤ edge i := calc
    _ ≤ (Real.exp (0.115*L))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) _
    _ = Real.exp (2*(0.115*L)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hmono : edge i ≤ edge (i+1) := by apply Real.exp_le_exp.mpr; push_cast; linarith
  refine ⟨Real.exp_pos _,by simp [edge,add_mul,Real.exp_add],by simpa [edge] using hl,
    by simpa [edge] using hu,hz,?_⟩
  intro m hm hmz hn a ha x hx
  have hxlo : edge i ≤ x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · rfl
    · exact hmono
  have hw : 4 ≤ Real.log x := by
    have ht := Real.log_le_log (Real.exp_pos _) hxlo
    simp only [edge,Real.log_exp] at ht
    linarith
  have hx100 : 100 ≤ x := by
    have ht := Real.add_one_le_exp ((i:ℝ)*0.0001)
    change Real.exp _ ≤ _ at hxlo
    linarith
  apply input x m a hx100 hw hm _ _ ha
  · rintro rfl
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he) (dvd_refl _) hn
  · exact (show (m:ℝ) ≤ (sieveCut L:ℝ)^2 by exact_mod_cast hmz).trans (hz.trans hxlo)

theorem assembledBound (input : EndpointInput) (N : ℕ) (b : ℝ) (he : Even N)
    (hL : 4600 ≤ Real.log N) (hb : 1997/2000 ≤ b) (hb' : b ≤ 2499/2500) :
    let S := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let bad := (Ico 2 N).filter fun p => p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r<q ∧
      p+r*q=N ∧ (q:ℝ)^b < r
    (bad.card:ℝ) ≤ (20*(1-b)/b+1/10000)*S*(N:ℝ)/(Real.log N)^2 := by
  intro S bad
  let L := Real.log (N:ℝ)
  let z := sieveCut L
  let C := cellsFor L b
  have hN : N ≠ 0 := by rintro rfl; norm_num at hL
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL' : 4600 ≤ L := hL
  have h0 : 0 < L := by linarith
  have hb0 : 0.9985 ≤ b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hz : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (by positivity))
  have hz' : (z:ℝ) ≤ Real.exp (0.115*L) := Nat.floor_le (Real.exp_pos _).le
  have hden : 0.115*L ≤ Real.log ((z:ℝ)+1) := by
    have ht := Real.log_le_log (Real.exp_pos (0.115*L)) (Nat.lt_floor_add_one _).le
    simpa [z,sieveCut] using ht
  have hs1 : 1 ≤ S := by
    apply one_le_prod₀
    intro p hp
    have ht : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith : (0:ℝ) < p-2)]
    linarith
  let main := fun c : ℕ × ℕ => (1.0001^2*meshMass c.1*meshMass c.2)*(2*S)/Real.log ((z:ℝ)+1)
  let err := fun c : ℕ × ℕ => 324*(z:ℝ)^4*L^2 *
      (Real.sqrt (edge (c.1+1)) * Real.sqrt (edge (c.2+1)))
  have hcell (c : ℕ × ℕ) (hc : c ∈ C) : ((cellPairs N z c).card:ℝ) ≤ main c + err c := by
    obtain ⟨_,hij,_,_,hi,hj⟩ := (mem_filter.mp hc).2
    have hij' : (c.1:ℝ) ≤ c.2 := by exact_mod_cast hij
    exact actualRectangleCount N z he hN hz _ _ _ _ L hL'
      (meshConditions input N he L c.1 hL' hi (by linarith))
      (meshConditions input N he L c.2 hL' (by linarith) (by linarith))
  have hm : (∑ c ∈ C, main c) ≤ (18.94*((1-b)/b)+0.000004)*S*Real.exp L/L^2 :=
    actualMainBudget L b S _ hL' hb0 hb1 (by linarith) hden
  have herr : (∑ c ∈ C, err c) ≤ 0.000000001*Real.exp L/L^2 := by
    have hk : (⌊10000*L⌋₊:ℝ)*0.0001 ≤ L := by linarith [Nat.floor_le (show 0 ≤ 10000*L by positivity)]
    simpa [err,edge] using gridRemainder C L z _ hL' hz' hk (fun c hc => (mem_filter.mp hc).2.1)
  have hcut : (z:ℝ)+(N:ℝ)^(0.942:ℝ) ≤ 0.000000001*Real.exp L/L^2 := by
    rw [Real.rpow_def_of_pos hn0]
    change (z:ℝ)+Real.exp (L*0.942) ≤ _
    rw [le_div_iff₀ (sq_pos_of_pos h0)]
    have h := mul_le_mul_of_nonneg_right (cutoffBudget L hL') (Real.exp_pos L).le
    rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add,
      show -(0.885*L)+L = 0.115*L by ring, show -(0.058*L)+L = L*0.942 by ring] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hz' (sq_nonneg L)]
  have hc := sum_le_sum hcell
  rw [sum_add_distrib] at hc
  have hcount := sourceCountReduction N z b hL hb0
  change (bad.card:ℝ) ≤ (z:ℝ)+(N:ℝ)^0.942 + ∑ c ∈ C, ((cellPairs N z c).card:ℝ) at hcount
  have hsum := hcount.trans (add_le_add hcut (hc.trans (add_le_add hm herr)))
  have hexp : Real.exp L = N := Real.exp_log hn0
  rw [hexp] at hsum
  have hscale : 0 ≤ (N:ℝ)/L^2 := by positivity
  have hbpos : 0 ≤ (1-b)/b := div_nonneg (by linarith) (by linarith)
  have hcoeff : 0.000000001 + (18.94*((1-b)/b)+0.000004)*S + 0.000000001 ≤
      (20*((1-b)/b)+1/10000)*S := by nlinarith [mul_nonneg hbpos (show 0 ≤ S by linarith)]
  apply hsum.trans
  change _ ≤ (20*(1-b)/b+1/10000)*S*(N:ℝ)/L^2
  convert mul_le_mul_of_nonneg_right hcoeff hscale using 1 <;> ring

end
end AngularExclusion




namespace AngularExclusion
open Finset
theorem endpointFromPsiBounds
    (hgm : ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
      |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n)
        - x / (d.totient : ℝ)| ≤ Real.sqrt x * ((Real.log x)^2/(8*Real.pi) +
        Real.log d*Real.log x/(2*Real.pi)+(3/4:ℝ)*Real.log x+(1/2:ℝ)*Real.log d))
    (hrh : ∀ x : ℝ, (73.2:ℝ) ≤ x →
      |(∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)-x| ≤
        Real.sqrt x*(Real.log x)^2/(8*Real.pi)) : EndpointInput := by
  intro x m a hx ht hm hn hmx ha
  by_cases h1 : m=1
  · subst m
    simpa [thetaClass,Nat.modEq_one] using totalThetaFromPsi x (by linarith) ht (hrh x (by linarith))
  · exact primeEndpointFromExplicitPsi x m a hm ht hmx (hgm x m a hx (by omega) ha)
end AngularExclusion
end ExplicitAngularProof
