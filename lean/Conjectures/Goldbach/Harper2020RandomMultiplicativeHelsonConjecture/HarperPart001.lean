import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.NumberTheory.Extension -/
section HarperUnit0
open Nat Finset

namespace RMF

variable {R : Type*} [CommMonoidWithZero R]

noncomputable def compMultExtension (x : ℕ → R) : ArithmeticFunction R where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k => x p ^ k
  map_zero' := if_pos rfl

noncomputable def squarefreeExtension (x : ℕ → R) : ArithmeticFunction R where
  toFun n := if Squarefree n then ∏ p ∈ n.primeFactors, x p else 0
  map_zero' := if_neg (by simp)

@[simp]
lemma compMultExtension_apply_of_ne_zero (x : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    compMultExtension x n = n.factorization.prod fun p k => x p ^ k := if_neg hn

@[simp]
lemma squarefreeExtension_apply_of_squarefree (x : ℕ → R) {n : ℕ} (hn : Squarefree n) :
    squarefreeExtension x n = ∏ p ∈ n.primeFactors, x p := if_pos hn

lemma squarefreeExtension_apply_of_not_squarefree (x : ℕ → R) {n : ℕ} (hn : ¬ Squarefree n) :
    squarefreeExtension x n = 0 := if_neg hn

lemma compMultExtension_apply_one (x : ℕ → R) : compMultExtension x 1 = 1 := by
  simp [compMultExtension_apply_of_ne_zero]

lemma squarefreeExtension_apply_one (x : ℕ → R) : squarefreeExtension x 1 = 1 := by
  simp [squarefreeExtension_apply_of_squarefree]

@[simp]
lemma compMultExtension_apply_prime (x : ℕ → R) {p : ℕ} (hp : p.Prime) :
    compMultExtension x p = x p := by
  rw [compMultExtension_apply_of_ne_zero x hp.ne_zero, hp.factorization]
  simp

@[simp]
lemma squarefreeExtension_apply_prime (x : ℕ → R) {p : ℕ} (hp : p.Prime) :
    squarefreeExtension x p = x p := by
  rw [squarefreeExtension_apply_of_squarefree x hp.squarefree, hp.primeFactors, prod_singleton]

@[simp]
lemma compMultExtension_apply_prime_pow (x : ℕ → R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    compMultExtension x (p ^ k) = x p ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [compMultExtension_apply_of_ne_zero x (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  simp

lemma squarefreeExtension_apply_prime_pow (x : ℕ → R) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    squarefreeExtension x (p ^ k) = 0 := by
  refine squarefreeExtension_apply_of_not_squarefree x fun hsf => ?_
  have hu : IsUnit p := hsf p (by rw [← sq]; exact pow_dvd_pow p hk)
  exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)

lemma compMultExtension_apply_eq_prod (x : ℕ → R) {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    compMultExtension x n = ∏ p ∈ S, x p ^ n.factorization p := by
  rw [compMultExtension_apply_of_ne_zero x hn]
  exact Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    fun _ _ => pow_zero _

lemma compMultExtension_apply_mul (x : ℕ → R) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    compMultExtension x (m * n) = compMultExtension x m * compMultExtension x n := by
  rw [compMultExtension_apply_of_ne_zero x (mul_ne_zero hm hn),
    compMultExtension_apply_of_ne_zero x hm,
    compMultExtension_apply_of_ne_zero x hn, Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

lemma isMultiplicative_compMultExtension (x : ℕ → R) :
    (compMultExtension x).IsMultiplicative := by
  refine ⟨compMultExtension_apply_one x, fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.coprime_zero_left n).mp hmn]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(Nat.coprime_zero_right m).mp hmn]
  exact compMultExtension_apply_mul x hm hn

lemma isMultiplicative_squarefreeExtension (x : ℕ → R) :
    (squarefreeExtension x).IsMultiplicative := by
  refine ⟨squarefreeExtension_apply_one x, fun {m n} hmn => ?_⟩
  by_cases hsf : Squarefree (m * n)
  · obtain ⟨-, hm, hn⟩ := Nat.squarefree_mul_iff.mp hsf
    rw [squarefreeExtension_apply_of_squarefree x hsf, squarefreeExtension_apply_of_squarefree x hm,
      squarefreeExtension_apply_of_squarefree x hn,
      Nat.primeFactors_mul hm.ne_zero hn.ne_zero,
      prod_union (Nat.Coprime.disjoint_primeFactors hmn)]
  · rw [squarefreeExtension_apply_of_not_squarefree x hsf]
    by_cases hm : Squarefree m
    · by_cases hn : Squarefree n
      · exact absurd (Nat.squarefree_mul_iff.mpr ⟨hmn, hm, hn⟩) hsf
      · rw [squarefreeExtension_apply_of_not_squarefree x hn, mul_zero]
    · rw [squarefreeExtension_apply_of_not_squarefree x hm, zero_mul]

lemma compMultExtension_eq_squarefreeExtension_of_squarefree (x : ℕ → R) {n : ℕ}
    (hn : Squarefree n) :
    compMultExtension x n = squarefreeExtension x n := by
  rw [compMultExtension_apply_of_ne_zero x hn.ne_zero,
    squarefreeExtension_apply_of_squarefree x hn, Finsupp.prod,
    Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), pow_one]

lemma compMultExtension_apply_mul' (x : ℕ → R) (m n : ℕ) :
    compMultExtension x (m * n) = compMultExtension x m * compMultExtension x n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact compMultExtension_apply_mul x hm hn

lemma squarefreeExtension_apply_eq_prod_primeFactors (x : ℕ → R) {n : ℕ} (hn : Squarefree n) :
    squarefreeExtension x n = ∏ p ∈ n.primeFactors, squarefreeExtension x p := by
  rw [squarefreeExtension_apply_of_squarefree _ hn]
  exact Finset.prod_congr rfl fun p hp =>
    (squarefreeExtension_apply_prime _ (Nat.prime_of_mem_primeFactors hp)).symm

lemma eq_compMultExtension_of_apply_mul {g : ArithmeticFunction R} (h1 : g 1 = 1)
    (hmul : ∀ m n, g (m * n) = g m * g n) : g = compMultExtension fun p => g p := by
  have hg : g.IsMultiplicative := ⟨h1, fun {m n} _ => hmul m n⟩
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hg _
    (isMultiplicative_compMultExtension _)).2 fun p i hp => ?_
  have hpow : ∀ k : ℕ, g (p ^ k) = g p ^ k := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  rw [compMultExtension_apply_prime_pow _ hp, hpow]

lemma eq_squarefreeExtension_of_apply {g : ArithmeticFunction R}
    (hsq : ∀ n, Squarefree n → g n = ∏ p ∈ n.primeFactors, g p)
    (hns : ∀ n, ¬ Squarefree n → g n = 0) : g = squarefreeExtension fun p => g p := by
  ext n
  by_cases hn : Squarefree n
  · rw [squarefreeExtension_apply_of_squarefree _ hn, hsq n hn]
  · rw [squarefreeExtension_apply_of_not_squarefree _ hn, hns n hn]

end RMF
end HarperUnit0

/- Source: RMF.Probability.Laws -/
section HarperUnit1
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace RMF

noncomputable def rademacherLaw : Measure ℂ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

noncomputable def circleAngle (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma measurable_circleAngle : Measurable circleAngle := by
  unfold circleAngle; fun_prop

@[simp]
lemma norm_circleAngle (θ : ℝ) : ‖circleAngle θ‖ = 1 := by
  simp [circleAngle, Complex.norm_exp, mul_comm]

lemma circleAngle_add (α β : ℝ) : circleAngle (α + β) = circleAngle α * circleAngle β := by
  rw [circleAngle, circleAngle, circleAngle, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
lemma circleAngle_two_pi : circleAngle (2 * π) = 1 := by
  rw [circleAngle]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma circleAngle_periodic : Function.Periodic circleAngle (2 * π) := fun θ => by
  rw [circleAngle_add, circleAngle_two_pi, mul_one]

lemma exists_circleAngle_eq {c : ℂ} (hc : ‖c‖ = 1) : ∃ α : ℝ, circleAngle α = c := by
  refine ⟨Complex.arg c, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc] at h
  simpa [circleAngle] using h

lemma map_circleAngle_restrict_Ioc (a b : ℝ) :
    (volume.restrict (Set.Ioc a (a + 2 * π))).map circleAngle
      = (volume.restrict (Set.Ioc b (b + 2 * π))).map circleAngle := by
  haveI : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun _ _ _ => measure_preimage_add _ _ _⟩
  refine Measure.ext fun S hS => ?_
  have hA : MeasurableSet (circleAngle ⁻¹' S) := measurable_circleAngle hS
  rw [Measure.map_apply measurable_circleAngle hS, Measure.map_apply measurable_circleAngle hS,
    Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact IsAddFundamentalDomain.measure_set_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos a)
    (isAddFundamentalDomain_Ioc Real.two_pi_pos b) hA
    (fun g => by
      ext x
      simp only [Set.mem_preimage, circleAngle_periodic.map_vadd_zmultiples g x])

noncomputable def steinhausLaw : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Set.Ioc (-π) π)).map circleAngle

lemma toReal_steinhaus_const : ((ENNReal.ofReal (2 * π))⁻¹).toReal = (2 * π)⁻¹ := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]

instance : IsProbabilityMeasure rademacherLaw := by
  constructor
  simp only [rademacherLaw, Measure.smul_apply, Measure.coe_add, Pi.add_apply, smul_eq_mul,
    measure_univ]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero (by simp)]

instance : IsProbabilityMeasure steinhausLaw := by
  constructor
  rw [steinhausLaw, Measure.smul_apply,
    Measure.map_apply measurable_circleAngle MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    show π - -π = 2 * π by ring]
  exact ENNReal.inv_mul_cancel (by simp [pi_pos]) ENNReal.ofReal_ne_top

lemma integral_rademacherLaw_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (g : ℂ → E) : (∫ z, g z ∂rademacherLaw) = (2 : ℝ)⁻¹ • (g 1 + g (-1)) := by
  rw [rademacherLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, show ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ by simp]

@[simp]
lemma integral_rademacherLaw : ∫ z, z ∂rademacherLaw = 0 := by
  rw [integral_rademacherLaw_eq]; simp

lemma norm_eq_one_rademacherLaw : ∀ᵐ z ∂rademacherLaw, ‖z‖ = 1 := by
  rw [ae_iff]
  simp only [rademacherLaw, Measure.smul_apply, Measure.coe_add, Pi.add_apply, smul_eq_mul]
  simp

lemma sq_eq_one_rademacherLaw : ∀ᵐ z ∂rademacherLaw, z ^ 2 = 1 := by
  rw [ae_iff]
  simp only [rademacherLaw, Measure.smul_apply, Measure.coe_add, Pi.add_apply, smul_eq_mul]
  simp

lemma map_mul_left_rademacherLaw {c : ℂ} (hc : c = 1 ∨ c = -1) :
    Measure.map (fun z : ℂ => c * z) rademacherLaw = rademacherLaw := by
  rcases hc with rfl | rfl
  · simp
  · have hm : Measurable (fun z : ℂ => (-1 : ℂ) * z) := by fun_prop
    rw [rademacherLaw, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
      Measure.map_dirac' hm, Measure.map_dirac' hm]
    norm_num [add_comm]

lemma norm_le_one_rademacherLaw : ∀ᵐ z ∂rademacherLaw, ‖z‖ ≤ 1 := by
  rw [ae_iff]
  simp only [rademacherLaw, Measure.smul_apply, Measure.coe_add, Pi.add_apply, smul_eq_mul]
  simp

@[simp]
lemma integral_steinhausLaw : ∫ z, z ∂steinhausLaw = 0 := by
  rw [steinhausLaw, integral_smul_measure,
    integral_map (f := fun z : ℂ => z) measurable_circleAngle.aemeasurable
      aestronglyMeasurable_id,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp [circleAngle, integral_exp_mul_I_eq_sin]

lemma integral_steinhausLaw_eq_circleAverage {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂steinhausLaw = circleAverage g 0 1 := by
  have hmap : ∀ θ : ℝ, circleMap 0 1 θ = circleAngle θ := by
    intro θ; simp [circleMap, circleAngle]
  have hper : Function.Periodic (fun θ : ℝ => g (circleAngle θ)) (2 * π) := by
    intro θ
    simp only [circleAngle]
    rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hshift
  rw [steinhausLaw, integral_smul_measure,
    integral_map measurable_circleAngle.aemeasurable hg.aestronglyMeasurable,
    toReal_steinhaus_const, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    hshift, circleAverage]
  simp only [hmap]

lemma norm_eq_one_steinhausLaw : ∀ᵐ z ∂steinhausLaw, ‖z‖ = 1 := by
  have hs : MeasurableSet {z : ℂ | ¬ ‖z‖ = 1} :=
    (measurable_norm (measurableSet_singleton 1)).compl
  have hpre : circleAngle ⁻¹' {z : ℂ | ¬ ‖z‖ = 1} = ∅ := by ext θ; simp
  rw [ae_iff]
  simp only [steinhausLaw, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_circleAngle hs, hpre, measure_empty, mul_zero]

lemma norm_le_one_steinhausLaw : ∀ᵐ z ∂steinhausLaw, ‖z‖ ≤ 1 :=
  norm_eq_one_steinhausLaw.mono fun _ hz => hz.le

theorem map_mul_left_steinhausLaw {c : ℂ} (hc : ‖c‖ = 1) :
    steinhausLaw.map (fun z => c * z) = steinhausLaw := by
  obtain ⟨α, rfl⟩ := exists_circleAngle_eq hc
  have hmul : Measurable (fun z : ℂ => circleAngle α * z) := by fun_prop
  have hadd : Measurable (fun θ : ℝ => α + θ) := by fun_prop
  have hcomp : (fun z : ℂ => circleAngle α * z) ∘ circleAngle
      = circleAngle ∘ (fun θ : ℝ => α + θ) := by
    funext θ
    simp only [Function.comp_apply, circleAngle_add]
  have hpre : (fun θ : ℝ => α + θ) ⁻¹' Set.Ioc (α - π) (α + π) = Set.Ioc (-π) π := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  
  have hstep : (volume.restrict (Set.Ioc (-π) π)).map (fun θ : ℝ => α + θ)
      = volume.restrict (Set.Ioc (α - π) (α + π)) := by
    rw [← hpre, ← Measure.restrict_map hadd measurableSet_Ioc, map_add_left_eq_self]
  
  have h1 : Set.Ioc (α - π) (α + π) = Set.Ioc (α - π) ((α - π) + 2 * π) := by
    congr 1
    ring
  have h2 : Set.Ioc (-π) π = Set.Ioc (-π) ((-π) + 2 * π) := by
    congr 1
    ring
  rw [steinhausLaw, Measure.map_smul _ hmul.aemeasurable, Measure.map_map hmul measurable_circleAngle, hcomp,
    ← Measure.map_map measurable_circleAngle hadd, hstep, h1, h2]
  congr 1
  exact map_circleAngle_restrict_Ioc (α - π) (-π)

lemma circleAngle_pow_mul_conj (θ : ℝ) (a b : ℕ) :
    circleAngle θ ^ a * (starRingEnd ℂ) (circleAngle θ ^ b)
      = Complex.exp ((((a : ℂ) - b) * Complex.I) * θ) := by
  rw [circleAngle, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  ring

lemma integral_pow_mul_conj_steinhausLaw (a b : ℕ) :
    (∫ z, z ^ a * (starRingEnd ℂ) (z ^ b) ∂steinhausLaw) = if a = b then 1 else 0 := by
  rw [steinhausLaw, integral_smul_measure,
    integral_map (f := fun z : ℂ => z ^ a * (starRingEnd ℂ) (z ^ b))
      measurable_circleAngle.aemeasurable (by fun_prop),
    toReal_steinhaus_const]
  simp only [circleAngle_pow_mul_conj]
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  rcases eq_or_ne a b with rfl | hab
  · have hpi : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
    simp
    field_simp
    norm_num
  · set c : ℂ := ((a : ℂ) - b) * Complex.I with hcdef
    have hc : c ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 ?_) Complex.I_ne_zero
      exact_mod_cast hab
    have h2 : Complex.exp (2 * (c * π)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(a : ℤ) - b, by rw [hcdef]; push_cast; ring⟩
    have key : Complex.exp (c * ((π : ℝ) : ℂ)) = Complex.exp (c * ((-π : ℝ) : ℂ)) := by
      have h3 : Complex.exp (c * ((-π : ℝ) : ℂ)) * Complex.exp (2 * (c * π))
          = Complex.exp (c * ((π : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← h3, h2, mul_one]
    rw [integral_exp_mul_complex hc, if_neg hab, key, sub_self, zero_div, smul_zero]

lemma memLp_id_of_norm_le_one {ν : Measure ℂ} [IsFiniteMeasure ν] (h : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (k : ℕ) : MemLp id k ν :=
  (memLp_top_of_bound aestronglyMeasurable_id 1 h).mono_exponent le_top

lemma memLp_two_rademacherLaw : MemLp id 2 rademacherLaw :=
  memLp_id_of_norm_le_one norm_le_one_rademacherLaw 2

end RMF
end HarperUnit1

/- Source: RMF.NumberTheory.SquarefreeCount -/
section HarperUnit2
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Real

namespace RMF

lemma sum_divisors_moebius (n : ℕ) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  have h : ((μ : ArithmeticFunction ℤ) * ζ) n = (1 : ArithmeticFunction ℤ) n := by
    rw [moebius_mul_coe_zeta]
  rwa [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h

lemma sq_dvd_sq_mul_iff {a b d : ℕ} (ha : Squarefree a) (hb : b ≠ 0) (hd : d ≠ 0) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have ha1 : ∀ p, a.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one ha0).1 ha
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) (by positivity),
    ← Nat.factorization_le_iff_dvd hd hb, Nat.factorization_mul (pow_ne_zero 2 hb) ha0,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.le_def, Finsupp.le_def]
  constructor
  · intro h p
    have h1 := h p
    have h2 := ha1 p
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    omega
  · intro h p
    have h1 := h p
    have h2 := ha1 p
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul]
    omega

theorem sum_moebius_of_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), μ d = if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, rfl, ha⟩ := Nat.sq_mul_squarefree n
  have hb : b ≠ 0 := by rintro rfl; simp at hn
  have hset : (b ^ 2 * a).divisors.filter (fun d => d ^ 2 ∣ b ^ 2 * a) = b.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, -⟩, hsq⟩
      have hd : d ≠ 0 := by rintro rfl; simp at hdn; omega
      exact ⟨(sq_dvd_sq_mul_iff ha hb hd).1 hsq, hb⟩
    · rintro ⟨hdb, -⟩
      have hd : d ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.1 hdb)
      have hsq : d ^ 2 ∣ b ^ 2 * a := (sq_dvd_sq_mul_iff ha hb hd).2 hdb
      exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hsq, hn⟩, hsq⟩
  rw [hset, sum_divisors_moebius]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · subst h; simpa using ha
  · exact Nat.isUnit_iff.1 (h b ⟨a, by ring⟩)

def squarefreeCount (N : ℕ) : ℕ := #{n ∈ Finset.Icc 1 N | Squarefree n}

lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

lemma filter_sq_le_eq_Icc (N : ℕ) :
    (Finset.Icc 1 N).filter (fun d => d ^ 2 ≤ N) = Finset.Icc 1 (Nat.sqrt N) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, Nat.le_sqrt'.2 h2⟩
  · rintro ⟨h1, h2⟩
    have hd2 : d ^ 2 ≤ N := Nat.le_sqrt'.1 h2
    exact ⟨⟨h1, (Nat.le_self_pow two_ne_zero d).trans hd2⟩, hd2⟩

lemma abs_moebius_div_sq_le (d : ℕ) : |(μ d : ℝ) / (d : ℝ) ^ 2| ≤ ((d : ℝ) ^ 2)⁻¹ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hd : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hd, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one d) hd.le

theorem squarefreeCount_eq_sum (N : ℕ) :
    (squarefreeCount N : ℤ)
      = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), μ d * (N / d ^ 2 : ℕ) := by
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by ext x; simp; omega
  have step1 : ∀ n ∈ Finset.Icc 1 N, (if Squarefree n then (1 : ℤ) else 0)
      = ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ n), μ d := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    have hn0 : n ≠ 0 := by omega
    rw [← sum_moebius_of_sq_dvd hn0]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdn, -⟩, hsq⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.1 hdn)
      exact ⟨⟨by omega, (Nat.le_of_dvd (by omega) hdn).trans hnN⟩, hsq⟩
    · rintro ⟨-, hsq⟩
      exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hsq, hn0⟩, hsq⟩
  calc (squarefreeCount N : ℤ)
      = ∑ n ∈ Finset.Icc 1 N, if Squarefree n then (1 : ℤ) else 0 := by
        rw [squarefreeCount, Finset.sum_boole]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ n), μ d :=
        Finset.sum_congr rfl step1
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n), μ d := by
        refine Finset.sum_comm' ?_
        intro n d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        tauto
    _ = ∑ d ∈ Finset.Icc 1 N, μ d * (N / d ^ 2 : ℕ) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hIcc, Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ^ 2 ≤ N), μ d * (N / d ^ 2 : ℕ) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hd' => ?_).symm
        simp only [Finset.mem_filter, not_and, not_le] at hd'
        rw [Nat.div_eq_of_lt (hd' hd)]
        simp
    _ = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), μ d * (N / d ^ 2 : ℕ) := by
        rw [filter_sq_le_eq_Icc]

theorem abs_squarefreeCount_sub_mul_sum_le (N : ℕ) :
    |(squarefreeCount N : ℝ) - N * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (μ d : ℝ) / (d : ℝ) ^ 2| ≤ Real.sqrt N := by
  set S := Finset.Icc 1 (Nat.sqrt N) with hS
  
  have hfloor : ∀ d : ℕ, |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
    intro d
    have h1 : (⌊(N : ℝ) / (d : ℝ) ^ 2⌋₊ : ℝ) = ((N / d ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, Nat.floor_div_natCast, Nat.floor_natCast]
    have hx : (0 : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by positivity
    rw [← h1, abs_le]
    constructor
    · have := Nat.sub_one_lt_floor ((N : ℝ) / (d : ℝ) ^ 2)
      linarith
    · have := Nat.floor_le hx
      linarith
  
  have key : (squarefreeCount N : ℝ) - N * ∑ d ∈ S, (μ d : ℝ) / (d : ℝ) ^ 2
      = ∑ d ∈ S, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) := by
    have h2 : (squarefreeCount N : ℝ) = ∑ d ∈ S, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
      have h3 := congrArg (fun z : ℤ => (z : ℝ)) (squarefreeCount_eq_sum N)
      push_cast at h3
      exact h3
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [key]
  calc |∑ d ∈ S, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)|
      ≤ ∑ d ∈ S, |(μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
        exact mul_le_one₀ (abs_moebius_le_one d) (abs_nonneg _) (hfloor d)
    _ = (S.card : ℝ) := by simp
    _ ≤ Real.sqrt N := by
        rw [hS, Nat.card_Icc]
        simp only [Nat.add_sub_cancel]
        exact (Real.le_sqrt (by positivity) (by positivity)).2
          (by exact_mod_cast Nat.sqrt_le' N)

lemma summable_moebius_div_sq : Summable fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded (g := fun d : ℕ => ((d : ℝ) ^ 2)⁻¹) ?_ ?_
  · simp
  · intro d
    rw [Real.norm_eq_abs]
    exact abs_moebius_div_sq_le d

theorem abs_tsum_sub_sum_le (N : ℕ) :
    |(∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2)
        - ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℝ) / (d : ℝ) ^ 2|
      ≤ 2 / (Nat.sqrt N + 1) := by
  set K := Nat.sqrt N with hK
  set f : ℕ → ℝ := fun d => (μ d : ℝ) / (d : ℝ) ^ 2 with hf
  have hbdd : ∀ d : ℕ, |f d| ≤ ((d : ℝ) ^ 2)⁻¹ := fun d => abs_moebius_div_sq_le d
  
  have htend := summable_moebius_div_sq.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun n => |∑ d ∈ Finset.range n, f d - ∑ d ∈ Finset.Icc 1 K, f d|)
      Filter.atTop (nhds |(∑' d : ℕ, f d) - ∑ d ∈ Finset.Icc 1 K, f d|) :=
    (htend.sub_const _).abs
  refine le_of_tendsto h2 ?_
  filter_upwards [Filter.eventually_ge_atTop (K + 1)] with n hn
  have hsub : Finset.Icc 1 K ⊆ Finset.range n := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    simp only [Finset.mem_range]
    omega
  have hsplit : ∑ d ∈ Finset.range n, f d - ∑ d ∈ Finset.Icc 1 K, f d
      = ∑ d ∈ Finset.range n \ Finset.Icc 1 K, f d := (Finset.sum_sdiff_eq_sub hsub).symm
  have hins : Finset.range n \ Finset.Icc 1 K ⊆ insert 0 (Finset.Ioo K n) := by
    intro d hd
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hd
    simp only [Finset.mem_insert, Finset.mem_Ioo]
    omega
  calc |∑ d ∈ Finset.range n, f d - ∑ d ∈ Finset.Icc 1 K, f d|
      = |∑ d ∈ Finset.range n \ Finset.Icc 1 K, f d| := by rw [hsplit]
    _ ≤ ∑ d ∈ Finset.range n \ Finset.Icc 1 K, |f d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ insert 0 (Finset.Ioo K n), |f d| :=
        Finset.sum_le_sum_of_subset_of_nonneg hins fun _ _ _ => abs_nonneg _
    _ = ∑ d ∈ Finset.Ioo K n, |f d| := by
        rw [Finset.sum_insert (by simp)]
        simp [hf]
    _ ≤ ∑ d ∈ Finset.Ioo K n, ((d : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun d _ => hbdd d
    _ ≤ 2 / (K + 1) := sum_Ioo_inv_sq_le K n

theorem abs_squarefreeCount_sub_mul_tsum_le (N : ℕ) :
    |(squarefreeCount N : ℝ) - N * ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2| ≤ 3 * Real.sqrt N := by
  have h3 := abs_squarefreeCount_sub_mul_sum_le N
  have h4 := abs_tsum_sub_sum_le N
  have hK1 : Real.sqrt N < (Nat.sqrt N : ℝ) + 1 := by
    have h : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt' N
      exact_mod_cast this
    calc Real.sqrt N < Real.sqrt (((Nat.sqrt N : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) h
      _ = (Nat.sqrt N : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hNK : (N : ℝ) * (2 / ((Nat.sqrt N : ℝ) + 1)) ≤ 2 * Real.sqrt N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hK1, hs, hsq]
  set S := Finset.Icc 1 (Nat.sqrt N) with hS
  set A := ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 with hA
  set P := ∑ d ∈ S, (μ d : ℝ) / (d : ℝ) ^ 2 with hP
  have habs : |(N : ℝ) * (P - A)| ≤ (N : ℝ) * (2 / ((Nat.sqrt N : ℝ) + 1)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc |(squarefreeCount N : ℝ) - N * A|
      = |((squarefreeCount N : ℝ) - N * P) + (N : ℝ) * (P - A)| := by ring_nf
    _ ≤ |(squarefreeCount N : ℝ) - N * P| + |(N : ℝ) * (P - A)| := abs_add_le _ _
    _ ≤ Real.sqrt N + 2 * Real.sqrt N := add_le_add h3 (habs.trans hNK)
    _ = 3 * Real.sqrt N := by ring

theorem tsum_moebius_div_sq : ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 = 6 / π ^ 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmul := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at hmul
  have hmu : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (π : ℂ) ^ 2 := by
    field_simp at hmul
    field_simp
    linear_combination hmul
  have hterm : ∀ n : ℕ,
      LSeries.term (fun n => (μ n : ℂ)) 2 n = (((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn]
      push_cast
      norm_num
  have hcast : ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) = 6 / (π : ℂ) ^ 2 := by
    rw [Complex.ofReal_tsum, ← hmu, LSeries]
    exact tsum_congr fun n => (hterm n).symm
  exact_mod_cast hcast

theorem abs_squarefreeCount_sub_le (N : ℕ) :
    |(squarefreeCount N : ℝ) - 6 / π ^ 2 * N| ≤ 3 * Real.sqrt N := by
  have h := abs_squarefreeCount_sub_mul_tsum_le N
  rwa [tsum_moebius_div_sq, mul_comm ((N : ℝ)) (6 / π ^ 2)] at h

lemma squarefreeCount_mono {m n : ℕ} (h : m ≤ n) : squarefreeCount m ≤ squarefreeCount n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))

lemma three_le_squarefreeCount {N : ℕ} (hN : 3 ≤ N) : 3 ≤ squarefreeCount N := by
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ {n ∈ Finset.Icc 1 3 | Squarefree n} := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hn with rfl | rfl | rfl
    · exact ⟨⟨le_rfl, by norm_num⟩, squarefree_one⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, Nat.squarefree_two⟩
    · exact ⟨⟨by norm_num, le_rfl⟩, Nat.prime_three.squarefree⟩
  have hcard : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
  have h := Finset.card_le_card hsub
  rw [hcard] at h
  exact le_trans h (squarefreeCount_mono hN)

lemma eighth_le_squarefreeCount {N : ℕ} (hN : 144 ≤ N) : (N : ℝ) / 8 ≤ squarefreeCount N := by
  have hN0 : (144 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hdens : (3 : ℝ) / 8 ≤ 6 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmul : (3 : ℝ) / 8 * N ≤ 6 / π ^ 2 * N := by nlinarith
  have hsq : Real.sqrt N ≤ (N : ℝ) / 12 := by
    have h12 : (12 : ℝ) ≤ Real.sqrt N := by
      have h := Real.sqrt_le_sqrt hN0
      rwa [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ))]
  have herr := (abs_le.1 (abs_squarefreeCount_sub_le N)).1
  linarith
end RMF
end HarperUnit2

/- Source: RMF.Analysis.ShiftWeight -/
section HarperUnit3
namespace RMF

noncomputable def shiftWeight (q : ℝ) (n : ℤ) : ℝ := (1 + (n : ℝ) ^ 2) ^ (-q)

lemma one_le_one_add_sq (t : ℝ) : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]

lemma shiftWeight_pos (q : ℝ) (n : ℤ) : 0 < shiftWeight q n :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_one_add_sq _)) _

lemma shiftWeight_nonneg (q : ℝ) (n : ℤ) : 0 ≤ shiftWeight q n := (shiftWeight_pos q n).le

lemma shiftWeight_le_of_le {q q' : ℝ} (h : q' ≤ q) (n : ℤ) :
    shiftWeight q n ≤ shiftWeight q' n :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq _) (by linarith)

lemma one_add_sq_rpow_le {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) :
    (1 + m ^ 2) ^ (-q) ≤ (m ^ (2 * q))⁻¹ := by
  have hsq : (0 : ℝ) < m ^ 2 := by positivity
  have hle : m ^ 2 ≤ 1 + m ^ 2 := by linarith
  refine (Real.rpow_le_rpow_of_nonpos hsq hle (neg_nonpos.2 hq)).trans_eq ?_
  rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le, ← Real.rpow_neg hm.le]
  norm_num

lemma summable_nat_succ_shiftWeight {q : ℝ} (hq : 1 / 2 < q) :
    Summable fun n : ℕ => (1 + ((n : ℝ) + 1) ^ 2) ^ (-q) := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have h2q : (1 : ℝ) < 2 * q := by linarith
  have hbase : Summable fun n : ℕ => (((n : ℝ) + 1) ^ (2 * q))⁻¹ := by
    have h := (summable_nat_add_iff
      (f := fun n : ℕ => ((n : ℝ) ^ (2 * q))⁻¹) 1).2 (Real.summable_nat_rpow_inv.2 h2q)
    simpa using h
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · exact Real.rpow_nonneg (by positivity) _
  · exact one_add_sq_rpow_le (by positivity) hq0

lemma summable_nat_shiftWeight {q : ℝ} (hq : 1 / 2 < q) :
    Summable fun n : ℕ => (1 + (n : ℝ) ^ 2) ^ (-q) := by
  refine (summable_nat_add_iff (f := fun n : ℕ => (1 + (n : ℝ) ^ 2) ^ (-q)) 1).1 ?_
  simpa using summable_nat_succ_shiftWeight hq

lemma summable_shiftWeight {q : ℝ} (hq : 1 / 2 < q) : Summable (shiftWeight q) := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simpa [shiftWeight] using summable_nat_shiftWeight hq
  · refine (summable_nat_succ_shiftWeight hq).congr fun n => ?_
    simp only [shiftWeight]
    push_cast
    ring_nf

lemma abs_add_one_rpow_le (n : ℤ) :
    (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)
      ≤ 2 ^ ((1 : ℝ) / 8) * (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 8) := by
  have hb : (0 : ℝ) ≤ |(n : ℝ)| + 1 := by positivity
  have hsq : (|(n : ℝ)| + 1) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
    have h1 : (0 : ℝ) ≤ (|(n : ℝ)| - 1) ^ 2 := sq_nonneg _
    have h2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    nlinarith
  calc (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)
      = ((|(n : ℝ)| + 1) ^ 2) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast (|(n : ℝ)| + 1) 2, ← Real.rpow_mul hb]
        norm_num
    _ ≤ (2 * (1 + (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    _ = 2 ^ ((1 : ℝ) / 8) * (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 8) :=
        Real.mul_rpow (by norm_num) (by positivity)

lemma shiftWeight_mul_abs_add_one_rpow_le {q : ℝ} (n : ℤ) :
    shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)
      ≤ 2 ^ ((1 : ℝ) / 8) * shiftWeight (q - 1 / 8) n := by
  have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := lt_of_lt_of_le one_pos (one_le_one_add_sq _)
  have hcomb : (1 + (n : ℝ) ^ 2) ^ (-q) * (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 8)
      = (1 + (n : ℝ) ^ 2) ^ (-(q - 1 / 8)) := by
    rw [← Real.rpow_add hpos]
    ring_nf
  calc shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4)
      ≤ shiftWeight q n * (2 ^ ((1 : ℝ) / 8) * (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left (abs_add_one_rpow_le n) (shiftWeight_nonneg q n)
    _ = 2 ^ ((1 : ℝ) / 8) * shiftWeight (q - 1 / 8) n := by
        simp only [shiftWeight]
        rw [← hcomb]
        ring

lemma summable_shiftWeight_mul_abs_add_one_rpow {q : ℝ} (hq : 5 / 8 < q) :
    Summable fun n : ℤ => shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) := by
  refine Summable.of_nonneg_of_le (fun n => ?_)
    (fun n => shiftWeight_mul_abs_add_one_rpow_le n)
    ((summable_shiftWeight (q := q - 1 / 8) (by linarith)).mul_left _)
  exact mul_nonneg (shiftWeight_nonneg q n) (Real.rpow_nonneg (by positivity) _)

lemma tsum_shiftWeight_le {q₀ q : ℝ} (hq₀ : 1 / 2 < q₀) (h : q₀ ≤ q) :
    ∑' n : ℤ, shiftWeight q n ≤ ∑' n : ℤ, shiftWeight q₀ n :=
  Summable.tsum_le_tsum (fun n => shiftWeight_le_of_le h n)
    (summable_shiftWeight (lt_of_lt_of_le hq₀ h)) (summable_shiftWeight hq₀)

lemma tsum_shiftWeight_mul_abs_add_one_rpow_le {q₀ q : ℝ} (hq₀ : 5 / 8 < q₀) (h : q₀ ≤ q) :
    (∑' n : ℤ, shiftWeight q n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4))
      ≤ ∑' n : ℤ, shiftWeight q₀ n * (|(n : ℝ)| + 1) ^ ((1 : ℝ) / 4) :=
  (summable_shiftWeight_mul_abs_add_one_rpow (by linarith)).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (shiftWeight_le_of_le h n)
      (Real.rpow_nonneg (by positivity) _))
    (summable_shiftWeight_mul_abs_add_one_rpow hq₀)

end RMF
end HarperUnit3

/- Source: RMF.Probability.CondJensen -/
section HarperUnit4
open MeasureTheory

namespace RMF

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem condExp_rpow_le (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {X : Ω → ℝ} (hX : 0 ≤ᵐ[μ] X)
    (hint : Integrable X μ) (hint' : Integrable (fun ω => X ω ^ q) μ) :
    μ[fun ω => X ω ^ q | m] ≤ᵐ[μ] fun ω => μ[X | m] ω ^ q :=
  (Real.concaveOn_rpow hq0 hq1).condExp_map_le hm
    ((Real.continuous_rpow_const hq0).upperSemicontinuous.upperSemicontinuousOn _)
    (by filter_upwards [hX] with ω hω using Set.mem_Ici.2 hω) isClosed_Ici hint hint'

theorem integral_rpow_le_integral_condExp_rpow (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {X : Ω → ℝ} (hX : 0 ≤ᵐ[μ] X)
    (hint : Integrable X μ) (hint' : Integrable (fun ω => X ω ^ q) μ)
    (hcond : Integrable (fun ω => μ[X | m] ω ^ q) μ) :
    ∫ ω, X ω ^ q ∂μ ≤ ∫ ω, μ[X | m] ω ^ q ∂μ := by
  calc ∫ ω, X ω ^ q ∂μ = ∫ ω, μ[fun ω => X ω ^ q | m] ω ∂μ := (integral_condExp hm).symm
    _ ≤ ∫ ω, μ[X | m] ω ^ q ∂μ :=
        integral_mono_ae integrable_condExp hcond (condExp_rpow_le hm hq0 hq1 hX hint hint')

theorem integral_rpow_norm_le_integral_condExp_rpow [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] {S : Ω → ℂ} (hS : Measurable S) {K : ℝ}
    (hK : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ K) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, ‖S ω‖ ^ (2 * q) ∂μ ≤ ∫ ω, (μ[fun ω => ‖S ω‖ ^ 2 | m] ω) ^ q ∂μ := by
  have hbdd : ∀ᵐ ω ∂μ, ‖S ω‖ ^ 2 ≤ K ^ 2 := by
    filter_upwards [hK] with ω hω
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hnn : 0 ≤ᵐ[μ] fun ω => ‖S ω‖ ^ 2 :=
    Filter.Eventually.of_forall fun ω => by positivity
  have hW : Measurable fun ω => ‖S ω‖ ^ 2 := hS.norm.pow_const 2
  have hint2 : Integrable (fun ω => ‖S ω‖ ^ 2) μ := by
    refine (memLp_top_of_bound hW.aestronglyMeasurable (K ^ 2) ?_).integrable le_top
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hω
  have hintq : Integrable (fun ω => (‖S ω‖ ^ 2) ^ q) μ := by
    refine (memLp_top_of_bound (hW.pow_const q).aestronglyMeasurable ((K ^ 2) ^ q) ?_).integrable
      le_top
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) q)]
    exact Real.rpow_le_rpow (by positivity) hω hq0
  have hcnn : 0 ≤ᵐ[μ] μ[fun ω => ‖S ω‖ ^ 2 | m] := condExp_nonneg hnn
  have hcle : μ[fun ω => ‖S ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => K ^ 2 := by
    have h := condExp_mono (m := m) hint2 (integrable_const (K ^ 2)) hbdd
    rwa [condExp_const hm] at h
  have hintc : Integrable (fun ω => (μ[fun ω => ‖S ω‖ ^ 2 | m] ω) ^ q) μ := by
    have hm0 : Measurable (μ[fun ω => ‖S ω‖ ^ 2 | m]) :=
      (stronglyMeasurable_condExp.mono hm).measurable
    refine (memLp_top_of_bound (hm0.pow_const q).aestronglyMeasurable ((K ^ 2) ^ q)
      ?_).integrable le_top
    filter_upwards [hcnn, hcle] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 q)]
    exact Real.rpow_le_rpow h0 h1 hq0
  have hpow : ∀ ω : Ω, ‖S ω‖ ^ (2 * q) = (‖S ω‖ ^ 2) ^ q := by
    intro ω
    rw [← Real.rpow_natCast ‖S ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp_rw [hpow]
  exact integral_rpow_le_integral_condExp_rpow hm hq0 hq1 hnn hint2 hintq hintc

theorem integral_rpow_sum_le_add_integral_rpow_erase {g : ℕ → Ω → ℝ} {A : Finset ℕ} {a : ℕ}
    (ha : a ∈ A) (hg0 : ∀ n ω, 0 ≤ g n ω) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hint : Integrable (fun ω => (∑ n ∈ A, g n ω) ^ q) μ)
    (hint1 : Integrable (fun ω => g a ω ^ q) μ)
    (hint2 : Integrable (fun ω => (∑ n ∈ A.erase a, g n ω) ^ q) μ) :
    (∫ ω, (∑ n ∈ A, g n ω) ^ q ∂μ)
      ≤ (∫ ω, g a ω ^ q ∂μ) + ∫ ω, (∑ n ∈ A.erase a, g n ω) ^ q ∂μ := by
  calc ∫ ω, (∑ n ∈ A, g n ω) ^ q ∂μ
      ≤ ∫ ω, (g a ω ^ q + (∑ n ∈ A.erase a, g n ω) ^ q) ∂μ :=
        integral_mono hint (hint1.add hint2) fun ω => by
          dsimp only
          rw [← Finset.add_sum_erase _ _ ha]
          exact Real.rpow_add_le_add_rpow (hg0 a ω) (Finset.sum_nonneg fun n _ => hg0 n ω) hq0 hq1
    _ = (∫ ω, g a ω ^ q ∂μ) + ∫ ω, (∑ n ∈ A.erase a, g n ω) ^ q ∂μ := integral_add hint1 hint2

end RMF
end HarperUnit4

/- Source: RMF.NumberTheory.Rough -/
section HarperUnit5
namespace RMF

open Nat

def IsRough (y n : ℕ) : Prop := Nat.Coprime (primorial y) n

instance (y n : ℕ) : Decidable (IsRough y n) := inferInstanceAs (Decidable (_ = 1))

theorem isRough_iff {y n : ℕ} : IsRough y n ↔ ∀ p, p.Prime → p ∣ n → y < p := by
  rw [IsRough, ← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  push Not
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [hp.dvd_primorial_iff, and_comm]

theorem mem_smoothNumbers_succ_iff {y n : ℕ} :
    n ∈ Nat.smoothNumbers (y + 1) ↔ ∀ p, p.Prime → p ∣ n → p ≤ y := by
  simp only [Nat.mem_smoothNumbers', Nat.lt_succ_iff]

@[simp]
theorem isRough_one (y : ℕ) : IsRough y 1 := Nat.coprime_one_right _

theorem IsRough.lt_of_one_lt {y n : ℕ} (h : IsRough y n) (hn : 1 < n) : y < n := by
  have hp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  exact lt_of_lt_of_le (isRough_iff.1 h _ hp (Nat.minFac_dvd n)) (Nat.minFac_le (by omega))

theorem isRough_mul_iff {y m n : ℕ} : IsRough y (m * n) ↔ IsRough y m ∧ IsRough y n :=
  Nat.coprime_mul_iff_right

theorem IsRough.of_dvd {y m n : ℕ} (h : IsRough y n) (hmn : m ∣ n) : IsRough y m :=
  Nat.Coprime.coprime_dvd_right hmn h

theorem IsRough.coprime_of_mem_smoothNumbers {y m n : ℕ} (hm : IsRough y m)
    (hn : n ∈ Nat.smoothNumbers (y + 1)) : Nat.Coprime m n := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
  exact absurd (isRough_iff.1 hm p hp hpm)
    (not_lt.2 (mem_smoothNumbers_succ_iff.1 hn p hp hpn))

def roughPart (y n : ℕ) : ℕ := ∏ p ∈ {p ∈ n.primeFactors | y < p}, p ^ n.factorization p

def smoothPart (y n : ℕ) : ℕ :=
  ∏ p ∈ {p ∈ n.primeFactors | p ≤ y}, p ^ n.factorization p

theorem roughPart_mul_smoothPart (y : ℕ) {n : ℕ} (hn : n ≠ 0) :
    roughPart y n * smoothPart y n = n := by
  rw [roughPart, smoothPart,
    show {p ∈ n.primeFactors | p ≤ y} = {p ∈ n.primeFactors | ¬ y < p} by simp only [not_lt],
    Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hn

theorem roughPart_pos (y n : ℕ) : 0 < roughPart y n :=
  Finset.prod_pos fun _ hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _

theorem smoothPart_pos (y n : ℕ) : 0 < smoothPart y n :=
  Finset.prod_pos fun _ hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _

theorem isRough_roughPart (y n : ℕ) : IsRough y (roughPart y n) := by
  rw [isRough_iff]
  intro p hp hdvd
  rw [roughPart, hp.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨q, hq, hpq⟩ := hdvd
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  have hpe : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq1)).1 (hp.dvd_of_dvd_pow hpq)
  omega

theorem smoothPart_mem_smoothNumbers (y n : ℕ) :
    smoothPart y n ∈ Nat.smoothNumbers (y + 1) := by
  rw [mem_smoothNumbers_succ_iff]
  intro p hp hdvd
  rw [smoothPart, hp.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨q, hq, hpq⟩ := hdvd
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  have hpe : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq1)).1 (hp.dvd_of_dvd_pow hpq)
  omega

theorem roughPart_dvd (y : ℕ) {n : ℕ} (hn : n ≠ 0) : roughPart y n ∣ n :=
  Dvd.intro _ (roughPart_mul_smoothPart y hn)

theorem smoothPart_dvd (y : ℕ) {n : ℕ} (hn : n ≠ 0) : smoothPart y n ∣ n :=
  Dvd.intro_left _ (roughPart_mul_smoothPart y hn)

theorem rough_smooth_unique {y m k m' k' : ℕ} (hm : IsRough y m)
    (hk : k ∈ Nat.smoothNumbers (y + 1)) (hm' : IsRough y m')
    (hk' : k' ∈ Nat.smoothNumbers (y + 1)) (hpos : 0 < m) (h : m * k = m' * k') :
    m = m' ∧ k = k' := by
  have hmm' : m ∣ m' := (hm.coprime_of_mem_smoothNumbers hk').dvd_of_dvd_mul_right ⟨k, h.symm⟩
  have hm'm : m' ∣ m := (hm'.coprime_of_mem_smoothNumbers hk).dvd_of_dvd_mul_right ⟨k', h⟩
  have hEq : m = m' := Nat.dvd_antisymm hmm' hm'm
  subst hEq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hpos h⟩

theorem roughPart_smoothPart_mul {y m k : ℕ} (hm : IsRough y m)
    (hk : k ∈ Nat.smoothNumbers (y + 1)) (hpos : 0 < m) :
    roughPart y (m * k) = m ∧ smoothPart y (m * k) = k := by
  have hk0 : k ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hk
  have hn : m * k ≠ 0 := Nat.mul_ne_zero hpos.ne' hk0
  exact rough_smooth_unique (isRough_roughPart y _) (smoothPart_mem_smoothNumbers y _) hm hk
    (roughPart_pos y _) (by rw [roughPart_mul_smoothPart y hn])

end RMF
end HarperUnit5

/- Source: RMF.Analysis.CosineIntegral -/
section HarperUnit6
open Real intervalIntegral MeasureTheory

namespace RMF

section Integrability

variable {τ a b : ℝ}

lemma continuousOn_cos_div (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun u : ℝ => Real.cos (τ * u) / u) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (ha.trans_le hu.1).ne'

lemma intervalIntegrable_cos_div (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => Real.cos (τ * u) / u) volume a b :=
  (continuousOn_cos_div ha hab).intervalIntegrable

lemma intervalIntegrable_one_div (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => 1 / u) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact ContinuousOn.div continuousOn_const continuousOn_id fun u hu => (ha.trans_le hu.1).ne'

lemma continuousOn_one_div_sq (ha : 0 < a) (b : ℝ) :
    ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.Icc a b) :=
  ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
    fun x hx => pow_ne_zero 2 (ha.trans_le hx.1).ne'

lemma zero_notMem_uIcc (ha : 0 < a) (hab : a ≤ b) : (0 : ℝ) ∉ Set.uIcc a b := by
  rw [Set.uIcc_of_le hab]
  exact fun h => absurd h.1 (not_le.mpr ha)

end Integrability

lemma abs_integral_cos_div_sub_log_le {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |(∫ u in a..b, Real.cos (τ * u) / u) - Real.log (b / a)| ≤ τ ^ 2 * b ^ 2 / 4 := by
  have hcos := intervalIntegrable_cos_div (τ := τ) ha hab
  have hone := intervalIntegrable_one_div ha hab
  have hquad : IntervalIntegrable (fun u : ℝ => τ ^ 2 * u / 2) volume a b :=
    (by fun_prop : Continuous fun u : ℝ => τ ^ 2 * u / 2).intervalIntegrable _ _
  rw [← integral_one_div (zero_notMem_uIcc ha hab), ← intervalIntegral.integral_sub hcos hone]
  have hpt : ∀ u ∈ Set.Icc a b, |Real.cos (τ * u) / u - 1 / u| ≤ τ ^ 2 * u / 2 := by
    intro u hu
    have hu0 : 0 < u := ha.trans_le hu.1
    rw [div_sub_div_same, abs_div, abs_of_pos hu0,
      abs_of_nonpos (by linarith [Real.cos_le_one (τ * u)])]
    rw [div_le_iff₀ hu0]
    have := Real.one_sub_sq_div_two_le_cos (x := τ * u)
    nlinarith
  calc |∫ u in a..b, (Real.cos (τ * u) / u - 1 / u)|
      ≤ ∫ u in a..b, |Real.cos (τ * u) / u - 1 / u| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ u in a..b, τ ^ 2 * u / 2 :=
        intervalIntegral.integral_mono_on hab (hcos.sub hone).abs hquad hpt
    _ = τ ^ 2 * (b ^ 2 - a ^ 2) / 4 := by
        rw [show (fun u : ℝ => τ ^ 2 * u / 2) = fun u : ℝ => τ ^ 2 / 2 * u by funext; ring,
          intervalIntegral.integral_const_mul, integral_id]
        ring
    _ ≤ τ ^ 2 * b ^ 2 / 4 := by nlinarith [sq_nonneg a, sq_nonneg τ]

lemma abs_integral_cos_div_tail_le' {τ c b : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hcb : c ≤ b) :
    |∫ u in c..b, Real.cos (τ * u) / u| ≤ 3 / (τ * c) := by
  have hb : 0 < b := hc.trans_le hcb
  
  have hderiv1 : ∀ x ∈ Set.uIcc c b, HasDerivAt (fun u : ℝ => 1 / u) (-(1 / x ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rw [Set.uIcc_of_le hcb] at hx
      exact (hc.trans_le hx.1).ne'
    simpa [one_div] using (hasDerivAt_inv hx0)
  have hderiv2 : ∀ x ∈ Set.uIcc c b,
      HasDerivAt (fun u : ℝ => Real.sin (τ * u) / τ) (Real.cos (τ * x)) x := by
    intro x _
    have h := ((Real.hasDerivAt_sin (τ * x)).comp x ((hasDerivAt_id x).const_mul τ)).div_const τ
    simpa [mul_comm, hτ.ne'] using h
  have hint1 : IntervalIntegrable (fun x : ℝ => -(1 / x ^ 2)) volume c b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcb]
    exact (continuousOn_one_div_sq hc b).neg
  have hint2 : IntervalIntegrable (fun x : ℝ => Real.cos (τ * x)) volume c b :=
    (by fun_prop : Continuous fun x : ℝ => Real.cos (τ * x)).intervalIntegrable _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv1 hderiv2 hint1 hint2
  have hgoal : (∫ u in c..b, Real.cos (τ * u) / u)
      = ∫ x in c..b, (1 / x) * Real.cos (τ * x) :=
    intervalIntegral.integral_congr fun x _ => by rw [one_div, div_eq_inv_mul]
  rw [hgoal, hparts]
  
  have hbd : ∀ {x : ℝ}, c ≤ x → |1 / x * (Real.sin (τ * x) / τ)| ≤ 1 / (τ * c) := by
    intro x hx
    have hx0 : 0 < x := hc.trans_le hx
    have hsin : |Real.sin (τ * x)| ≤ 1 := Real.abs_sin_le_one _
    have key : |1 / x * (Real.sin (τ * x) / τ)| = |Real.sin (τ * x)| / (x * τ) := by
      rw [abs_mul, abs_div, abs_div, abs_one, abs_of_pos hx0, abs_of_pos hτ]
      field_simp
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsin (by positivity : (0 : ℝ) ≤ τ * c),
      mul_le_mul_of_nonneg_left hx hτ.le]
  
  have hinvsq : (∫ x in c..b, 1 / x ^ 2) = 1 / c - 1 / b := by
    have hderiv : ∀ x ∈ Set.uIcc c b, HasDerivAt (fun u : ℝ => -(1 / u)) (1 / x ^ 2) x := by
      intro x hx
      have hx0 : x ≠ 0 := by
        rw [Set.uIcc_of_le hcb] at hx
        exact (hc.trans_le hx.1).ne'
      simpa [one_div] using (hasDerivAt_inv hx0).const_mul (-1 : ℝ)
    have hint : IntervalIntegrable (fun x : ℝ => 1 / x ^ 2) volume c b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hcb]
      exact continuousOn_one_div_sq hc b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hrem : |∫ x in c..b, -(1 / x ^ 2) * (Real.sin (τ * x) / τ)| ≤ 1 / (τ * c) := by
    have habs : IntervalIntegrable
        (fun x : ℝ => |-(1 / x ^ 2) * (Real.sin (τ * x) / τ)|) volume c b := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.abs ?_)
      rw [Set.uIcc_of_le hcb]
      exact ((continuousOn_one_div_sq hc b).neg).mul (by fun_prop)
    have hmaj : IntervalIntegrable (fun x : ℝ => 1 / τ * (1 / x ^ 2)) volume c b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hcb]
      exact continuousOn_const.mul (continuousOn_one_div_sq hc b)
    have hpt : ∀ x ∈ Set.Icc c b,
        |-(1 / x ^ 2) * (Real.sin (τ * x) / τ)| ≤ 1 / τ * (1 / x ^ 2) := by
      intro x hx
      have hx0 : 0 < x := hc.trans_le hx.1
      have hsin : |Real.sin (τ * x)| ≤ 1 := Real.abs_sin_le_one _
      have key : |-(1 / x ^ 2) * (Real.sin (τ * x) / τ)| = |Real.sin (τ * x)| / (x ^ 2 * τ) := by
        rw [abs_mul, abs_neg, abs_div, abs_div, abs_one,
          abs_of_pos (by positivity : (0:ℝ) < x ^ 2), abs_of_pos hτ]
        field_simp
      rw [key, div_le_iff₀ (by positivity)]
      calc |Real.sin (τ * x)| ≤ 1 := hsin
        _ = 1 / τ * (1 / x ^ 2) * (x ^ 2 * τ) := by field_simp
    calc |∫ x in c..b, -(1 / x ^ 2) * (Real.sin (τ * x) / τ)|
        ≤ ∫ x in c..b, |-(1 / x ^ 2) * (Real.sin (τ * x) / τ)| :=
          intervalIntegral.abs_integral_le_integral_abs hcb
      _ ≤ ∫ x in c..b, 1 / τ * (1 / x ^ 2) :=
          intervalIntegral.integral_mono_on hcb habs hmaj hpt
      _ = 1 / τ * (1 / c - 1 / b) := by rw [intervalIntegral.integral_const_mul, hinvsq]
      _ ≤ 1 / (τ * c) := by
          have h2 : (0:ℝ) ≤ 1 / τ * (1 / b) := by positivity
          have h3 : 1 / τ * (1 / c) = 1 / (τ * c) := by field_simp
          nlinarith
  calc |1 / b * (Real.sin (τ * b) / τ) - 1 / c * (Real.sin (τ * c) / τ)
        - ∫ x in c..b, -(1 / x ^ 2) * (Real.sin (τ * x) / τ)|
      ≤ |1 / b * (Real.sin (τ * b) / τ) - 1 / c * (Real.sin (τ * c) / τ)|
        + |∫ x in c..b, -(1 / x ^ 2) * (Real.sin (τ * x) / τ)| :=
        abs_sub (1 / b * (Real.sin (τ * b) / τ) - 1 / c * (Real.sin (τ * c) / τ))
          (∫ x in c..b, -(1 / x ^ 2) * (Real.sin (τ * x) / τ))
    _ ≤ (|1 / b * (Real.sin (τ * b) / τ)| + |1 / c * (Real.sin (τ * c) / τ)|)
        + |∫ x in c..b, -(1 / x ^ 2) * (Real.sin (τ * x) / τ)| := by
        gcongr
        exact abs_sub (1 / b * (Real.sin (τ * b) / τ)) (1 / c * (Real.sin (τ * c) / τ))
    _ ≤ (1 / (τ * c) + 1 / (τ * c)) + 1 / (τ * c) := by
        linarith [hbd hcb, hbd (le_refl c), hrem]
    _ = 3 / (τ * c) := by ring

lemma abs_integral_cos_div_tail_le {τ c b : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hcb : c ≤ b)
    (hτc : 1 ≤ τ * c) :
    |∫ u in c..b, Real.cos (τ * u) / u| ≤ 3 := by
  refine le_trans (abs_integral_cos_div_tail_le' hτ hc hcb) ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem abs_integral_cos_div_sub_log_min_le {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hτ : 0 < τ) (hτa : τ * a ≤ 1) :
    |(∫ u in a..b, Real.cos (τ * u) / u) - Real.log (min b (1 / τ) / a)| ≤ 4 := by
  by_cases h : τ * b ≤ 1
  · 
    have hbτ : b ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith [mul_comm τ b]
    rw [min_eq_left hbτ]
    refine (abs_integral_cos_div_sub_log_le ha hab).trans ?_
    have h0 : 0 ≤ τ * b := mul_nonneg hτ.le (ha.trans_le hab).le
    nlinarith
  · 
    rw [not_le] at h
    have hcpos : (0 : ℝ) < 1 / τ := by positivity
    have hac : a ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith [mul_comm τ a]
    have hcb : 1 / τ ≤ b := by rw [div_le_iff₀ hτ]; linarith [mul_comm τ b]
    have hτc : 1 ≤ τ * (1 / τ) := by rw [mul_one_div, div_self hτ.ne']
    rw [min_eq_right hcb, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cos_div (τ := τ) ha hac)
      (intervalIntegrable_cos_div (τ := τ) hcpos hcb)]
    have h1 : |(∫ u in a..(1 / τ), Real.cos (τ * u) / u) - Real.log (1 / τ / a)| ≤ 1 / 4 := by
      refine (abs_integral_cos_div_sub_log_le ha hac).trans ?_
      rw [show τ ^ 2 * (1 / τ) ^ 2 / 4 = 1 / 4 from by field_simp]
    have h2 : |∫ u in (1 / τ)..b, Real.cos (τ * u) / u| ≤ 3 :=
      abs_integral_cos_div_tail_le hτ hcpos hcb hτc
    calc |(∫ u in a..(1 / τ), Real.cos (τ * u) / u) + (∫ u in (1 / τ)..b, Real.cos (τ * u) / u)
          - Real.log (1 / τ / a)|
        ≤ |(∫ u in a..(1 / τ), Real.cos (τ * u) / u) - Real.log (1 / τ / a)|
          + |∫ u in (1 / τ)..b, Real.cos (τ * u) / u| := by
          calc |(∫ u in a..(1 / τ), Real.cos (τ * u) / u)
                + (∫ u in (1 / τ)..b, Real.cos (τ * u) / u) - Real.log (1 / τ / a)|
              = |((∫ u in a..(1 / τ), Real.cos (τ * u) / u) - Real.log (1 / τ / a))
                + (∫ u in (1 / τ)..b, Real.cos (τ * u) / u)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / 4 + 3 := by gcongr
      _ ≤ 4 := by norm_num

lemma integral_cos_log_div_eq {τ x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (∫ t in x..y, Real.cos (τ * Real.log t) / (t * Real.log t))
      = ∫ u in (Real.log x)..(Real.log y), Real.cos (τ * u) / u := by
  have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
  have hpos : ∀ t ∈ Set.uIcc x y, 1 < t := by
    rw [Set.uIcc_of_le hxy]
    exact fun t ht => hx.trans_le ht.1
  have hne : ∀ t ∈ Set.uIcc x y, t ≠ 0 := fun t ht => (zero_lt_one.trans (hpos t ht)).ne'
  have hsub : (∫ t in x..y, (1 / t) • ((fun u => Real.cos (τ * u) / u) ∘ Real.log) t)
      = ∫ u in (Real.log x)..(Real.log y), Real.cos (τ * u) / u := by
    refine intervalIntegral.integral_deriv_smul_comp'' ?_ ?_ ?_ ?_
    · exact ContinuousOn.log continuousOn_id hne
    · intro t ht
      rw [Set.uIcc_of_le hxy] at hpos
      have ht0 : t ≠ 0 := by
        rcases Set.mem_Ioo.mp ht with ⟨h1, _⟩
        rw [min_eq_left hxy] at h1
        exact (zero_lt_one.trans (hx.trans h1)).ne'
      have hd := (Real.hasDerivAt_log ht0).hasDerivWithinAt (s := Set.Ioi t)
      rwa [← one_div] at hd
    · exact ContinuousOn.div continuousOn_const continuousOn_id hne
    · rintro u ⟨t, ht, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (Real.log_pos (hpos t ht)).ne'
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht1 : 1 < t := hpos t ht
  have : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  simp only [Function.comp_apply, smul_eq_mul]
  field_simp

lemma abs_integral_cos_log_div_tail_le {τ y₁ y₂ : ℝ} (hτ : 0 < τ) (hy₁ : 1 < y₁) (hy : y₁ ≤ y₂) :
    |∫ t in y₁..y₂, Real.cos (τ * Real.log t) / (t * Real.log t)|
      ≤ 3 / (τ * Real.log y₁) := by
  rw [integral_cos_log_div_eq hy₁ hy]
  exact abs_integral_cos_div_tail_le' hτ (Real.log_pos hy₁)
    (Real.log_le_log (by linarith) hy)

theorem abs_integral_cos_log_div_sub_log_min_le {τ y : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hy : 2 ≤ y) :
    |(∫ t in (2 : ℝ)..y, Real.cos (τ * Real.log t) / (t * Real.log t))
      - Real.log (min (Real.log y) (1 / τ) / Real.log 2)| ≤ 4 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hly : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  rw [integral_cos_log_div_eq (by norm_num) hy]
  exact abs_integral_cos_div_sub_log_min_le hlog2 hly hτ (by nlinarith)

end RMF
end HarperUnit6

/- Source: RMF.Analysis.FourierPlancherel -/
section HarperUnit7
open MeasureTheory FourierTransform SchwartzMap

namespace RMF

theorem coeFn_fourier_toLp {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ⇑(𝓕 (h2.toLp) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ ℝ) continuous_inner h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
  intro g hg hgs
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left rfl
  have hg₂ := Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(ℝ, ℂ) := hg₁.toSchwartzMap hg₂ with hGdef
  calc ∫ x, g x • (⇑(𝓕 (h2.toLp) : Lp ℂ 2 volume)) x
      = ((𝓕 (h2.toLp) : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) G := by simp [hGdef]
    _ = ((h2.toLp : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) (𝓕 G) := by
        rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
        rw [Lp.toTemperedDistribution_apply, ← SchwartzMap.fourier_coe]
        exact integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hx])
    _ = ∫ x, g x • 𝓕 f x := by
        have hmul := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℝ) (μ := volume) (ν := volume) (f := f) (g := (G : ℝ → ℂ))
          Real.continuous_fourierChar continuous_inner h1 G.integrable
        have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
          ext
          simp
        rw [hflip] at hmul
        have hmul' : (∫ ξ, 𝓕 f ξ • (G : ℝ → ℂ) ξ)
            = ∫ x, f x • 𝓕 (G : ℝ → ℂ) x := hmul
        have hcomm : ∀ x : ℝ, 𝓕 (G : ℝ → ℂ) x • f x = f x • 𝓕 (G : ℝ → ℂ) x := by
          intro x
          simp only [smul_eq_mul]
          ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hcomm), ← hmul']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change 𝓕 f x * (g x : ℂ) = (g x : ℝ) • 𝓕 f x
        rw [Complex.real_smul, mul_comm]

lemma norm_sq_eq_integral_norm_sq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ a : ℝ, ‖f a‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner f f)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

theorem integral_normSq_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ v : ℝ, ‖f v‖ ^ 2 := by
  have hfour : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2
      = ‖(𝓕 (h2.toLp) : Lp ℂ 2 volume)‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq]
    refine (integral_congr_ae ?_).symm
    filter_upwards [coeFn_fourier_toLp h1 h2] with x hx
    rw [hx]
  have hself : ∫ v : ℝ, ‖f v‖ ^ 2 = ‖(h2.toLp : Lp ℂ 2 volume)‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq]
    refine (integral_congr_ae ?_).symm
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [hfour, hself, Lp.norm_fourier_eq]

end RMF
end HarperUnit7

/- Source: RMF.EulerProduct.LogExpansion -/
section HarperUnit8
open Finset

namespace RMF

lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : |(-x)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 1
  rw [Finset.sum_range_one, abs_neg, show (1 : ℝ) - -x = 1 + x by ring] at h
  norm_num at h
  have h2 : x ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg x, abs_nonneg x]
  calc |Real.log (1 + x) - x| = |-x + Real.log (1 + x)| := by congr 1; ring
    _ ≤ x ^ 2 / (1 - |x|) := h
    _ ≤ 2 * x ^ 2 := h2

lemma abs_log_sub_poly_le {I P x C₀ K : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hC₀ : 0 ≤ C₀)
    (hIP : |I - (1 + P)| ≤ C₀ * x ^ 3) (hP : |P| ≤ K * x ^ 2)
    (hhalf : |I - 1| ≤ 1 / 2) :
    |Real.log I - P| ≤ (2 * (K + C₀) ^ 2 + C₀) * x ^ 3 := by
  have hcube : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hXP : |(I - 1) - P| ≤ C₀ * x ^ 3 := by
    rw [show I - 1 - P = I - (1 + P) by ring]; exact hIP
  have hXbd : |I - 1| ≤ (K + C₀) * x ^ 2 := by
    have h1 := abs_le.mp hXP
    have h2 := abs_le.mp hP
    rw [abs_le]
    constructor <;> nlinarith
  have hlog : |Real.log I - (I - 1)| ≤ 2 * (I - 1) ^ 2 := by
    rw [show I = 1 + (I - 1) by ring]
    simpa using abs_log_one_add_sub_le hhalf
  have hsq : 2 * (I - 1) ^ 2 ≤ 2 * (K + C₀) ^ 2 * x ^ 3 := by
    have h1 : (I - 1) ^ 2 ≤ ((K + C₀) * x ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hXbd 2
    have h2 : x ^ 4 ≤ x ^ 3 := by nlinarith [pow_nonneg hx 3]
    nlinarith [sq_nonneg (K + C₀)]
  linarith [abs_sub_le (Real.log I) (I - 1) P]

lemma abs_log_le_of_rpow_bounds {I t θ r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (ht0 : 0 ≤ t)
    (htθ : t ≤ θ) (hθ : θ < 1) (hlow : (1 - t) ^ r ≤ I) (hhigh : I ≤ ((1 - t)⁻¹) ^ r) :
    |Real.log I| ≤ R * Real.log ((1 - θ)⁻¹) := by
  have ht1 : (0 : ℝ) < 1 - t := by linarith
  have hθ1 : (0 : ℝ) < 1 - θ := by linarith
  have hlogt : Real.log (1 - t) = -Real.log ((1 - t)⁻¹) := by rw [Real.log_inv, neg_neg]
  have hL0 : 0 ≤ Real.log ((1 - t)⁻¹) :=
    Real.log_nonneg (one_le_inv_iff₀.mpr ⟨ht1, by linarith⟩)
  have hLL : Real.log ((1 - t)⁻¹) ≤ Real.log ((1 - θ)⁻¹) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlo : -(r * Real.log ((1 - t)⁻¹)) ≤ Real.log I := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos ht1 r) hlow
    rwa [Real.log_rpow ht1, hlogt, mul_neg] at h
  have hhi : Real.log I ≤ r * Real.log ((1 - t)⁻¹) := by
    have h := Real.log_le_log (lt_of_lt_of_le (Real.rpow_pos_of_pos ht1 r) hlow) hhigh
    rwa [Real.log_rpow (by positivity)] at h
  rw [abs_le]
  constructor <;> nlinarith

lemma le_mul_cube_of_two_regime {x d M C E : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hfine : x ≤ d → E ≤ C * x ^ 3) (hcrude : E ≤ M) :
    E ≤ (C + M / d ^ 3) * x ^ 3 := by
  have hMd : 0 ≤ M / d ^ 3 := div_nonneg hM (by positivity)
  by_cases h : x ≤ d
  · have h1 := hfine h
    have h2 : (0 : ℝ) ≤ M / d ^ 3 * x ^ 3 := mul_nonneg hMd (by positivity)
    nlinarith
  · rw [not_le] at h
    have h3 : d ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hd.le h.le 3
    have h4 : M ≤ M / d ^ 3 * x ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : (0 : ℝ) ≤ C * x ^ 3 := mul_nonneg hC (by positivity)
    nlinarith

theorem exists_abs_log_sub_poly_le {C₀ K M₀ : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hM₀ : 0 ≤ M₀) :
    ∃ C > 0, ∀ I P t : ℝ, 0 ≤ t → t ≤ 1 →
      (t ≤ 1 / 5 → |I - (1 + P)| ≤ C₀ * t ^ 3) → |P| ≤ K * t ^ 2 → |Real.log I| ≤ M₀ →
      |Real.log I - P| ≤ C * t ^ 3 := by
  set δ : ℝ := min (1 / 5) (1 / (2 * (K + C₀ + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ5 : δ ≤ 1 / 5 := min_le_left _ _
  have hδK : (K + C₀) * δ ≤ 1 / 2 := by
    have h : δ ≤ 1 / (2 * (K + C₀ + 1)) := min_le_right _ _
    calc (K + C₀) * δ ≤ (K + C₀) * (1 / (2 * (K + C₀ + 1))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  refine ⟨2 * (K + C₀) ^ 2 + C₀ + 1 + (M₀ + K) / δ ^ 3, by positivity, ?_⟩
  intro I P t ht0 ht1 hfine hP hcrude
  refine le_mul_cube_of_two_regime hδ0 ht0 (by positivity) (by positivity) ?_ ?_
  · 
    intro hsmall
    have hIP := hfine (hsmall.trans hδ5)
    have hhalf : |I - 1| ≤ 1 / 2 := by
      have h1 := abs_le.mp hIP
      have h2 := abs_le.mp hP
      have ht2 : t ^ 2 ≤ δ := by nlinarith [mul_le_mul hsmall hsmall ht0 hδ0.le]
      have hcube : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have hscale : (K + C₀) * t ^ 2 ≤ (K + C₀) * δ :=
        mul_le_mul_of_nonneg_left ht2 (by positivity)
      rw [abs_le]
      constructor <;> nlinarith
    have h := abs_log_sub_poly_le ht0 ht1 hC₀ hIP hP hhalf
    nlinarith [pow_nonneg ht0 3]
  · 
    have hPK : |P| ≤ K :=
      hP.trans (by nlinarith [mul_nonneg hK (by nlinarith : (0 : ℝ) ≤ 1 - t ^ 2)])
    linarith [abs_sub (Real.log I) P]

lemma abs_log_prod_sub_sum_le {S : Finset ℕ} {I a b : ℕ → ℝ} {C : ℝ}
    (hI : ∀ p ∈ S, 0 < I p) (h : ∀ p ∈ S, |Real.log (I p) - a p| ≤ C * b p) :
    |Real.log (∏ p ∈ S, I p) - ∑ p ∈ S, a p| ≤ C * ∑ p ∈ S, b p := by
  rw [Real.log_prod fun p hp => (hI p hp).ne', ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

lemma rpow_neg_pow {x : ℝ} (hx : 0 ≤ x) (σ : ℝ) (n : ℕ) :
    (x ^ (-σ)) ^ n = x ^ (-(n : ℝ) * σ) := by
  rw [← Real.rpow_natCast (x ^ (-σ)) n, ← Real.rpow_mul hx]
  ring_nf

lemma norm_prime_cpow_neg_le {p : ℕ} (hp : p.Prime) {s : ℂ} {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hs : σ₀ ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ₀) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma norm_prime_cpow_neg_pow {p : ℕ} (hp : p.Prime) (s : ℂ) (n : ℕ) :
    ‖(p : ℂ) ^ (-s)‖ ^ n = (p : ℝ) ^ (-(n : ℝ) * s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, rpow_neg_pow (by positivity)]

lemma norm_prime_cpow_neg_sq {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
  rw [norm_prime_cpow_neg_pow hp s 2]; norm_num

lemma norm_prime_cpow_neg_cube {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ ^ 3 = (p : ℝ) ^ (-3 * s.re) := by
  rw [norm_prime_cpow_neg_pow hp s 3]; norm_num

lemma sum_primesBelow_rpow_le {σ σ₀ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hσ : σ₀ ≤ σ) (y : ℕ) :
    ∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-3 * σ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₀) := by
  have hsummable : Summable fun n : ℕ => (n : ℝ) ^ (-3 * σ₀) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (Finset.sum_le_sum fun p hp => ?_).trans
    (Summable.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) hsummable)
  have h1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem abs_log_prod_prime_sub_sum_le {σ₀ C₁ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hC₁ : 0 ≤ C₁)
    {I P : ℂ → ℝ} (hpos : ∀ w : ℂ, ‖w‖ ≤ (2 : ℝ) ^ (-σ₀) → 0 < I w)
    (hloc : ∀ w : ℂ, ‖w‖ ≤ (2 : ℝ) ^ (-σ₀) → |Real.log (I w) - P w| ≤ C₁ * ‖w‖ ^ 3)
    {s : ℂ} (hs : σ₀ ≤ s.re) (y : ℕ) :
    |Real.log (∏ p ∈ Nat.primesBelow y, I ((p : ℂ) ^ (-s)))
        - ∑ p ∈ Nat.primesBelow y, P ((p : ℂ) ^ (-s))|
      ≤ C₁ * ∑' n : ℕ, (n : ℝ) ^ (-3 * σ₀) := by
  have hnorm : ∀ p ∈ Nat.primesBelow y, ‖(p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ₀) := fun p hp =>
    norm_prime_cpow_neg_le (Nat.prime_of_mem_primesBelow hp) (by linarith) hs
  refine (abs_log_prod_sub_sum_le
    (I := fun p : ℕ => I ((p : ℂ) ^ (-s))) (a := fun p : ℕ => P ((p : ℂ) ^ (-s)))
    (b := fun p : ℕ => (p : ℝ) ^ (-3 * s.re))
    (fun p hp => hpos _ (hnorm p hp)) fun p hp => ?_).trans
    (mul_le_mul_of_nonneg_left (sum_primesBelow_rpow_le hσ₀ hs y) hC₁)
  have h := hloc _ (hnorm p hp)
  rwa [norm_prime_cpow_neg_cube (Nat.prime_of_mem_primesBelow hp) s] at h

lemma conj_natCast_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    (starRingEnd ℂ) ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-(starRingEnd ℂ) s) := by
  have harg : ((p : ℂ)).arg ≠ Real.pi := by
    rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have h := Complex.conj_cpow (p : ℂ) (-(starRingEnd ℂ) s) harg
  rw [Complex.conj_natCast, map_neg, Complex.conj_conj] at h
  exact h.symm

lemma natCast_cpow_neg_mul_conj {p : ℕ} (hp : 0 < p) (s₁ s₂ : ℂ) :
    (p : ℂ) ^ (-s₁) * (starRingEnd ℂ) ((p : ℂ) ^ (-s₂))
      = (p : ℂ) ^ (-(s₁ + (starRingEnd ℂ) s₂)) := by
  have hp0 : ((p : ℂ)) ≠ 0 := by
    simpa using hp.ne'
  rw [conj_natCast_cpow_neg hp, ← Complex.cpow_add _ _ hp0]
  ring_nf

lemma re_natCast_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ((p : ℂ) ^ (-s)).re = (p : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log p) := by
  have hp0 : ((p : ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
  have hpR : (0:ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlog : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [Complex.log_re, Complex.ofReal_re, Complex.norm_natCast]
    · rw [Complex.log_im, Complex.ofReal_im,
        show ((p : ℂ)) = ((p : ℝ) : ℂ) by push_cast; ring,
        Complex.arg_ofReal_of_nonneg hpR.le]
  rw [Complex.cpow_def_of_ne_zero hp0, hlog, Complex.exp_re]
  have hre : (((Real.log p : ℝ) : ℂ) * -s).re = -(Real.log p * s.re) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero]
    ring
  have him : (((Real.log p : ℝ) : ℂ) * -s).im = -(Real.log p * s.im) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, add_zero]
    ring
  rw [hre, him, Real.cos_neg, Real.rpow_def_of_pos hpR]
  ring_nf

lemma re_natCast_cpow_neg_mul_conj {p : ℕ} (hp : 0 < p) (s₁ s₂ : ℂ) :
    ((p : ℂ) ^ (-s₁) * (starRingEnd ℂ) ((p : ℂ) ^ (-s₂))).re
      = (p : ℝ) ^ (-(s₁.re + s₂.re)) * Real.cos ((s₁.im - s₂.im) * Real.log p) := by
  rw [natCast_cpow_neg_mul_conj hp, re_natCast_cpow_neg hp, Complex.add_re, Complex.conj_re,
    Complex.add_im, Complex.conj_im, ← sub_eq_add_neg]

end RMF
end HarperUnit8

/- Source: RMF.Probability.Tilting -/
section HarperUnit9
namespace RMF

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Products

variable {Y : ι → Ω → ℝ}

theorem integral_finsetProd_of_iIndepFun (hY : iIndepFun Y μ) (hYm : ∀ i, Measurable (Y i))
    (s : Finset ι) :
    ∫ ω, (∏ i ∈ s, Y i) ω ∂μ = ∏ i ∈ s, ∫ ω, Y i ω ∂μ := by
  have := hY.isProbabilityMeasure
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ← ih]
      exact ((hY.indepFun_finsetProd_of_notMem hYm hj).symm).integral_mul_eq_mul_integral
        (hYm j).aestronglyMeasurable
        (Finset.aestronglyMeasurable_prod _ fun i _ => (hYm i).aestronglyMeasurable)

end Products

theorem map_tilted_comp {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {ν : Measure α} {T : α → β} {f : β → ℝ} (hT : Measurable T) (hf : Measurable f) :
    (ν.tilted (f ∘ T)).map T = (ν.map T).tilted f := by
  have hZ : ∫ y, exp (f y) ∂ν.map T = ∫ x, exp (f (T x)) ∂ν :=
    integral_map hT.aemeasurable hf.exp.aestronglyMeasurable
  ext s hs
  rw [Measure.map_apply hT hs, tilted_apply' _ _ (hT hs), tilted_apply' _ _ hs, hZ,
    setLIntegral_map hs ((hf.exp.div_const _).ennreal_ofReal) hT]
  rfl

section Tilt

variable [DecidableEq ι] {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)] {X : ∀ i, Ω → 𝓧 i}
  {g : ∀ i, 𝓧 i → ℝ} {t : Finset ι}

theorem tilted_finsetSum_iInter_preimage (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hgm : ∀ i, Measurable (g i))
    (hint : ∀ i ∈ t, Integrable (fun ω ↦ exp (g i (X i ω))) μ)
    (s : Finset ι) {A : ∀ i, Set (𝓧 i)} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (μ.tilted fun ω ↦ ∑ i ∈ t, g i (X i ω)) (⋂ i ∈ s, X i ⁻¹' A i)
      = ∏ i ∈ s, (μ.tilted fun ω ↦ if i ∈ t then g i (X i ω) else 0) (X i ⁻¹' A i) := by
  have hprob := hX.isProbabilityMeasure
  
  have hYm : ∀ i, Measurable (fun ω ↦ exp (g i (X i ω))) := fun i ↦ ((hgm i).comp (hXm i)).exp
  have hYindep : iIndepFun (fun i ω ↦ exp (g i (X i ω))) μ :=
    hX.comp (fun i x ↦ exp (g i x)) fun i ↦ (hgm i).exp
  have hZpos : ∀ i ∈ t, 0 < ∫ ω, exp (g i (X i ω)) ∂μ := fun i hi ↦ integral_exp_pos (hint i hi)
  
  have hZtot : (∫ ω, exp (∑ i ∈ t, g i (X i ω)) ∂μ) = ∏ i ∈ t, ∫ ω, exp (g i (X i ω)) ∂μ := by
    rw [← integral_finsetProd_of_iIndepFun hYindep hYm t]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    rw [Finset.prod_apply]
    exact Real.exp_sum t fun i ↦ g i (X i ω)
  
  set d : ∀ i, 𝓧 i → ℝ≥0∞ := fun i x ↦
    ENNReal.ofReal (exp (g i x) / ∫ ω, exp (g i (X i ω)) ∂μ) with hd
  set h : ∀ i, 𝓧 i → ℝ≥0∞ := fun i x ↦
    (if i ∈ s then (A i).indicator 1 x else 1) * (if i ∈ t then d i x else 1) with hh
  have hdm : ∀ i, Measurable (d i) := fun i ↦ ((hgm i).exp.div_const _).ennreal_ofReal
  have hhm : ∀ i, Measurable (h i) := by
    intro i
    refine Measurable.mul ?_ ?_
    · split_ifs with hi
      · exact measurable_one.indicator (hA i hi)
      · exact measurable_const
    · split_ifs
      · exact hdm i
      · exact measurable_const
  have hmeasRect : MeasurableSet (⋂ i ∈ s, X i ⁻¹' A i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ (hXm i) (hA i hi)
  
  have hstep : ∀ ω, (⋂ i ∈ s, X i ⁻¹' A i).indicator
      (fun ω ↦ ENNReal.ofReal
        (exp (∑ i ∈ t, g i (X i ω)) / ∫ ω, exp (∑ i ∈ t, g i (X i ω)) ∂μ)) ω
      = ∏ i ∈ s ∪ t, h i (X i ω) := by
    intro ω
    have hone : (⋂ i ∈ s, X i ⁻¹' A i).indicator (1 : Ω → ℝ≥0∞) ω
        = ∏ i ∈ s, (A i).indicator (1 : 𝓧 i → ℝ≥0∞) (X i ω) := by
      by_cases hω : ∀ i ∈ s, X i ω ∈ A i
      · rw [Set.indicator_of_mem (by simpa using hω)]
        exact (Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hω i hi) _).symm
      · push Not at hω
        obtain ⟨i, his, hi⟩ := hω
        rw [Set.indicator_of_notMem (by simp only [Set.mem_iInter, not_forall]; exact ⟨i, his, hi⟩)]
        exact (Finset.prod_eq_zero his (Set.indicator_of_notMem hi _)).symm
    have hdens : ENNReal.ofReal
        (exp (∑ i ∈ t, g i (X i ω)) / ∫ ω, exp (∑ i ∈ t, g i (X i ω)) ∂μ)
        = ∏ i ∈ t, d i (X i ω) := by
      rw [hZtot, Real.exp_sum, ← Finset.prod_div_distrib,
        ENNReal.ofReal_prod_of_nonneg fun i hi ↦ le_of_lt (div_pos (exp_pos _) (hZpos i hi))]
    have hsplit : (∏ i ∈ s, (A i).indicator (1 : 𝓧 i → ℝ≥0∞) (X i ω)) * ∏ i ∈ t, d i (X i ω)
        = ∏ i ∈ s ∪ t, h i (X i ω) := by
      rw [hh, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    calc _ = (⋂ i ∈ s, X i ⁻¹' A i).indicator (1 : Ω → ℝ≥0∞) ω
              * ENNReal.ofReal
                (exp (∑ i ∈ t, g i (X i ω)) / ∫ ω, exp (∑ i ∈ t, g i (X i ω)) ∂μ) := by
          by_cases hω : ω ∈ ⋂ i ∈ s, X i ⁻¹' A i <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω]
      _ = _ := by rw [hone, hdens, hsplit]
  
  have hfactor : ∀ i, (∫⁻ ω, h i (X i ω) ∂μ)
      = if i ∈ s then (μ.tilted fun ω ↦ if i ∈ t then g i (X i ω) else 0) (X i ⁻¹' A i) else 1 := by
    intro i
    have hpre : ∀ ω, (A i).indicator (1 : 𝓧 i → ℝ≥0∞) (X i ω)
        = (X i ⁻¹' A i).indicator (1 : Ω → ℝ≥0∞) ω := by
      intro ω
      by_cases hω : X i ω ∈ A i <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω, Set.mem_preimage]
    by_cases his : i ∈ s <;> by_cases hit : i ∈ t
    · have hmeas : MeasurableSet (X i ⁻¹' A i) := (hXm i) (hA i his)
      rw [if_pos his]
      simp only [hh, if_pos his, if_pos hit]
      rw [tilted_apply' _ _ hmeas, ← lintegral_indicator hmeas]
      refine lintegral_congr fun ω ↦ ?_
      rw [hpre ω]
      by_cases hω : ω ∈ X i ⁻¹' A i <;>
        simp [hd, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
    · have hmeas : MeasurableSet (X i ⁻¹' A i) := (hXm i) (hA i his)
      rw [if_pos his]
      simp only [hh, if_pos his, if_neg hit, mul_one]
      rw [tilted_const μ 0]
      calc ∫⁻ ω, (A i).indicator (1 : 𝓧 i → ℝ≥0∞) (X i ω) ∂μ
          = ∫⁻ ω, (X i ⁻¹' A i).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := lintegral_congr hpre
        _ = μ (X i ⁻¹' A i) := lintegral_indicator_one hmeas
    · have hone : (μ.tilted fun ω ↦ g i (X i ω)) Set.univ = 1 :=
        @IsProbabilityMeasure.measure_univ _ _ _ (isProbabilityMeasure_tilted (hint i hit))
      rw [if_neg his]
      simp only [hh, if_neg his, if_pos hit, one_mul]
      rw [← hone, tilted_apply' _ _ MeasurableSet.univ, ← setLIntegral_univ]
    · rw [if_neg his]
      simp only [hh, if_neg his, if_neg hit, one_mul]
      simp
  calc (μ.tilted fun ω ↦ ∑ i ∈ t, g i (X i ω)) (⋂ i ∈ s, X i ⁻¹' A i)
      = ∫⁻ ω, ∏ i ∈ s ∪ t, h i (X i ω) ∂μ := by
        rw [tilted_apply' _ _ hmeasRect, ← lintegral_indicator hmeasRect]
        exact lintegral_congr hstep
    _ = ∏ i ∈ s ∪ t, ∫⁻ ω, h i (X i ω) ∂μ :=
        lintegral_prod_eq_prod_lintegral_of_indepFun _ _
          (hX.comp h hhm) fun i ↦ (hhm i).comp (hXm i)
    _ = ∏ i ∈ s ∪ t,
          if i ∈ s then (μ.tilted fun ω ↦ if i ∈ t then g i (X i ω) else 0) (X i ⁻¹' A i) else 1 :=
        Finset.prod_congr rfl fun i _ ↦ hfactor i
    _ = _ := by rw [Finset.prod_ite_mem, Finset.union_inter_cancel_left]

omit [DecidableEq ι] in

theorem iIndepFun_tilted_finsetSum (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hgm : ∀ i, Measurable (g i))
    (hint : ∀ i ∈ t, Integrable (fun ω ↦ exp (g i (X i ω))) μ) :
    iIndepFun X (μ.tilted fun ω ↦ ∑ i ∈ t, g i (X i ω)) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  rw [tilted_finsetSum_iInter_preimage hX hXm hgm hint S hA]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hsingle := tilted_finsetSum_iInter_preimage hX hXm hgm hint {i} (A := A)
    fun j hj ↦ by rw [Finset.mem_singleton] at hj; exact hj ▸ hA i hi
  simpa using hsingle.symm

theorem map_tilted_finsetSum (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hgm : ∀ i, Measurable (g i))
    (hint : ∀ i ∈ t, Integrable (fun ω ↦ exp (g i (X i ω))) μ) (i : ι) :
    (μ.tilted fun ω ↦ ∑ j ∈ t, g j (X j ω)).map (X i)
      = (μ.map (X i)).tilted (if i ∈ t then g i else 0) := by
  have hgim : Measurable (if i ∈ t then g i else (0 : 𝓧 i → ℝ)) := by
    split_ifs
    · exact hgm i
    · exact measurable_const
  have hcomp : ((if i ∈ t then g i else (0 : 𝓧 i → ℝ)) ∘ X i)
      = fun ω ↦ if i ∈ t then g i (X i ω) else 0 := by
    funext ω
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  ext A hA
  have hsingle := tilted_finsetSum_iInter_preimage hX hXm hgm hint {i}
    (A := Function.update (fun j ↦ (Set.univ : Set (𝓧 j))) i A)
    fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      subst hj
      rwa [Function.update_self]
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton,
    Function.update_self] at hsingle
  rw [Measure.map_apply (hXm i) hA, ← map_tilted_comp (hXm i) hgim,
    Measure.map_apply (hXm i) hA, hcomp]
  exact hsingle

omit [DecidableEq ι] in

theorem map_tilted_finsetSum_of_mem (hX : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hgm : ∀ i, Measurable (g i))
    (hint : ∀ i ∈ t, Integrable (fun ω ↦ exp (g i (X i ω))) μ) {i : ι} (hi : i ∈ t) :
    (μ.tilted fun ω ↦ ∑ j ∈ t, g j (X j ω)).map (X i) = (μ.map (X i)).tilted (g i) := by
  classical
  rw [map_tilted_finsetSum hX hXm hgm hint i, if_pos hi]

theorem abs_integral_tilted_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g f : Ω → ℝ} {M K : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hK0 : 0 ≤ K)
    (hgm : AEStronglyMeasurable g μ) (hfm : AEStronglyMeasurable f μ)
    (hg : ∀ᵐ ω ∂μ, |g ω| ≤ M) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ K) :
    |(∫ ω, f ω ∂(μ.tilted g)) - ∫ ω, f ω ∂μ| ≤ 4 * Real.exp 1 * M * K := by
  have hgem : AEStronglyMeasurable (fun ω => Real.exp (g ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hgm
  have hexpbd : ∀ᵐ ω ∂μ, ‖Real.exp (g ω)‖ ≤ Real.exp M := by
    filter_upwards [hg] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (abs_le.1 hω).2
  have hiE : Integrable (fun ω => Real.exp (g ω)) μ :=
    (memLp_top_of_bound hgem (Real.exp M) hexpbd).integrable le_top
  have hiF : Integrable f μ :=
    (memLp_top_of_bound hfm K (by
      filter_upwards [hf] with ω hω
      rwa [Real.norm_eq_abs])).integrable le_top
  have hiEF : Integrable (fun ω => Real.exp (g ω) * f ω) μ :=
    (memLp_top_of_bound (hgem.mul hfm) (Real.exp M * K) (by
      filter_upwards [hexpbd, hf] with ω h1 h2
      change ‖Real.exp (g ω) * f ω‖ ≤ Real.exp M * K
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] at h1
      exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_nonneg _))).integrable le_top
  set Z : ℝ := ∫ ω, Real.exp (g ω) ∂μ with hZdef
  have hZlow : Real.exp (-M) ≤ Z := by
    have hconst : (∫ _ω : Ω, Real.exp (-M) ∂μ) = Real.exp (-M) := by simp
    rw [hZdef, ← hconst]
    refine integral_mono_ae (integrable_const _) hiE ?_
    filter_upwards [hg] with ω hω
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hω).1])
  have hZpos : (0 : ℝ) < Z := lt_of_lt_of_le (Real.exp_pos _) hZlow
  have hZone : |Z - 1| ≤ 2 * M := by
    have hone : (∫ _ω : Ω, (1 : ℝ) ∂μ) = 1 := by simp
    have hsub : Z - 1 = ∫ ω, (Real.exp (g ω) - 1) ∂μ := by
      rw [hZdef, integral_sub hiE (integrable_const _), hone]
    rw [hsub]
    have hbd : ∀ᵐ ω ∂μ, ‖Real.exp (g ω) - 1‖ ≤ 2 * M := by
      filter_upwards [hg] with ω hω
      rw [Real.norm_eq_abs]
      exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
    simpa using norm_integral_le_of_norm_le_const (μ := μ) hbd
  have hdev : ∀ᵐ ω ∂μ, ‖(Real.exp (g ω) - Z) * f ω‖ ≤ 4 * M * K := by
    filter_upwards [hg, hf] with ω hgω hfω
    have h1 : |Real.exp (g ω) - 1| ≤ 2 * M :=
      (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
    have h2 : |Real.exp (g ω) - Z| ≤ 4 * M := by
      rw [show Real.exp (g ω) - Z = (Real.exp (g ω) - 1) + (-(Z - 1)) from by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h2 hfω (abs_nonneg _) (by linarith)).trans_eq (by ring)
  have hiP : Integrable (fun ω => (Real.exp (g ω) - Z) * f ω) μ :=
    (memLp_top_of_bound ((hgem.sub aestronglyMeasurable_const).mul hfm)
      (4 * M * K) hdev).integrable le_top
  
  have h1 : (∫ ω, f ω ∂(μ.tilted g)) = Z⁻¹ * ∫ ω, Real.exp (g ω) * f ω ∂μ := by
    rw [integral_tilted, ← hZdef]
    have hpt : ∀ ω, (Real.exp (g ω) / Z) • f ω = Z⁻¹ * (Real.exp (g ω) * f ω) := by
      intro ω
      rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
    simp_rw [hpt]
    exact integral_const_mul _ _
  have h2 : (∫ ω, (Real.exp (g ω) - Z) * f ω ∂μ)
      = (∫ ω, Real.exp (g ω) * f ω ∂μ) - Z * ∫ ω, f ω ∂μ := by
    have hpt : ∀ ω, (Real.exp (g ω) - Z) * f ω = Real.exp (g ω) * f ω - Z * f ω := by
      intro ω
      ring
    simp_rw [hpt]
    rw [integral_sub hiEF (hiF.const_mul Z), integral_const_mul]
  have hsplit : (∫ ω, f ω ∂(μ.tilted g)) - ∫ ω, f ω ∂μ
      = Z⁻¹ * ∫ ω, (Real.exp (g ω) - Z) * f ω ∂μ := by
    rw [h1, h2, mul_sub, ← mul_assoc, inv_mul_cancel₀ hZpos.ne', one_mul]
  rw [hsplit, abs_mul, abs_of_nonneg (inv_nonneg.2 hZpos.le)]
  have hint : |∫ ω, (Real.exp (g ω) - Z) * f ω ∂μ| ≤ 4 * M * K := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) hdev
  have hZinv : Z⁻¹ ≤ Real.exp 1 := by
    refine (inv_anti₀ (Real.exp_pos (-M)) hZlow).trans ?_
    rw [Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.2 hM1
  have hZi0 : (0 : ℝ) ≤ Z⁻¹ := inv_nonneg.2 hZpos.le
  have hMK : (0 : ℝ) ≤ 4 * M * K := by positivity
  calc Z⁻¹ * |∫ ω, (Real.exp (g ω) - Z) * f ω ∂μ| ≤ Real.exp 1 * (4 * M * K) :=
        mul_le_mul hZinv hint (abs_nonneg _) (Real.exp_pos 1).le
    _ = 4 * Real.exp 1 * M * K := by ring

end Tilt

end RMF
end HarperUnit9
