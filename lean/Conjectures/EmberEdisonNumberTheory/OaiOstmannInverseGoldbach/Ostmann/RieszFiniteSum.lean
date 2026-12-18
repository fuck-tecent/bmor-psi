import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Mathlib.NumberTheory.Chebyshev
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedMultiplierSupply
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Convolution
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.Characters.CharacterRightHalfPlane
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityLocalizedPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAbsoluteRightBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZerosInfinite.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology


theorem PrimitiveComplexCharacter.zeros_infinite (χ : PrimitiveComplexCharacter) :
    (complexCharacterZeros χ).Infinite := by
  intro hfinite
  obtain ⟨R, C, hR, hC, hbound⟩ := completed_logDeriv_bounded_of_finite_zeros χ hfinite
  have hg := (completed_logDeriv_sample_re_tendsto χ).eventually_ge_atTop (C + 1)
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max R 2)
  obtain ⟨n, hn, hnR⟩ := (hg.and hr).exists
  have hsample := characterGammaSample_re_lower χ n
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnr : R ≤ (n : ℝ) := (le_max_left R 2).trans hnR
  have hb := hbound (characterGammaSample χ n) (by linarith)
  have hre := (le_abs_self ((logDeriv χ.completed (characterGammaSample χ n)).re)).trans
    (abs_re_le_norm (logDeriv χ.completed (characterGammaSample χ n)))
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterGammaRealBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped Classical

theorem gammaReal_analyticAt_pos (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gammaℝ z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds (show z ∈ {w : ℂ | 0 < w.re} from hz)] with w hw
  change 0 < w.re at hw
  apply gammaReal_differentiableAt
  intro n hn
  have hh := congrArg Complex.re hn
  simp only [div_ofNat_re, neg_re, natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem gammaReal_logDeriv_real_bound : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 1 ≤ t → t ≤ 3 → ‖logDeriv Complex.Gammaℝ (t : ℂ)‖ ≤ C := by
  have hc : ContinuousOn (fun t : ℝ => logDeriv Complex.Gammaℝ (t : ℂ)) (Icc 1 3) := by
    intro t ht
    have htpos : 0 < (t : ℂ).re := by simp; linarith [ht.1]
    have ha := gammaReal_analyticAt_pos (t : ℂ) htpos
    exact ((ha.deriv.div ha (Complex.Gammaℝ_ne_zero_of_re_pos htpos)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro t ht ht'
  exact (hC t ⟨ht, ht'⟩).trans (by linarith [le_abs_self C])

theorem characterGamma_real_logDeriv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℝ), 1 < s → s ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) (s : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := gammaReal_logDeriv_real_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs'
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs.le (by linarith)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := (s : ℂ))
      (gammaReal_analyticAt_pos ((s : ℂ) + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by linarith) (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LowHeightArchimedean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set

 theorem gammaReal_logDeriv_rectangle_bound : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 → |z.im| ≤ 2 →
      ‖logDeriv Complex.Gammaℝ z‖ ≤ C := by
  let K : Set ℂ := Icc (1 : ℝ) 3 ×ℂ Icc (-2 : ℝ) 2
  have hc : ContinuousOn (logDeriv Complex.Gammaℝ) K := by
    intro z hz
    have hzpos : 0 < z.re := by have := hz.1.1; linarith
    have ha := gammaReal_analyticAt_pos z hzpos
    exact (ha.deriv.div ha (Complex.Gammaℝ_ne_zero_of_re_pos hzpos)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro z hz hz' hi
  exact (hC z ⟨⟨hz, hz'⟩, abs_le.mp hi⟩).trans (by linarith [le_abs_self C])

theorem characterGamma_low_height_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) s‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := gammaReal_logDeriv_rectangle_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs' hi
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs.le (by linarith) hi
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := s)
      (gammaReal_analyticAt_pos (s + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by simp; linarith) (by simp; linarith) (by simpa using hi)


theorem vonMangoldt_low_height_pole_error : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s - (s - 1)⁻¹‖ ≤ C := by
  let F := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1)
  let K : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-2 : ℝ) 2
  have hc : ContinuousOn F K :=
    (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1)).mono
      (fun _ hs => hs.1.1)
  obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro s hs hs' hi
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have he := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux hunit hs
  rw [residue_one_eq_vonMangoldt] at he
  simp only [Nat.totient_one, Nat.cast_one, inv_one, one_div] at he
  change F s = _ at he
  rw [← he]
  exact (hC s ⟨⟨hs.le, hs'⟩, abs_le.mp hi⟩).trans (by linarith [le_abs_self C])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterContourGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_L_contour_strip_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), -(3 / 4 : ℝ) ≤ s.re → s.re ≤ 5 →
      ‖χ.L s‖ ≤ C * (χ.modulus : ℝ) ^ 4 * (6 + |s.im|) * Real.exp (Real.pi * |s.im|) := by
  obtain ⟨A, hA, hleft⟩ := character_L_left_growth
  refine ⟨max A 4, lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  intro χ s hs hs'
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  by_cases hl : s.re ≤ 1 / 2
  · apply (hleft χ s hs hl).trans
    gcongr
    · exact le_max_left _ _
    · norm_num
  · have hpos : 0 < s.re := by linarith
    have hn : ‖s‖ ≤ 5 + |s.im| := by
      apply (Complex.norm_le_abs_re_add_abs_im s).trans
      rw [abs_of_pos hpos]
      linarith
    have hb : ‖χ.L s‖ ≤ 4 * (χ.modulus : ℝ) * (5 + |s.im|) := by
      apply (χ.L_norm_bound_positive s hpos).trans
      apply (div_le_iff₀ hpos).mpr
      have hp : ‖s‖ * ((χ.modulus : ℝ) + 1) ≤ (5 + |s.im|) * (2 * (χ.modulus : ℝ)) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
      nlinarith [mul_nonneg (by positivity : 0 ≤ (χ.modulus : ℝ) * (5 + |s.im|))
        (by linarith : 0 ≤ s.re - 1 / 2)]
    calc
      _ ≤ 4 * (χ.modulus : ℝ) * (5 + |s.im|) := hb
      _ ≤ 4 * (χ.modulus : ℝ) ^ 4 * (6 + |s.im|) := by
        gcongr
        · exact le_self_pow₀ hq (by norm_num)
        · norm_num
      _ ≤ max A 4 * (χ.modulus : ℝ) ^ 4 * (6 + |s.im|) := by
        gcongr
        exact le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothPrimePowerRemoval.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

 theorem primeMeanTest_nat_support (X : ℝ) (hX : 0 < X) (n : ℕ)
    (hn : n ∉ Finset.Ioc 0 ⌊X⌋₊) : primeMeanTest (n / X) = 0 := by
  apply primeMeanTest_zero_outside
  intro h
  apply hn
  rw [Finset.mem_Ioc]
  constructor
  · by_contra hz
    have : n = 0 := by omega
    subst n
    norm_num at h
  · apply (Nat.le_floor_iff hX.le).mpr
    have hh := (div_le_iff₀ hX).mp h.2
    linarith

 theorem smoothMangoldtMean_eq_sum (q : ℕ) (χ : DirichletCharacter ℂ q)
    (X : ℝ) (hX : 0 < X) :
    smoothMangoldtMean q χ X = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * primeMeanTest (n / X) := by
  apply tsum_eq_sum
  intro n hn
  rw [primeMeanTest_nat_support X hX n hn, Complex.ofReal_zero, mul_zero]

 theorem nonprime_mangoldt_sum (X : ℝ) :
    (∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) = Chebyshev.psi X - Chebyshev.theta X := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊)
    Nat.Prime (fun n => ArithmeticFunction.vonMangoldt n)
  have hp : (∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n) = Chebyshev.theta X := by
    apply Finset.sum_congr rfl
    intro n hn
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2
  rw [hp] at h
  change Chebyshev.theta X + _ = Chebyshev.psi X at h
  linarith

noncomputable def smoothPrimeSum (g : ℕ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
    (Real.log n : ℂ) * g n * primeMeanTest (n / X)

 theorem smooth_mangoldt_prime_error (g : ℕ → ℂ) (X B : ℝ)
    (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hg : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖g n‖ ≤ B) :
    ‖(∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * g n * primeMeanTest (n / X)) -
      smoothPrimeSum g X‖ ≤ B * (2 * Real.sqrt X * Real.log X) := by
  have he : (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * g n * primeMeanTest (n / X)) -
      smoothPrimeSum g X =
      ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * g n * primeMeanTest (n / X) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊) Nat.Prime
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * g n * primeMeanTest (n / X))
    have hp : (∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
        (ArithmeticFunction.vonMangoldt n : ℂ) * g n * primeMeanTest (n / X)) =
        smoothPrimeSum g X := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
    rw [hp] at h
    exact (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)).symm
  rw [he]
  calc
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * g n * primeMeanTest (n / X)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        B * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (primeMeanTest_nonneg _)]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n * B * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg n (Finset.mem_filter.mp hn).1)
            ArithmeticFunction.vonMangoldt_nonneg) (primeMeanTest_le_one _)
            (primeMeanTest_nonneg _) (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hB)
        _ = _ := by ring
    _ = B * (Chebyshev.psi X - Chebyshev.theta X) := by
      rw [← Finset.mul_sum, nonprime_mangoldt_sum]
    _ ≤ B * (2 * Real.sqrt X * Real.log X) :=
      mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hX)) hB

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDivisorMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_divisor_count_as_sum (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (n.divisors.card : ℝ) = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then (1 : ℝ) else 0 := by
  have he : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨h.2, by have hpos := (Finset.mem_Icc.mp hn).1; omega⟩
    · intro h
      have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hdpos := Nat.pos_of_dvd_of_pos h.1 hpos
      exact ⟨⟨hdpos, (Nat.le_of_dvd hpos h.1).trans (Finset.mem_Icc.mp hn).2⟩, h.1⟩
  rw [← Finset.sum_filter, he]
  simp

 theorem density_divisor_square_as_sum (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (n.divisors.card : ℝ) ^ 2 = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      if d.lcm e ∣ n then (1 : ℝ) else 0 := by
  rw [density_divisor_count_as_sum N n hn, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;>
    simp [Nat.lcm_dvd_iff, hd, he]

 theorem density_divisor_square_sum (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2) ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 := by
  calc
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        ((N / d.lcm e : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (fun n hn => density_divisor_square_as_sum N n hn)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast positiveMultipliers_dvd_card N (d.lcm e)
    _ ≤ (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        ((d.lcm e : ℕ) : ℝ)⁻¹ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro e _
      simpa only [div_eq_mul_inv] using
        (Nat.cast_div_le (m := N) (n := d.lcm e) (α := ℝ))
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_lcm_sum_le_log_cube N) (Nat.cast_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityHarmonicDivisors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_harmonic_multiples (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), (n : ℝ)⁻¹) =
      (d : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / d), (k : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun k _ => d * k)
  · intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hu := (Nat.le_div_iff_mul_le hd).mp hkN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hd hk1, by simpa only [mul_comm] using hu⟩, dvd_mul_right d k⟩
  · intro k _ l _ hkl
    exact Nat.eq_of_mul_eq_mul_left hd hkl
  · intro n hn
    obtain ⟨hnN, hdn⟩ := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp hnN).1
    have hdle : d ≤ n := Nat.le_of_dvd hn1 hdn
    refine ⟨n / d, Finset.mem_Icc.mpr ⟨Nat.div_pos hdle hd,
      Nat.div_le_div_right (Finset.mem_Icc.mp hnN).2⟩, ?_⟩
    exact Nat.mul_div_cancel' hdn
  · intro k _
    rw [Nat.cast_mul, mul_inv_rev, mul_comm]

 theorem density_harmonic_multiples_le (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), (n : ℝ)⁻¹) ≤
      (d : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  rw [density_harmonic_multiples N d hd]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) (fun _ _ _ => by positivity)

 theorem density_divisor_square_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / n) ≤
      (1 + Real.log N) ^ 4 := by
  let H : ℝ := ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hHlog : H ≤ 1 + Real.log N := by
    simpa only [H, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  have hexp (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (n.divisors.card : ℝ) ^ 2 / n =
      ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        if d.lcm e ∣ n then (n : ℝ)⁻¹ else 0 := by
    rw [density_divisor_square_as_sum N n hn, div_eq_mul_inv]
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  calc
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => d.lcm e ∣ n), (n : ℝ)⁻¹ := by
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_filter]
    _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        ((d.lcm e : ℕ) : ℝ)⁻¹ * H := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      apply density_harmonic_multiples_le
      exact Nat.lcm_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1
    _ = (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
        ((d.lcm e : ℕ) : ℝ)⁻¹) * H := by simp only [Finset.sum_mul]
    _ ≤ (1 + Real.log N) ^ 3 * H :=
      mul_le_mul_of_nonneg_right (reciprocal_lcm_sum_le_log_cube N) hH
    _ ≤ (1 + Real.log N) ^ 3 * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left hHlog (pow_nonneg (hH.trans hHlog) 3)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def densityMobiusCutoff (X n : ℕ) : ℂ :=
  if n ≤ X then (ArithmeticFunction.moebius n : ℂ) else 0

noncomputable def densityDetectorCoefficient (X n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, densityMobiusCutoff X d

 theorem densityMobiusCutoff_norm (X n : ℕ) : ‖densityMobiusCutoff X n‖ ≤ 1 := by
  unfold densityMobiusCutoff
  split_ifs
  · norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  · simp

 theorem densityDetectorCoefficient_norm (X n : ℕ) :
    ‖densityDetectorCoefficient X n‖ ≤ n.divisors.card := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
      Finset.sum_le_sum (fun d _ => densityMobiusCutoff_norm X d)
    _ = _ := by simp

 theorem densityDetectorCoefficient_initial (X n : ℕ) (hn : n ≤ X) :
    densityDetectorCoefficient X n = if n = 1 then 1 else 0 := by
  have he : densityDetectorCoefficient X n = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℂ) := by
    apply Finset.sum_congr rfl
    intro d hd
    unfold densityMobiusCutoff
    exact ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans hn)
  rw [he]
  have hm := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ))
  rw [ArithmeticFunction.coe_zeta_mul_apply] at hm
  simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using hm

 theorem densityDetectorCoefficient_one {X : ℕ} (hX : 1 ≤ X) :
    densityDetectorCoefficient X 1 = 1 := by
  rw [densityDetectorCoefficient_initial X 1 hX, ite_eq_left rfl]

 theorem densityDetectorCoefficient_small {X n : ℕ} (hn : 2 ≤ n) (hX : n ≤ X) :
    densityDetectorCoefficient X n = 0 := by
  rw [densityDetectorCoefficient_initial X n hX, ite_eq_right (by omega)]

 theorem densityDetectorCoefficient_energy (X N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖densityDetectorCoefficient X n‖ ^ 2) ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 := by
  apply (Finset.sum_le_sum (fun n _ =>
    pow_le_pow_left₀ (norm_nonneg _) (densityDetectorCoefficient_norm X n) 2)).trans
  exact density_divisor_square_sum N

 theorem densityDetectorCoefficient_harmonic_energy (X N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖densityDetectorCoefficient X n‖ ^ 2 / n) ≤
      (1 + Real.log N) ^ 4 := by
  apply (Finset.sum_le_sum (fun n _ =>
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (densityDetectorCoefficient_norm X n) 2)
      (Nat.cast_nonneg n))).trans
  exact density_divisor_square_harmonic N

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityMollifierProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def densityMollifierCoefficient {q : ℕ} (X : ℕ)
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * densityMobiusCutoff X n

noncomputable def densityMollifier {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s

 theorem density_detector_convolution {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    LSeries.convolution (fun n : ℕ => χ (n : ZMod q)) (densityMollifierCoefficient X χ) =
      fun n : ℕ => χ (n : ZMod q) * densityDetectorCoefficient X n := by
  funext n
  rw [LSeries.convolution_def]
  change (∑ p ∈ n.divisorsAntidiagonal,
    χ (p.1 : ZMod q) * (χ (p.2 : ZMod q) * densityMobiusCutoff X p.2)) = _
  calc
    _ = χ (n : ZMod q) * ∑ p ∈ n.divisorsAntidiagonal, densityMobiusCutoff X p.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [← mul_assoc, ← map_mul, ← Nat.cast_mul, hm]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ b => densityMobiusCutoff X b)]
      rfl

 theorem densityMollifier_eq_LSeries {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    densityMollifier X χ s = LSeries (densityMollifierCoefficient X χ) s := by
  have hout (n : ℕ) (hn : n ∉ Finset.Icc 1 X) :
      LSeries.term (densityMollifierCoefficient X χ) s n = 0 := by
    by_cases hn0 : n = 0
    · subst n; simp
    · have hnX : ¬n ≤ X := by simp only [Finset.mem_Icc] at hn; omega
      rw [LSeries.term_of_ne_zero hn0]
      simp only [densityMollifierCoefficient, densityMobiusCutoff, ite_eq_right hnX, mul_zero, zero_div]
  rw [LSeries, tsum_eq_sum hout]
  apply Finset.sum_congr rfl
  intro n hn
  have hnn := Finset.mem_Icc.mp hn
  rw [LSeries.term_of_ne_zero (by omega : n ≠ 0)]
  simp only [densityMollifierCoefficient, densityMobiusCutoff, ite_eq_left hnn.2]

 theorem densityMollifierCoefficient_norm {q : ℕ} [NeZero q] (X n : ℕ)
    (χ : DirichletCharacter ℂ q) : ‖densityMollifierCoefficient X χ n‖ ≤ 1 := by
  rw [densityMollifierCoefficient, norm_mul]
  exact (mul_le_mul (χ.norm_le_one _) (densityMobiusCutoff_norm X n)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

 theorem density_mollifier_L_product {q : ℕ} [NeZero q] (X : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * densityDetectorCoefficient X n) s =
      DirichletCharacter.LFunction χ s * densityMollifier X χ s := by
  rw [← density_detector_convolution X χ,
    LSeries_convolution' (χ.LSeriesSummable_of_one_lt_re hs)
      (LSeriesSummable_of_bounded_of_one_lt_re
        (fun n _ => densityMollifierCoefficient_norm X n χ) hs),
    DirichletCharacter.LFunction_eq_LSeries χ hs, densityMollifier_eq_LSeries]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_character_self_convolution {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.convolution (fun n : ℕ => χ (n : ZMod q)) (fun n : ℕ => χ (n : ZMod q)) =
      fun n : ℕ => χ (n : ZMod q) * (n.divisors.card : ℂ) := by
  funext n
  rw [LSeries.convolution_def]
  calc
    _ = ∑ _p ∈ n.divisorsAntidiagonal, χ (n : ZMod q) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ _ => χ (n : ZMod q))]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

 theorem density_square_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (n.divisors.card : ℂ)) s =
      DirichletCharacter.LFunction χ s ^ 2 := by
  rw [← density_character_self_convolution χ,
    LSeries_convolution' (χ.LSeriesSummable_of_one_lt_re hs)
      (χ.LSeriesSummable_of_one_lt_re hs), ← DirichletCharacter.LFunction_eq_LSeries χ hs]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityWindowEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators SchwartzMap FourierTransform

 theorem density_schwartz_square_integrable (W : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => ‖W x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm W.continuous.aestronglyMeasurable).mp (W.memLp 2)

 theorem density_height_window_bound {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (c h T : ℝ) (hc : 0 < c) (hh : 0 < h)
    (hwindow : h * T ≤ 1) (hW : ∀ t, |t| ≤ 1 → c ≤ ‖𝓕 W t‖)
    (a : ι → ℂ) (freq : ι → ℝ) :
    h ^ 2 * c ^ 2 * (∫ t in Icc (-T) T,
      ‖∑ j, a j * realAdditivePhase (-(freq j * t))‖ ^ 2) ≤
        ∫ x : ℝ, ‖∑ j, a j * W ((x - freq j) / h)‖ ^ 2 := by
  let P := densityLocalizedPolynomial W h hh a freq
  have hi : Integrable (fun t : ℝ => ‖𝓕 P t‖ ^ 2) :=
    density_schwartz_square_integrable (𝓕 P)
  have hl : IntegrableOn (fun t : ℝ => h ^ 2 * c ^ 2 *
      ‖∑ j, a j * realAdditivePhase (-(freq j * t))‖ ^ 2) (Icc (-T) T) := by
    apply ContinuousOn.integrableOn_Icc
    apply Continuous.continuousOn
    unfold realAdditivePhase
    fun_prop
  have hm : (∫ t in Icc (-T) T, h ^ 2 * c ^ 2 *
      ‖∑ j, a j * realAdditivePhase (-(freq j * t))‖ ^ 2) ≤
        ∫ t in Icc (-T) T, ‖𝓕 P t‖ ^ 2 := by
    apply setIntegral_mono_on hl hi.integrableOn measurableSet_Icc
    intro t ht
    exact density_localized_pointwise_bound W c h T hc hh hwindow hW a freq t
      (abs_le.mpr ht)
  rw [integral_const_mul] at hm
  have hb := setIntegral_le_integral (s := Icc (-T) T) hi
    (Filter.Eventually.of_forall (fun t => sq_nonneg ‖𝓕 P t‖))
  apply (hm.trans hb).trans_eq
  rw [SchwartzMap.integral_norm_sq_fourier]
  apply integral_congr_ae
  filter_upwards with x
  rw [show P = densityLocalizedPolynomial W h hh a freq from rfl,
    densityLocalizedPolynomial_apply]

 theorem density_shifted_window_square (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (v : ℝ) :
    (∫ x : ℝ, ‖W ((x - v) / h)‖ ^ 2) = h * ∫ x : ℝ, ‖W x‖ ^ 2 := by
  have ht := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => ‖W (x / h)‖ ^ 2) (-v)
  simp only [sub_eq_add_neg] at ⊢
  rw [ht]
  simpa only [abs_of_pos hh, smul_eq_mul] using
    Measure.integral_comp_div (fun x : ℝ => ‖W x‖ ^ 2) h

 theorem density_shifted_window_integrable (W : 𝓢(ℝ, ℂ)) (h : ℝ)
    (hh : 0 < h) (v : ℝ) :
    Integrable (fun x : ℝ => ‖W ((x - v) / h)‖ ^ 2) := by
  have hi := density_schwartz_square_integrable
    ((positiveDilate W h⁻¹ (inv_pos.mpr hh)).compSubConstCLM ℂ v)
  simpa only [SchwartzMap.compSubConstCLM_apply, positiveDilate_apply,
    div_eq_inv_mul] using hi

 theorem density_localized_square_integrable {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ι → ℂ) (freq : ι → ℝ) :
    Integrable (fun x : ℝ => ‖∑ j, a j * W ((x - freq j) / h)‖ ^ 2) := by
  simpa only [densityLocalizedPolynomial_apply] using
    density_schwartz_square_integrable (densityLocalizedPolynomial W h hh a freq)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

noncomputable def principalMangoldtCoefficient (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

theorem principalMangoldt_riesz_term_norm (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term principalMangoldtCoefficient (rieszMellinLine σ t) n‖ =
      ‖LSeries.term principalMangoldtCoefficient (σ : ℂ) n‖ := by
  simp [LSeries.norm_term_eq]

theorem principalMangoldt_riesz_term_continuous (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term principalMangoldtCoefficient (rieszMellinLine σ t) n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div ((rieszMellinLine_continuous σ).const_cpow
      (.inl (by exact_mod_cast hn))) (fun _ => Complex.cpow_ne_zero_iff.mpr
        (.inl (by exact_mod_cast hn)))

noncomputable def principalRieszMean (X : ℝ) : ℂ :=
  ∑' n : ℕ, principalMangoldtCoefficient n * rieszPrimeTest (n / X)

noncomputable def principalRieszVerticalTerm
    (X σ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (principalMangoldtCoefficient) (rieszMellinLine σ t) n *
    rieszVerticalWeight X σ t

theorem principalRieszVerticalTerm_norm
    (X σ : ℝ) (n : ℕ) (t : ℝ) :
    ‖principalRieszVerticalTerm X σ n t‖ =
      ‖LSeries.term (principalMangoldtCoefficient) (σ : ℂ) n‖ *
        ‖rieszVerticalWeight X σ t‖ := by
  rw [principalRieszVerticalTerm, norm_mul, principalMangoldt_riesz_term_norm]

theorem principalRieszVerticalTerm_integrable
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    Integrable (principalRieszVerticalTerm X σ n) := by
  apply ((rieszVerticalWeight_integrable X σ hX hσ).norm.const_mul
    ‖LSeries.term (principalMangoldtCoefficient) (σ : ℂ) n‖).mono'
  · exact ((principalMangoldt_riesz_term_continuous σ n).mul
      (rieszVerticalWeight_continuous X σ hX (by linarith))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => (principalRieszVerticalTerm_norm X σ n t).le)

theorem principalRieszVerticalTerm_summable_norm
    (X σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n => ∫ t : ℝ, ‖principalRieszVerticalTerm X σ n t‖) := by
  have hsum : LSeriesSummable (principalMangoldtCoefficient) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  have hs := hsum.norm.mul_right (∫ t : ℝ, ‖rieszVerticalWeight X σ t‖)
  apply hs.congr
  intro n
  simp only [principalRieszVerticalTerm_norm, integral_const_mul]

theorem principalMangoldt_riesz_term_inversion
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, principalRieszVerticalTerm X σ n t) =
      principalMangoldtCoefficient n * rieszPrimeTest (n / X) := by
  by_cases hn : n = 0
  · subst n
    simp [principalRieszVerticalTerm, principalMangoldtCoefficient]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkernel (t : ℝ) : principalRieszVerticalTerm X σ n t =
      principalMangoldtCoefficient n *
        (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
          rieszMellinKernel (rieszMellinLine σ t) := by
    rw [principalRieszVerticalTerm, LSeries.term_of_ne_zero hn, rieszVerticalWeight,
      Complex.cpow_neg, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hnR.le hX.le, inv_div]
    push_cast
    ring
  simp_rw [hkernel, mul_assoc]
  rw [integral_const_mul]
  have hinv := rieszPrimeTest_mellin_inversion σ ((n : ℝ) / X) hσ (div_pos hnR hX)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
      rieszMellinKernel (rieszMellinLine σ t)) = _ at hinv
  rw [← hinv]
  ring

theorem principalRieszMean_eq_vertical_logDerivative
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 < σ) :
    principalRieszMean X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        (-logDeriv riemannZeta (rieszMellinLine σ t)) * rieszVerticalWeight X σ t := by
  unfold principalRieszMean
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, principalRieszVerticalTerm X σ n t :=
      tsum_congr (fun n => (principalMangoldt_riesz_term_inversion X σ hX hσ.le n).symm)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' n : ℕ, ∫ t : ℝ, principalRieszVerticalTerm X σ n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑' n : ℕ, principalRieszVerticalTerm X σ n t := by
      rw [integral_tsum_of_summable_integral_norm
        (principalRieszVerticalTerm_integrable X σ hX hσ.le)
        (principalRieszVerticalTerm_summable_norm X σ hσ)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [show (∑' n : ℕ, principalRieszVerticalTerm X σ n t) =
        LSeries (principalMangoldtCoefficient) (rieszMellinLine σ t) * rieszVerticalWeight X σ t from tsum_mul_right]
      have he := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := rieszMellinLine σ t) (by simpa using hσ)
      have he' : LSeries principalMangoldtCoefficient (rieszMellinLine σ t) =
          -logDeriv riemannZeta (rieszMellinLine σ t) := by
        change LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) _ = _
        simpa only [logDeriv_apply, neg_div] using he
      rw [he']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SparsePrincipalMean.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem sparsePrimitiveCoefficient_principal {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) :
    sparsePrimitiveCoefficient p E t K none =
      sparseTruncatedMellinCoefficient p E t K (fun _ => 1) := by
  have hlabel : sparsePrimitiveLabel p (fun _ => 1) = none := by
    simp [sparsePrimitiveLabel, sparseProductCharacter, primitiveCharacterReduction]
  rw [← hlabel]
  exact injectiveCoefficient_apply _ (sparsePrimitiveLabel_injective p hc) _ _

theorem productCharacter_unit_sum {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (χ : ∀ i, MulChar (ZMod (p i)) ℂ) :
    (∑ x : (∀ i, (ZMod (p i))ˣ), ∏ i, χ i (x i)) =
      if χ = (fun _ => 1) then ∏ i, (Fintype.card (ZMod (p i))ˣ : ℂ) else 0 := by
  rw [← Fintype.prod_sum (fun i (x : (ZMod (p i))ˣ) => χ i x)]
  simp_rw [sum_mulChar_units_eq_ite]
  by_cases hχ : χ = (fun _ => 1)
  · subst χ
    simp
  · rw [ite_eq_right hχ]
    obtain ⟨i, hi⟩ : ∃ i, χ i ≠ 1 := by
      by_contra! hh
      exact hχ (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sparsePrimitiveCoefficient_unit_mean {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) :
    sparsePrimitiveCoefficient p E t K none =
      (∏ i, (Fintype.card (ZMod (p i))ˣ : ℂ)⁻¹) *
        ∑ x : (∀ i, (ZMod (p i))ˣ),
          elementaryTruncation (fun i => sparseAdditiveKernel (E i) t (x i)) K ^ 2 := by
  have hsum : (∑ x : (∀ i, (ZMod (p i))ˣ),
      elementaryTruncation (fun i => sparseAdditiveKernel (E i) t (x i)) K ^ 2) =
      sparseTruncatedMellinCoefficient p E t K (fun _ => 1) *
        ∏ i, (Fintype.card (ZMod (p i))ˣ : ℂ) := by
    simp_rw [sparseWeight_mellin_expansion]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, productCharacter_unit_sum]
    simp
  rw [hsum, sparsePrimitiveCoefficient_principal p hc, Finset.prod_inv_distrib]
  have hd : (∏ i, (Fintype.card (ZMod (p i))ˣ : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Fintype.card_ne_zero
  field_simp

noncomputable def unitNonzeroResidueEquiv (p : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ ≃ NonzeroResidue p where
  toFun u := ⟨u, Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩⟩
  invFun x := Units.mk0 x.val (Finset.mem_erase.mp x.property).1
  left_inv u := by apply Units.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

theorem sparsePrimitiveCoefficient_tensor_mean {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (E : ∀ i, Finset (ZMod (p i))) (t : ℝ) (K : ℕ) :
    sparsePrimitiveCoefficient p E t K none =
      tensorUnitMean p (fun x => elementaryTruncation
        (fun i => sparseAdditiveKernel (E i) t (x i)) K ^ 2) := by
  rw [sparsePrimitiveCoefficient_unit_mean p hc]
  unfold tensorUnitMean
  have hcard (i : Fin n) : (Fintype.card (ZMod (p i))ˣ : ℂ) = (p i : ℂ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : (p i).Prime).one_lt.le, Nat.cast_one]
  simp only [hcard]
  congr 1
  let e := Equiv.piCongrRight (fun i : Fin n => unitNonzeroResidueEquiv (p i))
  have he := e.sum_comp (fun x => elementaryTruncation
    (fun i => sparseAdditiveKernel (E i) t ((x i : NonzeroResidue (p i)) : ZMod (p i))) K ^ 2)
  exact he

theorem sparsePrimitiveCoefficient_real_mean {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) :
    sparsePrimitiveCoefficient p (fun i => largeTransformSpectrum (normalizedResidueTransform (S i)))
      (17 / 20) K none = (tensorRealUnitMean p (sparseSubsetWeight p S K) : ℂ) := by
  rw [sparsePrimitiveCoefficient_tensor_mean p hc, ← tensorUnitMean_ofReal]
  apply congrArg (tensorUnitMean p)
  funext x
  exact (sparseSubsetWeight_complex p S K x).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaAbsoluteRightBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex LSeries
open scoped ComplexOrder

theorem zeta_logDeriv_right_pole_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ‖logDeriv riemannZeta s‖ ≤ 1 / (s.re - 1) + C := by
  obtain ⟨C, hC, hb⟩ := exists_vonMangoldt_series_bound
  refine ⟨C, hC, ?_⟩
  intro s hs hs2
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have ha : LSeriesSummable a (s.re : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht : LSeriesSummable a s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hn (n : ℕ) : ‖LSeries.term a s n‖ = ‖LSeries.term a (s.re : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  have hr (n : ℕ) : ‖LSeries.term a (s.re : ℂ) n‖ = (LSeries.term a (s.re : ℂ) n).re := by
    have hp : (0 : ℂ) ≤ a n := by
      change (0 : ℂ) ≤ (ArithmeticFunction.vonMangoldt n : ℂ)
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hh := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg hp s.re))
    simpa only [Complex.ofReal_re] using hh.symm
  have he := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries a s = _ at he
  calc
    _ = ‖LSeries a s‖ := by rw [he, logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term a s n‖ := norm_tsum_le_tsum_norm ht.norm
    _ = ∑' n, ‖LSeries.term a (s.re : ℂ) n‖ := tsum_congr hn
    _ = (LSeries a (s.re : ℂ)).re := by simp_rw [hr]; exact (Complex.re_tsum ha).symm
    _ ≤ ‖LSeries a (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ _ := hb s.re hs hs2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterHeightZeroCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem criticalZerosUpTo_card_bound (χ : PrimitiveComplexCharacter) (T : ℝ) (hT : 0 ≤ T) :
    ((criticalZerosUpTo χ T).card : ℝ) ≤
      (32 / Real.log (14 / 13)) * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)) := by
  calc
    _ = ∑ _z ∈ criticalZerosUpTo χ T, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ criticalZerosUpTo χ T, (characterZeroOrder χ z : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      have he := (mem_criticalZerosUpTo.mp hz).1.2.2
      have ho := (characterZeroOrder_pos_iff χ z).mpr he
      have hi : (1 : ℤ) ≤ characterZeroOrder χ z := ho
      exact_mod_cast hi
    _ ≤ _ := χ.full_zero_sum_rate T hT _ (by
      intro z hz
      obtain ⟨hz, hi⟩ := mem_criticalZerosUpTo.mp hz
      exact ⟨hz.1, hz.2.1, hi⟩)

theorem criticalZerosUpTo_card_polynomial (χ : PrimitiveComplexCharacter) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      ((criticalZerosUpTo χ (T + 4)).card : ℝ) ≤ C * (T + 5) ^ 2 := by
  let A := 32 / Real.log (14 / 13 : ℝ)
  have hA : 0 < A := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hq : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  refine ⟨2 * A * χ.modulus, by positivity, ?_⟩
  intro T hT
  have hh := criticalZerosUpTo_card_bound χ (T + 4) (by linarith)
  have hl : Real.log ((χ.modulus : ℝ) * (T + 4 + 2)) ≤
      (χ.modulus : ℝ) * (T + 4 + 2) := by
    have he := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (χ.modulus : ℝ) * (T + 4 + 2))
    linarith
  have hx : T + 4 + 2 ≤ 2 * (T + 5) := by linarith
  calc
    _ ≤ A * (T + 4 + 1) * Real.log ((χ.modulus : ℝ) * (T + 4 + 2)) := hh
    _ ≤ A * (T + 4 + 1) * ((χ.modulus : ℝ) * (2 * (T + 5))) := by
      exact mul_le_mul_of_nonneg_left
        (hl.trans (mul_le_mul_of_nonneg_left hx hq.le)) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszFiniteSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem rieszPrimeTest_scale (X y : ℝ) (hX : 0 < X) :
    rieszPrimeTest (y / X) = ((max (X - y) 0 / X : ℝ) : ℂ) := by
  by_cases hy : y ≤ X
  · have hdiv : y / X ≤ 1 := (div_le_one hX).mpr hy
    rw [rieszPrimeTest, max_eq_left (by linarith : 0 ≤ 1 - y / X),
      max_eq_left (sub_nonneg.mpr hy)]
    push_cast
    field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX.ne']
  · have hdiv : 1 < y / X := (one_lt_div hX).mpr (lt_of_not_ge hy)
    rw [rieszPrimeTest, max_eq_right (by linarith : 1 - y / X ≤ 0),
      max_eq_right (by linarith : X - y ≤ 0)]
    simp

theorem characterRieszMean_finite (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 0 < X) :
    (X : ℂ) * characterRieszMean χ X =
      ∑ n ∈ Finset.range (⌊X⌋₊ + 1), characterMangoldtCoefficient χ n *
        (max (X - (n : ℝ)) 0 : ℝ) := by
  have hsupport (n : ℕ) (hn : n ∉ Finset.range (⌊X⌋₊ + 1)) :
      characterMangoldtCoefficient χ n * rieszPrimeTest (n / X) = 0 := by
    have hfloor : ⌊X⌋₊ < n := by simpa using hn
    have hxn : X < n := Nat.lt_of_floor_lt hfloor
    rw [rieszPrimeTest_scale X n hX, max_eq_right (by linarith : X - (n : ℝ) ≤ 0)]
    simp
  rw [characterRieszMean, tsum_eq_sum hsupport, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [rieszPrimeTest_scale X n hX]
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX.ne']

end Ostmann

end OAI

end
