import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.PrimeNumberTheoremAnd.DigammaSeries
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourZeroSet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogarithmicGammaBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gammaReal_logarithmic_bound : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ,
    1 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv Complex.Gammaℝ s‖ ≤ B * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, hb⟩ := Complex.exists_norm_digamma_div_two_le_log
    (a := 1) (b := 3) (by norm_num)
  let D := |Real.log Real.pi| / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C + D + 1, by positivity, ?_⟩
  intro s hs hs'
  have hregular : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    have hh := congrArg Complex.re hn
    simp only [div_ofNat_re, neg_re, natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlogpos : 0 < Real.log (|s.im| + 2) := hlog2.trans_le hlog
  have hDlog : |Real.log Real.pi| ≤ D * Real.log (|s.im| + 2) := by
    have hm := mul_le_mul_of_nonneg_left hlog hD
    dsimp [D] at hm
    rwa [div_mul_cancel₀ _ hlog2.ne'] at hm
  have hpi : ‖Complex.log (Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
  rw [gammaReal_logDeriv s hregular, norm_div, norm_ofNat]
  have hh := (norm_sub_le (Complex.digamma (s / 2)) (Complex.log (Real.pi : ℂ))).trans
    (add_le_add (hb s hs hs') (le_refl _))
  rw [hpi] at hh
  change ‖Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)‖ / 2 ≤ _
  nlinarith

theorem characterGamma_logarithmic_bound : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖logDeriv (DirichletCharacter.gammaFactor χ.character) s‖ ≤
        B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := gammaReal_logarithmic_bound
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs'
  by_cases he : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    exact hb s hs.le (by linarith)
  · rw [show DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, he])]
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := s)
      (gammaReal_analyticAt_pos (s + 1) (by simp; linarith)).differentiableAt
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa using hb (s + 1) (by simp; linarith) (by simp; linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterHadamardBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem character_real_zero_sum_nonneg (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) : 0 ≤ characterRealZeroSum χ s := by
  apply tsum_nonneg
  intro i
  rw [realZeroKernel_complex_sub]
  exact realZeroKernel_nonneg (by linarith [((actualCharacterZeros χ).in_strip i).2])

theorem character_real_zero_term_le (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) (i : ℕ) :
    ((s - (actualCharacterZeros χ).zeros i)⁻¹).re ≤ characterRealZeroSum χ s := by
  exact (character_real_zero_summable χ s hs hs2).le_tsum i (fun j _ => by
    rw [realZeroKernel_complex_sub]
    exact realZeroKernel_nonneg (by linarith [((actualCharacterZeros χ).in_strip j).2]))

theorem exists_character_zero_sum_log_bound : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      characterRealZeroSum χ s ≤ (logDeriv χ.L s).re +
        (1 / 2) * Real.log χ.modulus + B * Real.log (|s.im| + 2) := by
  obtain ⟨B, hB, hb⟩ := characterGamma_logarithmic_bound
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs2
  rw [complex_character_hadamard_identity χ s hs hs2,
    χ.completed_logDeriv_eq_add s hs.le, Complex.add_re]
  have hh := (Complex.re_le_norm _).trans (hb χ s hs hs2)
  linarith


theorem exists_character_logDeriv_real_lower : ∃ B : ℝ, 0 < B ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      -(1 / 2) * Real.log χ.modulus - B * Real.log (|s.im| + 2) ≤
        (logDeriv χ.L s).re := by
  obtain ⟨B, hB, hb⟩ := exists_character_zero_sum_log_bound
  refine ⟨B, hB, ?_⟩
  intro χ s hs hs2
  have hh := hb χ s hs hs2
  have hn := character_real_zero_sum_nonneg χ s hs
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/NonprincipalLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

noncomputable def primitiveOfNonprincipal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : PrimitiveComplexCharacter where
  modulus := χ.conductor
  positive := Nat.pos_of_ne_zero χ.conductor_ne_zero
  character := χ.primitiveCharacter
  primitive := χ.primitiveCharacter_isPrimitive
  nontrivial := by
    intro he
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, he, DirichletCharacter.changeLevel_one]

theorem primitiveOfNonprincipal_logDeriv_difference {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s -
      logDeriv (primitiveOfNonprincipal χ hχ).L s‖ ≤ Real.log q := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hh := logDeriv_changeLevel_bound χ.primitiveCharacter χ.conductor_dvd_level s hs
  rw [χ.changeLevel_primitiveCharacter] at hh
  exact hh

theorem exists_nonprincipal_logDeriv_real_lower : ∃ B : ℝ, 0 < B ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
        -(3 / 2) * Real.log q - B * Real.log (|s.im| + 2) ≤
          (logDeriv (DirichletCharacter.LFunction χ) s).re := by
  obtain ⟨B, hB, hb⟩ := exists_character_logDeriv_real_lower
  refine ⟨B, hB, ?_⟩
  intro q _ χ hχ s hs hs2
  have hprimitive := hb (primitiveOfNonprincipal χ hχ) s hs hs2
  have herr := primitiveOfNonprincipal_logDeriv_difference χ hχ s hs
  have hre := Complex.re_le_norm (-(logDeriv (DirichletCharacter.LFunction χ) s -
    logDeriv (primitiveOfNonprincipal χ hχ).L s))
  rw [Complex.neg_re, Complex.sub_re, norm_neg] at hre
  have hlog : Real.log χ.conductor ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  change -(1 / 2) * Real.log χ.conductor - B * Real.log (|s.im| + 2) ≤ _ at hprimitive
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/NonquadraticZeroBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem log_double_abs_height_le (t : ℝ) :
    Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have hl : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  calc
    Real.log (|2 * t| + 2) ≤ Real.log (2 * (|t| + 2)) := by
      apply Real.log_le_log (by positivity)
      rw [abs_mul]
      norm_num
      linarith
    _ = Real.log 2 + Real.log (|t| + 2) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 2 * Real.log (|t| + 2) := by linarith

theorem exists_nonquadratic_zero_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter), χ.character ^ 2 ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        4 * characterRealZeroSum χ ((σ : ℂ) + (t : ℂ) * I) ≤
          3 / (σ - 1) + C * (Real.log χ.modulus + Real.log (|t| + 2) + 1) := by
  obtain ⟨B, hB, hb⟩ := exists_nonprincipal_logDeriv_real_lower
  obtain ⟨G, hG, hg⟩ := exists_character_zero_sum_log_bound
  obtain ⟨V, hV, hv⟩ := exists_vonMangoldt_series_bound
  refine ⟨4 * G + 2 * B + 4 * V + 4, by positivity, ?_⟩
  intro χ hχ σ t hσ hσ2
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hp := complex_character_trigonometric_sum_nonneg χ.character σ t hσ
  rw [dirichlet_mangoldt_LSeries_eq _ _ (by simpa using hσ),
    dirichlet_mangoldt_LSeries_eq _ _ (by simpa using hσ), Complex.neg_re, Complex.neg_re] at hp
  have hh := hg χ ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ) (by simpa using hσ2)
  have hd := hb χ.modulus (χ.character ^ 2) hχ
    ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ) (by simpa using hσ2)
  have hvr := (Complex.re_le_norm _).trans (hv σ hσ hσ2)
  have hlog := log_double_abs_height_le t
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hh hd
  change 4 * characterRealZeroSum χ _ ≤ _
  change characterRealZeroSum χ _ ≤
    (logDeriv (DirichletCharacter.LFunction χ.character) _).re +
      (1 / 2) * Real.log χ.modulus + G * Real.log (|t| + 2) at hh
  have hBlog := mul_le_mul_of_nonneg_left hlog hB.le
  have hGq := mul_nonneg hG.le hq
  have hBq := mul_nonneg hB.le hq
  have hVq := mul_nonneg hV.le hq
  have hVt := mul_nonneg hV.le ht
  simp only [div_eq_mul_inv] at hvr ⊢
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FullHeightRealShiftedBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem exists_full_height_real_shifted_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (σ t : ℝ), 1 < σ → σ ≤ 2 →
      4 * shiftedRealCharacterZeroSum χ ((σ : ℂ) + (t : ℂ) * I) ≤
        3 / (σ - 1) + realZeroKernel (σ - 1) (2 * t) +
          C * (Real.log χ.modulus + Real.log (|t| + 2) + 1) := by
  obtain ⟨G, hG, hg⟩ := exists_character_zero_sum_log_bound
  obtain ⟨V, hV, hv⟩ := exists_vonMangoldt_logarithmic_upper
  obtain ⟨R, hR, hr⟩ := exists_vonMangoldt_series_bound
  refine ⟨4 * G + 2 * V + 3 * R + 4, by positivity, ?_⟩
  intro χ σ t hσ hσ2
  have hzero := hg χ.asComplex ((σ : ℂ) + (t : ℂ) * I)
    (by simpa using hσ) (by simpa using hσ2)
  have hreal := (Complex.re_le_norm _).trans (hr σ hσ hσ2)
  have hdouble := hv ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)
    (by simpa using hσ) (by simpa using hσ2)
  have hp := real_character_trigonometric_sum_nonneg χ σ t hσ
  have he := χ.asComplex.mangoldt_LSeries_eq ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeries (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ)) _ = _ at he
  rw [PrimitiveRealCharacter.asComplex_L] at he
  rw [he, neg_div, Complex.neg_re] at hp
  change shiftedRealCharacterZeroSum χ _ ≤ (logDeriv χ.L _).re +
    (1 / 2) * Real.log χ.modulus + G * Real.log (|((σ : ℂ) + (t : ℂ) * I).im| + 2) at hzero
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, add_zero, sub_zero] at hdouble hzero
  have hlog := mul_le_mul_of_nonneg_left (log_double_abs_height_le t) hV.le
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hGq := mul_nonneg hG.le hq
  have hVq := mul_nonneg hV.le hq
  have hRq := mul_nonneg hR.le hq
  have hRt := mul_nonneg hR.le ht
  simp only [logDeriv_apply] at hzero
  simp only [div_eq_mul_inv] at hreal ⊢
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FullHeightRealExclusion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped ComplexConjugate

theorem near_real_zero_small_ordinate (χ : PrimitiveRealCharacter) (δ S T : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : δ * S ≤ 1 / 10)
    (hupper : ∀ t : ℝ, |t| ≤ T →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + S)
    (i : ℕ) (hi : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re)
    (hiy : |((realCharacterActualZeros χ).zeros i).im| ≤ T) :
    |((realCharacterActualZeros χ).zeros i).im| < δ / 2 := by
  by_contra hy
  let ρ := (realCharacterActualZeros χ).zeros i
  let a : ℝ := 1 + δ - ρ.re
  let s : ℂ := ((1 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * I
  have ha : δ ≤ a := by dsimp [a, ρ]; linarith [((realCharacterActualZeros χ).in_strip i).2]
  have ha' : a ≤ (21 / 20) * δ := by dsimp [a, ρ]; linarith
  have hterm := shifted_real_zero_term_le χ s (by dsimp [s]; simp; linarith)
    (by dsimp [s]; simp; linarith) i
  have hdiff : s - (realCharacterActualZeros χ).zeros i = (a : ℂ) := by
    apply Complex.ext <;> simp [s, a, ρ]
  rw [hdiff, ← Complex.ofReal_inv, Complex.ofReal_re] at hterm
  have hb := (mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 4)).trans (hupper ρ.im hiy)
  have hp := mul_le_mul_of_nonneg_left hb hδ.le
  have he : δ * (3 / δ + realZeroKernel δ (2 * ρ.im) + S) =
      3 + δ * realZeroKernel δ (2 * ρ.im) + δ * S := by field_simp
  rw [he] at hp
  have hm := real_zero_shifted_mass δ a hδ ha ha'
  have hk := real_zero_double_height_mass δ ρ.im hδ (le_of_not_gt hy)
  simp only [div_eq_mul_inv] at hm
  linarith

theorem near_real_zeros_real_unique_height (χ : PrimitiveRealCharacter) (δ R S T : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : δ * R ≤ 1 / 10) (hS : δ * S ≤ 1 / 10)
    (hreal : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤ 1 / δ + R)
    (hshift : ∀ t : ℝ, |t| ≤ T →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + S) :
    (∀ i, 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re →
      |((realCharacterActualZeros χ).zeros i).im| ≤ T →
      ((realCharacterActualZeros χ).zeros i).im = 0) ∧
    (∀ i j, 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros i).re →
      1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re →
      |((realCharacterActualZeros χ).zeros i).im| ≤ T →
      |((realCharacterActualZeros χ).zeros j).im| ≤ T → i = j) := by
  have hsmall := near_real_zero_small_ordinate χ δ S T hδ hδ1 hS hshift
  have huniq := near_axis_zero_indices_unique χ δ R hδ hδ1 hR hreal
  constructor
  · intro i hi hiy
    obtain ⟨j, hj⟩ := realCharacterActualZeros_conjugate χ i
    have hjre : 1 - δ / 20 ≤ ((realCharacterActualZeros χ).zeros j).re := by simpa [hj] using hi
    have hjim : |((realCharacterActualZeros χ).zeros j).im| ≤ δ / 2 := by
      simpa [hj] using (hsmall i hi hiy).le
    have hij := huniq i j hi hjre (hsmall i hi hiy).le hjim
    rw [← hij] at hj
    have hh := congrArg Complex.im hj
    simp only [Complex.conj_im] at hh
    linarith
  · intro i j hi hj hiy hjy
    exact huniq i j hi hj (hsmall i hi hiy).le (hsmall j hj hjy).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FullHeightRealRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem exists_full_height_real_region : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveRealCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 2) + 1
      (∀ i, |((realCharacterActualZeros χ).zeros i).im| ≤ T →
        1 - c / H ≤ ((realCharacterActualZeros χ).zeros i).re →
        ((realCharacterActualZeros χ).zeros i).im = 0) ∧
      (∀ i j, |((realCharacterActualZeros χ).zeros i).im| ≤ T →
        |((realCharacterActualZeros χ).zeros j).im| ≤ T →
        1 - c / H ≤ ((realCharacterActualZeros χ).zeros i).re →
        1 - c / H ≤ ((realCharacterActualZeros χ).zeros j).re → i = j) := by
  obtain ⟨C, hC, hshift⟩ := exists_full_height_real_shifted_bound
  obtain ⟨R, hR, hreal⟩ := exists_real_zero_sum_upper
  let D := R + C + 4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / (2000 * D), by positivity, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 2) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  have hqH : Real.log χ.modulus ≤ H := by dsimp [H]; linarith
  let δ := 1 / (100 * D * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hDH : 1 ≤ D * H := by
    have hmul := mul_le_mul_of_nonneg_left hH hD.le
    dsimp [D] at *
    linarith
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hmass : δ * (D * H) = 1 / 100 := by dsimp [δ]; field_simp
  have hRE : (1 / 2) * Real.log χ.modulus + R ≤ D * H := by
    have hrh := mul_le_mul_of_nonneg_left hH hR.le
    have hch := mul_nonneg hC.le hHp.le
    dsimp [D]
    nlinarith
  have hCE : C * H ≤ D * H := by dsimp [D]; nlinarith [mul_nonneg hR.le hHp.le]
  have hRb : δ * ((1 / 2) * Real.log χ.modulus + R) ≤ 1 / 10 := by
    have hh := mul_le_mul_of_nonneg_left hRE hδ.le
    rw [hmass] at hh
    linarith
  have hCb : δ * (C * H) ≤ 1 / 10 := by
    have hh := mul_le_mul_of_nonneg_left hCE hδ.le
    rw [hmass] at hh
    linarith
  have hr : shiftedRealCharacterZeroSum χ ((1 + δ : ℝ) : ℂ) ≤
      1 / δ + ((1 / 2) * Real.log χ.modulus + R) := by
    simpa only [add_sub_cancel_left, add_assoc] using
      hreal χ (1 + δ) (by linarith) (by linarith)
  have hs : ∀ t : ℝ, |t| ≤ T →
      4 * shiftedRealCharacterZeroSum χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≤
        3 / δ + realZeroKernel δ (2 * t) + C * H := by
    intro t htT
    have hh := hshift χ (1 + δ) t (by linarith) (by linarith)
    simp only [add_sub_cancel_left] at hh
    have hlog : Real.log (|t| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hm := mul_le_mul_of_nonneg_left hlog hC.le
    dsimp [H]
    linarith
  obtain ⟨ha, hu⟩ := near_real_zeros_real_unique_height χ δ
    ((1 / 2) * Real.log χ.modulus + R) (C * H) T hδ hδ1 hRb hCb hr hs
  have hcut : (1 / (2000 * D)) / H = δ / 20 := by
    dsimp [δ]
    field_simp
    ring
  constructor
  · intro i hi hnear
    apply ha i _ hi
    change 1 - (1 / (2000 * D)) / H ≤ _ at hnear
    rwa [hcut] at hnear
  · intro i j hi hj hnear hnear'
    apply hu i j _ _ hi hj
    · change 1 - (1 / (2000 * D)) / H ≤ _ at hnear
      rwa [hcut] at hnear
    · change 1 - (1 / (2000 * D)) / H ≤ _ at hnear'
      rwa [hcut] at hnear'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DigammaTailEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

noncomputable def densityDigammaTerm (z : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹

 theorem density_digamma_hasSum (z : ℂ) (hz : 0 < z.re) :
    HasSum (densityDigammaTerm z) (Complex.digamma z + Real.eulerMascheroniConstant) := by
  have h := Complex.hasSum_digamma_of_re_pos hz
  apply h.congr
  intro n
  simp only [densityDigammaTerm]

 theorem density_digamma_tail_bound (z : ℂ) (hz : 1 / 8 ≤ z.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ ≤
      8 * (‖z‖ + 1) / N := by
  have hpos : 0 < z.re := by linarith
  have hsum := (density_digamma_hasSum z hpos).summable
  have hnorm := (summable_nat_add_iff N).mpr hsum.norm
  have hmajor := (summable_nat_add_iff N).mpr Complex.summable_one_div_natCast_add_one_sq
  have hp (i : ℕ) : ‖densityDigammaTerm z (i + N)‖ ≤
      8 * (‖z‖ + 1) * (1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) := by
    have h := Complex.norm_inv_add_one_sub_inv_le (a := 1 / 8) (R := ‖z‖)
      (by norm_num) (by norm_num) hz le_rfl (i + N)
    change ‖densityDigammaTerm z (i + N)‖ ≤ _ at h
    convert h using 1
    field_simp
  calc
    _ ≤ ∑' i : ℕ, ‖densityDigammaTerm z (i + N)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i : ℕ, 8 * (‖z‖ + 1) * (1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
      hnorm.tsum_le_tsum hp (hmajor.mul_left _)
    _ = 8 * (‖z‖ + 1) * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 := tsum_mul_left
    _ ≤ 8 * (‖z‖ + 1) * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (Complex.tsum_one_div_natCast_add_add_one_sq_le hN) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SharpDigammaStrip.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

 theorem sharp_digamma_strip (z : ℂ) (hz : 1 / 8 ≤ z.re) (hz3 : z.re ≤ 3) :
    ‖Complex.digamma z - (Real.log (|z.im| + 2) : ℂ)‖ ≤
      59 + |Real.eulerMascheroniConstant| := by
  let Y := |z.im|
  let N : ℕ := ⌈Y⌉₊ + 1
  let H : ℝ := harmonic N
  have hY : 0 ≤ Y := abs_nonneg _
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNlo : Y + 1 ≤ (N : ℝ) := by
    have h := Nat.le_ceil Y
    dsimp [N]
    push_cast
    linarith
  have hNhi : (N : ℝ) ≤ Y + 2 := by
    have h := Nat.ceil_lt_add_one hY
    dsimp [N]
    push_cast
    linarith
  have hpos : 0 < z.re := by linarith
  have hnorm (m : ℕ) : (Y + 1) / 9 ≤ ‖z + m‖ := by
    have hr := Complex.re_le_norm (z + m)
    have hi := Complex.abs_im_le_norm (z + m)
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero] at hr hi
    dsimp [Y]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hhead : ‖∑ m ∈ Finset.range N, (z + m)⁻¹‖ ≤ 18 := by
    have hp (m : ℕ) : ‖(z + m)⁻¹‖ ≤ 9 / (Y + 1) := by
      rw [norm_inv]
      have hh := one_div_le_one_div_of_le (by positivity : 0 < (Y + 1) / 9) (hnorm m)
      rw [← one_div (‖z + m‖)]
      simpa only [one_div_div] using hh
    apply (norm_sum_le _ _).trans
    have hs := Finset.sum_le_sum (s := Finset.range N) (fun m _ => hp m)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    apply hs.trans
    have hn : (N : ℝ) * 9 ≤ 18 * (Y + 1) := by nlinarith
    have hdiv := (div_le_iff₀ (by positivity : 0 < Y + 1)).mpr hn
    convert hdiv using 1
    ring
  have htail : ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ ≤ 40 := by
    apply (density_digamma_tail_bound z hz N hN).trans
    apply (div_le_iff₀ hNpos).mpr
    have hzn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hpos] at hzn
    dsimp [Y] at hNlo hY ⊢
    nlinarith
  have hHlo : Real.log (Y + 2) ≤ H := by
    have h := log_add_one_le_harmonic N
    have hle : Real.log (Y + 2) ≤ Real.log (N + 1 : ℕ) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    exact hle.trans h
  have hHhi : H ≤ 1 + Real.log (Y + 2) := by
    exact (harmonic_le_one_add_log N).trans
      (add_le_add_right (Real.log_le_log hNpos hNhi) 1)
  have hHnorm : ‖((H : ℂ) - (Real.log (Y + 2) : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hsum := density_digamma_hasSum z hpos
  have hsplit := hsum.summable.sum_add_tsum_nat_add N
  have hfirst : (∑ m ∈ Finset.range N, densityDigammaTerm z m) =
      (H : ℂ) - ∑ m ∈ Finset.range N, (z + m)⁻¹ := by
    simp only [densityDigammaTerm, Finset.sum_sub_distrib]
    rw [Complex.sum_inv_natCast_add_one]
    norm_cast
  rw [hfirst, hsum.tsum_eq] at hsplit
  have hid : Complex.digamma z - (Real.log (Y + 2) : ℂ) =
      (((H : ℂ) - (Real.log (Y + 2) : ℂ)) -
        ∑ m ∈ Finset.range N, (z + m)⁻¹) +
          (∑' i : ℕ, densityDigammaTerm z (i + N)) - (Real.eulerMascheroniConstant : ℂ) := by
    linear_combination -hsplit
  change ‖Complex.digamma z - (Real.log (Y + 2) : ℂ)‖ ≤ _
  rw [hid]
  calc
    _ ≤ (‖(H : ℂ) - (Real.log (Y + 2) : ℂ)‖ +
      ‖∑ m ∈ Finset.range N, (z + m)⁻¹‖) +
      ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ := by
      calc
        _ ≤ (‖((H : ℂ) - (Real.log (Y + 2) : ℂ)) -
            ∑ m ∈ Finset.range N, (z + m)⁻¹‖ +
            ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖) +
            ‖(Real.eulerMascheroniConstant : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ _ := add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaNormDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem gamma_differentiableAt_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n he
  have hr := congrArg Complex.re he
  simp only [neg_re, natCast_re] at hr
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith

 theorem gamma_log_norm_horizontal (a t : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖)
      (Complex.digamma ((a : ℂ) + t * I)).re a := by
  have hz : 0 < ((a : ℂ) + t * I).re := by simpa
  have hp : HasDerivAt (fun x : ℝ => (x : ℂ) + t * I) 1 a := by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((t : ℂ) * I)
  have hg : HasDerivAt (Complex.Gamma ∘ fun x : ℝ => (x : ℂ) + t * I)
      ((1 : ℂ) • deriv Complex.Gamma ((a : ℂ) + t * I)) a :=
    HasDerivAt.scomp a (gamma_differentiableAt_pos hz).hasDerivAt hp
  have hd := hasDerivAt_log_norm hg (Complex.Gamma_ne_zero_of_re_pos hz)
  simpa only [Function.comp_apply, one_smul, digamma_def, logDeriv_apply] using hd

 theorem gamma_log_norm_vertical (a t : ℝ) (ha : 0 < a) :
    HasDerivAt (fun y : ℝ => Real.log ‖Complex.Gamma ((a : ℂ) + y * I)‖)
      (-(Complex.digamma ((a : ℂ) + t * I)).im) t := by
  have hz : 0 < ((a : ℂ) + t * I).re := by simpa
  have hp : HasDerivAt (fun y : ℝ => (a : ℂ) + y * I) I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (a : ℂ)
  have hg : HasDerivAt (Complex.Gamma ∘ fun y : ℝ => (a : ℂ) + y * I)
      (I • deriv Complex.Gamma ((a : ℂ) + t * I)) t :=
    HasDerivAt.scomp t (gamma_differentiableAt_pos hz).hasDerivAt hp
  have hd := hasDerivAt_log_norm hg (Complex.Gamma_ne_zero_of_re_pos hz)
  simpa only [Function.comp_apply, digamma_def, logDeriv_apply, smul_eq_mul,
    mul_div_assoc, I_mul_re] using hd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SharpGammaHorizontal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set

 theorem sharp_gamma_log_horizontal_ordered (a b t : ℝ)
    (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    |Real.log ‖Complex.Gamma ((b : ℂ) + t * I)‖ -
        Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ -
        (b - a) * Real.log (|t| + 2)| ≤
      (59 + |Real.eulerMascheroniConstant|) * (b - a) := by
  let F : ℝ → ℝ := fun x => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖ -
    x * Real.log (|t| + 2)
  let F' : ℝ → ℝ := fun x => (Complex.digamma ((x : ℂ) + t * I)).re -
    Real.log (|t| + 2)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F (F' x) x := by
    convert! (gamma_log_norm_horizontal x t (by linarith [hx.1])).sub
      ((hasDerivAt_id x).mul_const (Real.log (|t| + 2))) using 1
    simp only [F', one_mul]
  have hbound (x : ℝ) (hx : x ∈ Ico a b) : ‖F' x‖ ≤
      59 + |Real.eulerMascheroniConstant| := by
    have he := sharp_digamma_strip ((x : ℂ) + t * I)
      (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
    have hr := (Complex.abs_re_le_norm
      (Complex.digamma ((x : ℂ) + t * I) - (Real.log (|t| + 2) : ℂ))).trans
      (by simpa using he)
    simpa [F', Real.norm_eq_abs] using hr
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hd x hx).hasDerivWithinAt) hbound b (right_mem_Icc.mpr hab)
  change ‖F b - F a‖ ≤ _ at hm
  have he : F b - F a = Real.log ‖Complex.Gamma ((b : ℂ) + t * I)‖ -
      Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ -
      (b - a) * Real.log (|t| + 2) := by dsimp [F]; ring
  simpa only [he, Real.norm_eq_abs] using hm

 theorem sharp_gamma_horizontal_ordered (a b t : ℝ)
    (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    ‖Complex.Gamma ((b : ℂ) + t * I)‖ / ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
      Real.exp ((59 + |Real.eulerMascheroniConstant|) * (b - a)) *
        (|t| + 2) ^ (b - a) := by
  have hGa : 0 < ‖Complex.Gamma ((a : ℂ) + t * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hGb : 0 < ‖Complex.Gamma ((b : ℂ) + t * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hh := le_abs_self (Real.log ‖Complex.Gamma ((b : ℂ) + t * I)‖ -
    Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ - (b - a) * Real.log (|t| + 2))
  have h := sharp_gamma_log_horizontal_ordered a b t ha hab hb
  have hlog : Real.log (‖Complex.Gamma ((b : ℂ) + t * I)‖ /
      ‖Complex.Gamma ((a : ℂ) + t * I)‖) ≤
      (59 + |Real.eulerMascheroniConstant|) * (b - a) +
        Real.log (|t| + 2) * (b - a) := by
    rw [Real.log_div hGb.ne' hGa.ne']
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hGb hGa), Real.exp_add,
    ← Real.rpow_def_of_pos (by positivity : 0 < |t| + 2)] at hexp
  exact hexp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SharpGammaVertical.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set

 theorem sharp_gamma_log_vertical_ordered (a u v : ℝ)
    (ha : 1 / 8 ≤ a) (ha3 : a ≤ 3) (huv : u ≤ v) :
    |Real.log ‖Complex.Gamma ((a : ℂ) + v * I)‖ -
        Real.log ‖Complex.Gamma ((a : ℂ) + u * I)‖| ≤
      (59 + |Real.eulerMascheroniConstant|) * (v - u) := by
  let F : ℝ → ℝ := fun y => Real.log ‖Complex.Gamma ((a : ℂ) + y * I)‖
  let F' : ℝ → ℝ := fun y => -(Complex.digamma ((a : ℂ) + y * I)).im
  have hd (y : ℝ) : HasDerivAt F (F' y) y :=
    gamma_log_norm_vertical a y (by linarith)
  have hb (y : ℝ) : ‖F' y‖ ≤ 59 + |Real.eulerMascheroniConstant| := by
    have h := sharp_digamma_strip ((a : ℂ) + y * I) (by simpa using ha) (by simpa using ha3)
    have hi := (Complex.abs_im_le_norm
      (Complex.digamma ((a : ℂ) + y * I) - (Real.log (|y| + 2) : ℂ))).trans
      (by simpa using h)
    simpa [F', Real.norm_eq_abs] using hi
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y _ => (hd y).hasDerivWithinAt) (fun y _ => hb y) v
      (right_mem_Icc.mpr huv)

 theorem sharp_gamma_log_vertical (a u v : ℝ)
    (ha : 1 / 8 ≤ a) (ha3 : a ≤ 3) :
    |Real.log ‖Complex.Gamma ((a : ℂ) + v * I)‖ -
        Real.log ‖Complex.Gamma ((a : ℂ) + u * I)‖| ≤
      (59 + |Real.eulerMascheroniConstant|) * |v - u| := by
  rcases le_total u v with huv | hvu
  · simpa only [abs_of_nonneg (sub_nonneg.mpr huv)] using
      sharp_gamma_log_vertical_ordered a u v ha ha3 huv
  · have h := sharp_gamma_log_vertical_ordered a v u ha ha3 hvu
    calc
      _ = |Real.log ‖Complex.Gamma ((a : ℂ) + u * I)‖ -
          Real.log ‖Complex.Gamma ((a : ℂ) + v * I)‖| := abs_sub_comm _ _
      _ ≤ _ := h
      _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr hvu)]; ring

 theorem sharp_gamma_vertical (a u v : ℝ) (ha : 1 / 8 ≤ a) (ha3 : a ≤ 3) :
    ‖Complex.Gamma ((a : ℂ) + v * I)‖ / ‖Complex.Gamma ((a : ℂ) + u * I)‖ ≤
      Real.exp ((59 + |Real.eulerMascheroniConstant|) * |v - u|) := by
  have hGu : 0 < ‖Complex.Gamma ((a : ℂ) + u * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hGv : 0 < ‖Complex.Gamma ((a : ℂ) + v * I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have h := (le_abs_self _).trans (sharp_gamma_log_vertical a u v ha ha3)
  rw [← Real.log_div hGv.ne' hGu.ne'] at h
  have he := Real.exp_le_exp.mpr h
  rwa [Real.exp_log (div_pos hGv hGu)] at he

 theorem sharp_gamma_quotient (a b t u : ℝ)
    (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    ‖Complex.Gamma ((b : ℂ) + (t + u) * I)‖ / ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
      Real.exp ((59 + |Real.eulerMascheroniConstant|) * (b - a + |u|)) *
        (|t| + 2) ^ (b - a) := by
  have hn : ‖Complex.Gamma ((b : ℂ) + t * I)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hv := sharp_gamma_vertical b t (t + u) (ha.trans hab) hb
  simp only [add_sub_cancel_left] at hv
  calc
    _ = (‖Complex.Gamma ((b : ℂ) + (t + u) * I)‖ / ‖Complex.Gamma ((b : ℂ) + t * I)‖) *
        (‖Complex.Gamma ((b : ℂ) + t * I)‖ / ‖Complex.Gamma ((a : ℂ) + t * I)‖) := by
      field_simp
    _ ≤ Real.exp ((59 + |Real.eulerMascheroniConstant|) * |u|) *
        (Real.exp ((59 + |Real.eulerMascheroniConstant|) * (b - a)) *
        (|t| + 2) ^ (b - a)) :=
      by simpa only [Complex.ofReal_add] using
        mul_le_mul hv (sharp_gamma_horizontal_ordered a b t ha hab hb)
          (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SharpGammaRealShift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem gammaReal_shift_quotient (z w : ℂ) :
    Complex.Gammaℝ (z + w) / Complex.Gammaℝ z =
      (Real.pi : ℂ) ^ (-w / 2) * (Complex.Gamma ((z + w) / 2) / Complex.Gamma (z / 2)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
    show -(z + w) / 2 = -z / 2 + -w / 2 by ring, Complex.cpow_add _ _ hp,
    mul_assoc, mul_div_mul_left _ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hp)), mul_div_assoc]

 theorem sharp_gammaReal_shift (z w : ℂ)
    (hz : 1 / 4 ≤ z.re) (hz3 : z.re ≤ 3 / 2)
    (hw : 0 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖Complex.Gammaℝ (z + w) / Complex.Gammaℝ z‖ ≤
      Real.exp ((59 + |Real.eulerMascheroniConstant|) * (1 + |w.im|)) *
        (|z.im| + 2) ^ (w.re / 2) := by
  have he (s : ℂ) : ((s.re / 2 : ℝ) : ℂ) + (s.im / 2 : ℝ) * I = s / 2 := by
    apply Complex.ext <;> simp
  have he' : (((z.re / 2 + w.re / 2 : ℝ)) : ℂ) +
      ((z.im / 2 : ℝ) + (w.im / 2 : ℝ)) * I = (z + w) / 2 := by
    apply Complex.ext <;> simp <;> ring
  have hg := sharp_gamma_quotient (z.re / 2) (z.re / 2 + w.re / 2)
    (z.im / 2) (w.im / 2) (by linarith) (by linarith) (by linarith)
  rw [he', he, show z.re / 2 + w.re / 2 - z.re / 2 = w.re / 2 by ring] at hg
  have hp : ‖(Real.pi : ℂ) ^ (-w / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp only [div_ofNat_re, neg_re]
    linarith
  rw [gammaReal_shift_quotient, norm_mul, norm_div]
  calc
    _ ≤ 1 * (Real.exp ((59 + |Real.eulerMascheroniConstant|) * (w.re / 2 + |w.im / 2|)) *
        (|z.im / 2| + 2) ^ (w.re / 2)) := mul_le_mul hp hg (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [one_mul]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg w.im]
      · apply Real.rpow_le_rpow (by positivity)
        · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_nonneg z.im]
        · positivity
      · positivity
      · positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterGammaShift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped Classical

 theorem character_gamma_shift (χ : PrimitiveComplexCharacter) (s w : ℂ)
    (hs : s.re = 1 / 2) (hw : 0 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖DirichletCharacter.gammaFactor χ.character (s + w) /
        DirichletCharacter.gammaFactor χ.character s‖ ≤
      Real.exp ((59 + |Real.eulerMascheroniConstant|) * (1 + |w.im|)) *
        (|s.im| + 2) ^ (w.re / 2) := by
  by_cases he : χ.character.Even
  · simpa only [DirichletCharacter.gammaFactor, he, ↓reduceIte] using
      sharp_gammaReal_shift s w (by linarith) (by linarith) hw hw2
  · have h := sharp_gammaReal_shift (s + 1) w
      (by simp; linarith) (by simp; linarith) hw hw2
    simpa only [DirichletCharacter.gammaFactor, he, ↓reduceIte, add_im, one_im,
      (add_zero), add_right_comm s w 1] using h

noncomputable def densityCompletedSquareWeight (χ : PrimitiveComplexCharacter) (s w : ℂ) : ℂ :=
  (χ.modulus : ℂ) ^ w *
    (DirichletCharacter.gammaFactor χ.character (s + w) /
      DirichletCharacter.gammaFactor χ.character s) ^ 2 * Complex.exp (w ^ 2)

 theorem gaussian_linear_abs_bound (C σ u : ℝ) (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    Real.exp (2 * C * (1 + |u|) + σ ^ 2 - u ^ 2) ≤
      Real.exp (2 * C + 4 + 2 * C ^ 2) * Real.exp (-(u ^ 2) / 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (|u| - 2 * C), sq_abs u]

 theorem densityCompletedSquareWeight_bound (χ : PrimitiveComplexCharacter) (s w : ℂ)
    (hs : s.re = 1 / 2) (hw : 0 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖densityCompletedSquareWeight χ s w‖ ≤
      Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
      ((χ.modulus : ℝ) * (|s.im| + 2)) ^ w.re * Real.exp (-(w.im ^ 2) / 2) := by
  let C : ℝ := 59 + |Real.eulerMascheroniConstant|
  have hq : (0 : ℝ) < χ.modulus := by exact_mod_cast χ.positive
  have hG := character_gamma_shift χ s w hs hw hw2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hp : ‖(χ.modulus : ℂ) ^ w‖ = (χ.modulus : ℝ) ^ w.re := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  have he : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two, Complex.mul_re]
  have hsquare : (Real.exp (C * (1 + |w.im|)) * (|s.im| + 2) ^ (w.re / 2)) ^ 2 =
      Real.exp (2 * C * (1 + |w.im|)) * (|s.im| + 2) ^ w.re := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ |s.im| + 2)]
    congr 1
    · congr 1
      norm_num
      ring
    · congr 1
      norm_num
  have hpow : (χ.modulus : ℝ) ^ w.re * (|s.im| + 2) ^ w.re =
      ((χ.modulus : ℝ) * (|s.im| + 2)) ^ w.re :=
    (Real.mul_rpow hq.le (by positivity)).symm
  calc
    _ ≤ (χ.modulus : ℝ) ^ w.re *
        (Real.exp (C * (1 + |w.im|)) * (|s.im| + 2) ^ (w.re / 2)) ^ 2 *
        Real.exp (w.re ^ 2 - w.im ^ 2) := by
      simpa only [densityCompletedSquareWeight, norm_mul, norm_pow, hp, he] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
          (Real.exp_nonneg (w.re ^ 2 - w.im ^ 2))
    _ = ((χ.modulus : ℝ) * (|s.im| + 2)) ^ w.re *
        Real.exp (2 * C * (1 + |w.im|) + w.re ^ 2 - w.im ^ 2) := by
      rw [hsquare, show 2 * C * (1 + |w.im|) + w.re ^ 2 - w.im ^ 2 =
        2 * C * (1 + |w.im|) + (w.re ^ 2 - w.im ^ 2) by ring, Real.exp_add, ← hpow]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (gaussian_linear_abs_bound C w.re w.im hw hw2)
        (Real.rpow_nonneg (mul_nonneg hq.le (by positivity : 0 ≤ |s.im| + 2)) w.re)
      simpa only [C, mul_assoc, mul_left_comm] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCompletedSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

noncomputable def densityCompletedSquare (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  (χ.modulus : ℂ) ^ s * χ.completed s ^ 2

 theorem densityCompletedSquare_analytic (χ : PrimitiveComplexCharacter) (s : ℂ) :
    AnalyticAt ℂ (densityCompletedSquare χ) s := by
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  exact ((differentiable_id.const_cpow (Or.inl hq)).analyticAt s).mul
    ((χ.completed_analytic s).pow 2)

 theorem densityCompletedSquare_reflection (χ : PrimitiveComplexCharacter) (s : ℂ) :
    densityCompletedSquare χ s =
      (@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
        densityCompletedSquare χ.inverse (1 - s) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hf := χ.primitive.completedLFunction_one_sub (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s by ring,
    show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring] at hf
  change χ.completed s = (χ.modulus : ℂ) ^ (1 / 2 - s) *
    DirichletCharacter.rootNumber χ.character * χ.inverse.completed (1 - s) at hf
  have hp : (χ.modulus : ℂ) ^ s * ((χ.modulus : ℂ) ^ (1 / 2 - s)) ^ 2 =
      (χ.modulus : ℂ) ^ (1 - s) := by
    rw [← Complex.cpow_mul_nat, ← Complex.cpow_add _ _ hq]
    congr 1
    norm_num
    ring
  unfold densityCompletedSquare
  rw [hf, mul_pow, mul_pow]
  change (χ.modulus : ℂ) ^ s *
    (((χ.modulus : ℂ) ^ (1 / 2 - s)) ^ 2 *
    (DirichletCharacter.rootNumber χ.character) ^ 2 * χ.inverse.completed (1 - s) ^ 2) = _
  calc
    _ = ((χ.modulus : ℂ) ^ s * ((χ.modulus : ℂ) ^ (1 / 2 - s)) ^ 2) *
        (DirichletCharacter.rootNumber χ.character) ^ 2 * χ.inverse.completed (1 - s) ^ 2 := by ring
    _ = _ := by rw [hp, PrimitiveComplexCharacter.inverse_modulus]; ring

 theorem densityCompletedSquare_eq (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    densityCompletedSquare χ s = (χ.modulus : ℂ) ^ s *
      (DirichletCharacter.gammaFactor χ.character s) ^ 2 * χ.L s ^ 2 := by
  rw [densityCompletedSquare, χ.completed_eq_L_mul_gamma s hs, mul_pow]
  ring

noncomputable def densitySquareNormalizer (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  (χ.modulus : ℂ) ^ s * (DirichletCharacter.gammaFactor χ.character s) ^ 2

 theorem densitySquareNormalizer_ne_zero (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 0 < s.re) : densitySquareNormalizer χ s ≠ 0 := by
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hg : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    intro he
    have hn := χ.gammaInverse_ne_zero s hs
    exact hn (by simp only [PrimitiveComplexCharacter.gammaInverse, he, inv_zero])
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)) (pow_ne_zero 2 hg)

 theorem densityCompletedSquare_div (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 0 < s.re) : densityCompletedSquare χ s / densitySquareNormalizer χ s = χ.L s ^ 2 := by
  rw [densityCompletedSquare_eq χ s hs]
  exact mul_div_cancel_left₀ _ (densitySquareNormalizer_ne_zero χ s hs)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCompletedStrip.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem density_completed_strip_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖χ.completed s‖ ≤ C * ((χ.modulus : ℝ) + 1) ^ 2 * (|s.im| + 2) := by
  obtain ⟨G, hG, hg, _⟩ := characterGamma_growth_bounds
  have hr (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs3 : s.re ≤ 3 / 2) :
      ‖χ.completed s‖ ≤ (2 * G) * ((χ.modulus : ℝ) + 1) * (|s.im| + 2) := by
    have hpos : 0 < s.re := by linarith
    have hn : ‖s‖ ≤ |s.im| + 2 := by
      apply (Complex.norm_le_abs_re_add_abs_im s).trans
      rw [abs_of_pos hpos]
      linarith
    have hl : ‖χ.L s‖ ≤ 2 * ((χ.modulus : ℝ) + 1) * (|s.im| + 2) := by
      apply (χ.L_norm_bound_positive s hpos).trans
      apply (div_le_iff₀ hpos).mpr
      have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (χ.modulus : ℝ) + 1)
      have hm := mul_le_mul_of_nonneg_left hs (by positivity :
        0 ≤ 2 * ((χ.modulus : ℝ) + 1) * (|s.im| + 2))
      nlinarith
    rw [χ.completed_eq_L_mul_gamma s hpos, norm_mul]
    exact (mul_le_mul hl (hg χ s hs (by linarith)) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  refine ⟨2 * G, by positivity, ?_⟩
  intro χ s hs hs3
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  by_cases hh : 1 / 2 ≤ s.re
  · apply (hr χ s hh hs3).trans
    have hqq : (χ.modulus : ℝ) + 1 ≤ ((χ.modulus : ℝ) + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq (by positivity)) (by positivity)
  · let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    have hi := hr χ.inverse (1 - s) (by simp; linarith) (by simp; linarith)
    simp only [PrimitiveComplexCharacter.inverse_modulus, sub_im, one_im, zero_sub, abs_neg] at hi
    have hp : ‖(χ.modulus : ℂ) ^ (1 / 2 - s)‖ ≤ χ.modulus := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      apply (Real.rpow_le_rpow_of_exponent_le hq (show (1 / 2 - s).re ≤ 1 by simp; linarith)).trans_eq
      exact Real.rpow_one _
    have hf := χ.primitive.completedLFunction_one_sub (1 - s)
    rw [show (1 : ℂ) - (1 - s) = s by ring,
      show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring] at hf
    change χ.completed s = (χ.modulus : ℂ) ^ (1 / 2 - s) *
      DirichletCharacter.rootNumber χ.character * χ.inverse.completed (1 - s) at hf
    rw [hf, norm_mul, norm_mul, χ.rootNumber_norm_eq_one, mul_one]
    calc
      _ ≤ (χ.modulus : ℝ) * ((2 * G) * ((χ.modulus : ℝ) + 1) * (|s.im| + 2)) :=
        mul_le_mul hp hi (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hqq : (χ.modulus : ℝ) * ((χ.modulus : ℝ) + 1) ≤ ((χ.modulus : ℝ) + 1) ^ 2 := by nlinarith
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq
          (by positivity : 0 ≤ 2 * G)) (by positivity : 0 ≤ |s.im| + 2)
        nlinarith

 theorem density_completed_square_strip_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖densityCompletedSquare χ s‖ ≤ C * ((χ.modulus : ℝ) + 1) ^ 6 * (|s.im| + 2) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := density_completed_strip_bound
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro χ s hs hs3
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hp : ‖(χ.modulus : ℂ) ^ s‖ ≤ ((χ.modulus : ℝ) + 1) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    calc
      _ ≤ (χ.modulus : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      _ ≤ _ := by rw [Real.rpow_two]; nlinarith
  rw [densityCompletedSquare, norm_mul, norm_pow]
  apply (mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) (hb χ s hs hs3) 2)
    (by positivity) (by positivity)).trans_eq
  ring

end Ostmann

end OAI

end
