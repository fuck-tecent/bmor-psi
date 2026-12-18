import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLogDerivativeSeparated
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityLocalizedPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourZeroSet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityCompletedStrip
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroFreeLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_zero_free_logDeriv_data : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ Q : ℕ, 101 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q → some χ ≠ exception →
      ∀ s : ℂ, 1 - c / Real.log (2 * (Q : ℝ) * (T + 2)) ≤ s.re → s.re ≤ 2 →
        |s.im| ≤ T → χ.L s ≠ 0 ∧ ‖logDeriv χ.L s‖ ≤
          C * (Real.log (2 * (Q : ℝ) * (T + 2))) ^ 2 := by
  obtain ⟨c0, hc0, hregion⟩ := actualComplexZeroRegion
  obtain ⟨C0, hC0, hsepbound⟩ := character_logDeriv_logarithmic_separation
  let c := min (c0 / 4) (1 / 4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcc0 : 4 * c ≤ c0 := by have hh := min_le_left (c0 / 4) (1 / 4); dsimp [c]; linarith
  have hcquarter : c ≤ 1 / 4 := min_le_right _ _
  refine ⟨c, 3 * C0 * (1 + c⁻¹), hc, by positivity, ?_⟩
  intro Q hQ T hT
  obtain ⟨exception, hexception⟩ := hregion Q hQ (T + 2) (by linarith)
  refine ⟨exception, ?_⟩
  intro χ hχ hne s hs hs2 ht
  let H := Real.log (2 * (Q : ℝ) * (T + 2))
  have hH : 1 ≤ H := conductor_height_log_ge_one Q (by omega) (T + 2) (by linarith)
  have hHp : 0 < H := by linarith
  let δ := c / H
  have hδ : 0 < δ := div_pos hc hHp
  have hδquarter : δ ≤ 1 / 4 := by
    calc
      c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
      _ ≤ 1 / 4 := by simpa using hcquarter
  have hspos : 1 / 2 ≤ s.re := by change 1 - δ ≤ s.re at hs; linarith
  have hsep (i : ℕ) : δ ≤ ‖s - (actualCharacterZeros χ).zeros i‖ := by
    by_cases hi : |((actualCharacterZeros χ).zeros i).im| ≤ T + 2
    · have hzero := hexception χ hχ hne i hi
      have hfrac : 4 * δ ≤ c0 / H := by
        change 4 * (c / H) ≤ c0 / H
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hcc0 hHp.le
      have hre : δ ≤ (s - (actualCharacterZeros χ).zeros i).re := by
        change 1 - δ ≤ s.re at hs
        change c0 / H ≤ _ at hzero
        simp only [Complex.sub_re]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    · have hi' : T + 2 < |((actualCharacterZeros χ).zeros i).im| := lt_of_not_ge hi
      have htri := abs_add_le (s.im - ((actualCharacterZeros χ).zeros i).im) (-s.im)
      have hdist := Complex.abs_im_le_norm (s - (actualCharacterZeros χ).zeros i)
      rw [show s.im - ((actualCharacterZeros χ).zeros i).im + -s.im =
        -((actualCharacterZeros χ).zeros i).im by ring, abs_neg, abs_neg] at htri
      simp only [Complex.sub_im] at hdist
      linarith
  have hcn : χ.completed s ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
    have hh := hsep i
    rw [hi, sub_self, norm_zero] at hh
    linarith
  refine ⟨?_, ?_⟩
  · rw [χ.L_eq_completed_mul_all]
    exact mul_ne_zero hcn (χ.gammaInverse_ne_zero s (by linarith))
  · have hb := hsepbound χ s δ hspos hs2 hδ hsep

    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    have hqlog : Real.log χ.modulus ≤ H := by
      apply Real.log_le_log (by exact_mod_cast χ.positive)
      have hh : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχ
      nlinarith
    have htlog : Real.log (|s.im| + 2) ≤ H := by
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg s.im]
    have hlogs : Real.log χ.modulus + Real.log (|s.im| + 2) + 1 ≤ 3 * H := by linarith
    have hdinv : δ⁻¹ = H * c⁻¹ := by dsimp [δ]; rw [inv_div]; ring
    have hcost : 1 + δ⁻¹ ≤ H * (1 + c⁻¹) := by rw [hdinv]; nlinarith
    calc
      _ ≤ C0 * (3 * H) * (H * (1 + c⁻¹)) := by
        apply hb.trans
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlogs hC0.le) hcost
          (by positivity) (by positivity)
      _ = _ := by dsimp [H]; ring

theorem character_zero_free_logDeriv_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ Q : ℕ, 101 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q → some χ ≠ exception →
      ∀ s : ℂ, 1 - c / Real.log (2 * (Q : ℝ) * (T + 2)) ≤ s.re → s.re ≤ 2 →
        |s.im| ≤ T → ‖logDeriv χ.L s‖ ≤
          C * (Real.log (2 * (Q : ℝ) * (T + 2))) ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := character_zero_free_logDeriv_data
  refine ⟨c, C, hc, hC, ?_⟩
  intro Q hQ T hT
  obtain ⟨e, he⟩ := h Q hQ T hT
  exact ⟨e, fun χ hχ hne s hs hs2 ht => (he χ hχ hne s hs hs2 ht).2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/NonexceptionalRieszBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped Interval

theorem nonexceptional_character_riesz_bound : ∃ c A B E : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ Q : ℕ, 101 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q → some χ ≠ exception →
      ∀ X b : ℝ, 1 ≤ X → 1 < b → b ≤ 2 →
      let H := Real.log (2 * (Q : ℝ) * (T + 2))
      ‖characterRieszMean χ X‖ ≤ A * H ^ 2 * X ^ (1 - c / H) +
        B * H ^ 2 * X ^ b / T ^ 2 + 2 * (1 / (b - 1) + E) * X ^ b / T := by
  obtain ⟨c0, M0, hc0, hM0, hdata⟩ := character_zero_free_logDeriv_data
  obtain ⟨K, E, hK, hE, hrect⟩ := characterRieszMean_rectangle_bound
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcc0 : c ≤ c0 := min_le_left _ _
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  refine ⟨c, K * M0, 4 * M0, E, hc, hc4, by positivity, by positivity, hE, ?_⟩
  intro Q hQ T hT
  obtain ⟨exception, he⟩ := hdata Q hQ T hT
  refine ⟨exception, ?_⟩
  intro χ hχ hne X b hX hb hb2
  dsimp only
  let H := Real.log (2 * (Q : ℝ) * (T + 2))
  let a := 1 - c / H
  have hH : 1 ≤ H := conductor_height_log_ge_one Q (by omega) (T + 2) (by linarith)
  have hHp : 0 < H := by linarith
  have ha : 1 / 2 ≤ a := by
    have hh : c / H ≤ 1 / 4 := calc
      c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
      _ ≤ 1 / 4 := by simpa using hc4
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    have hh : 0 ≤ c / H := by positivity
    dsimp [a]
    linarith
  have hab : a ≤ b := ha1.trans hb.le
  have hpoint (z : ℂ) (hz : z ∈ uIcc a b ×ℂ uIcc (-T) T) :
      χ.L z ≠ 0 ∧ ‖logDeriv χ.L z‖ ≤ M0 * H ^ 2 := by
    have hzre : a ≤ z.re ∧ z.re ≤ b := by simpa [uIcc_of_le hab] using hz.1
    have hzim : -T ≤ z.im ∧ z.im ≤ T := by
      simpa [uIcc_of_le (show -T ≤ T by linarith)] using hz.2
    have hf := div_le_div_of_nonneg_right hcc0 hHp.le
    apply he χ hχ hne z
    · change 1 - c0 / H ≤ z.re
      dsimp [a] at hzre
      linarith
    · exact hzre.2.trans hb2
    · exact abs_le.mpr hzim
  have hr := hrect χ X a b T (M0 * H ^ 2) hX ha hab hb hb2
    (by linarith) (by positivity) (fun z hz => (hpoint z hz).1) (fun z hz => (hpoint z hz).2)
  have hlen : b - a ≤ 2 := by linarith
  have hterm : 2 * (M0 * H ^ 2 * X ^ b / T ^ 2) * (b - a) ≤
      4 * M0 * H ^ 2 * X ^ b / T ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hlen
      (by positivity : 0 ≤ 2 * (M0 * H ^ 2 * X ^ b / T ^ 2))
    convert hh using 1
    ring
  calc
    _ ≤ K * (M0 * H ^ 2) * X ^ a +
        2 * (M0 * H ^ 2 * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + E) * X ^ b / T := hr
    _ ≤ K * (M0 * H ^ 2) * X ^ a +
        4 * M0 * H ^ 2 * X ^ b / T ^ 2 +
        2 * (1 / (b - 1) + E) * X ^ b / T := by linarith
    _ = _ := by dsimp [a, H]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszExponentialParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem riesz_polynomial_absorption (C d : ℝ) (hd : 0 < d) :
    ∀ᶠ y : ℝ in atTop, C * (y ^ 2 + 1) ≤ Real.exp (d * y) := by
  have hp := (isLittleO_pow_exp_pos_mul_atTop 2 hd).const_mul_left C
  have hc := (isLittleO_pow_exp_pos_mul_atTop 0 hd).const_mul_left C
  have hb := (hp.add hc).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb] with y hy
  have hh := (le_abs_self (C * y ^ 2 + C)).trans (by
    simpa only [pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), one_mul] using hy)
  nlinarith

theorem riesz_exponential_error (c A B E : ℝ) (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∀ᶠ y : ℝ in atTop, ∀ H : ℝ, 0 < H → H ≤ 3 * y →
      A * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 - c / H) +
        B * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 +
        2 * (1 / ((1 + 1 / y ^ 2) - 1) + E) *
          (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
        3 * Real.exp (y ^ 2 - (c / 6) * y) := by
  let d := c / 6
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 2 * d ≤ 1 := by dsimp [d]; linarith
  have hp1 := riesz_polynomial_absorption (9 * A) d hd
  have hp2 := riesz_polynomial_absorption (9 * B * Real.exp 1) d hd
  have hp3 := riesz_polynomial_absorption (2 * (1 + E) * Real.exp 1) d hd
  filter_upwards [hp1, hp2, hp3, eventually_ge_atTop (1 : ℝ)] with y hyA hyB hyE hy1
  intro H hH hHy
  have hy0 : 0 < y := by linarith
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0.ne'
  have hH2 : H ^ 2 ≤ 9 * y ^ 2 := by nlinarith
  have h1 : A * H ^ 2 ≤ Real.exp (d * y) := by
    apply le_trans _ hyA
    nlinarith [mul_le_mul_of_nonneg_left hH2 hA]
  have h2 : B * H ^ 2 * Real.exp 1 ≤ Real.exp (d * y) := by
    apply le_trans _ hyB
    have he := Real.exp_pos (1 : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hH2 (mul_nonneg hB he.le)]
  have h3 : 2 * (y ^ 2 + E) * Real.exp 1 ≤ Real.exp (d * y) := by
    apply le_trans _ hyE
    have he := Real.exp_pos (1 : ℝ)
    nlinarith [mul_nonneg hE (sq_nonneg y),
      mul_nonneg (mul_nonneg hE (sq_nonneg y)) he.le]
  have hrpow (r : ℝ) : (Real.exp (y ^ 2)) ^ r = Real.exp (y ^ 2 * r) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hr : (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) =
      Real.exp (y ^ 2) * Real.exp 1 := by
    rw [hrpow, show y ^ 2 * (1 + 1 / y ^ 2) = y ^ 2 + 1 by field_simp,
      Real.exp_add]
  have hgap : y ^ 2 * (1 - c / H) ≤ y ^ 2 - 2 * d * y := by
    have hh : c * y / 3 ≤ c / H * y ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hHy (show 0 ≤ c * y by positivity)
      rw [show c / H * y ^ 2 = c * y ^ 2 / H by ring]
      apply (le_div_iff₀ hH).mpr
      nlinarith
    dsimp [d]
    nlinarith
  have ht1 : A * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 - c / H) ≤
      Real.exp (y ^ 2 - d * y) := by
    rw [hrpow]
    calc
      _ ≤ Real.exp (d * y) * Real.exp (y ^ 2 - 2 * d * y) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr hgap) (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht2 : B * H ^ 2 * (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 ≤
      Real.exp (y ^ 2 - d * y) := by
    rw [hr, ← Real.exp_nat_mul]
    calc
      _ = (B * H ^ 2 * Real.exp 1) * Real.exp (y ^ 2 - 2 * y) := by
        rw [Real.exp_sub]; ring_nf
      _ ≤ Real.exp (d * y) * Real.exp (y ^ 2 - 2 * y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have ht3 : 2 * (1 / ((1 + 1 / y ^ 2) - 1) + E) *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
      Real.exp (y ^ 2 - d * y) := by
    rw [hr, show 1 / ((1 + 1 / y ^ 2) - 1) = y ^ 2 by field_simp; ring]
    calc
      _ = (2 * (y ^ 2 + E) * Real.exp 1) * Real.exp (y ^ 2 - y) := by
        rw [Real.exp_sub]; ring
      _ ≤ Real.exp (d * y) * Real.exp (y ^ 2 - y) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  dsimp [d] at ht1 ht2 ht3
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterRieszBoundary.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_riesz_boundary_data : ∃ c C : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ c ≤ actualPageConstant / 10 ∧ 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      (∀ i : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T + 2 →
        1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
          analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1) ∧
      (∀ i j : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T + 2 →
        |((actualCharacterZeros χ).zeros j).im| ≤ T + 2 →
        1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros j).re → i = j) ∧
      ∃ a : ℝ, 1 - 2 * c / H ≤ a ∧ a ≤ 1 - c / H ∧
        ∀ s : ℂ, ((s.re = a ∧ |s.im| ≤ T) ∨
          (a ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| = T)) →
          χ.L s ≠ 0 ∧ ‖logDeriv χ.L s‖ ≤ C * H ^ 2 := by
  obtain ⟨c0, hc0, hnear⟩ := character_near_zero_simple
  obtain ⟨C0, hC0, hbound⟩ := character_logDeriv_logarithmic_separation
  let c := min (c0 / 4) (min (1 / 4) (actualPageConstant / 10))
  have hc : 0 < c := lt_min (by positivity) (lt_min (by norm_num)
    (div_pos actualPageConstant_pos (by norm_num)))
  have hc4 : c ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcp : c ≤ actualPageConstant / 10 := (min_le_right _ _).trans (min_le_right _ _)
  have hcc : 4 * c ≤ c0 := by
    have hh := min_le_left (c0 / 4) (min (1 / 4) (actualPageConstant / 10))
    dsimp [c]
    linarith
  refine ⟨c, C0 * (1 + 2 / c), hc, hc4, hcp, by positivity, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have htlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  let δ := c / H
  have hδ : 0 < δ := div_pos hc hHp
  have hδ4 : δ ≤ 1 / 4 := calc
    c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
    _ ≤ 1 / 4 := by simpa using hc4
  obtain ⟨hr, hu⟩ := hnear χ (T + 2) (by linarith)
  rw [show T + 2 + 2 = T + 4 by ring] at hr hu
  have hfrac : 4 * c / H ≤ c0 / H := div_le_div_of_nonneg_right hcc hHp.le
  have hr' (i : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T + 2)
      (hn : 1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re) :
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
        analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1 := by
    apply hr i hi
    change 1 - c0 / H ≤ _
    linarith
  have hu' (i j : ℕ) (hi : |((actualCharacterZeros χ).zeros i).im| ≤ T + 2)
      (hj : |((actualCharacterZeros χ).zeros j).im| ≤ T + 2)
      (hni : 1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros i).re)
      (hnj : 1 - 4 * c / H ≤ ((actualCharacterZeros χ).zeros j).re) : i = j := by
    apply hu i j hi hj <;> change 1 - c0 / H ≤ _ <;> linarith
  refine ⟨hr', hu', ?_⟩
  obtain ⟨a, ha, ha', hsep⟩ := one_zero_boundary_cut (actualCharacterZeros χ).zeros δ T
    hδ hδ4 hT (fun i hi hn => (hr' i hi (by simpa [δ, mul_div_assoc] using hn)).2.1)
    (fun i j hi hj hni hnj => hu' i j hi hj
      (by simpa [δ, mul_div_assoc] using hni) (by simpa [δ, mul_div_assoc] using hnj))
  refine ⟨a, by simpa [δ, mul_div_assoc] using ha, ha', ?_⟩
  intro s hs
  have hsa : a ≤ s.re := by
    rcases hs with hs | hs
    · exact hs.1.ge
    · exact hs.1
  have hs2 : s.re ≤ 2 := by
    rcases hs with hs | hs
    · rw [hs.1]; linarith
    · exact hs.2.1
  have hst : |s.im| ≤ T := by
    rcases hs with hs | hs
    · exact hs.2
    · exact hs.2.2.le
  have hspos : 1 / 2 ≤ s.re := by linarith
  have hdist := hsep s hs
  have hne : χ.L s ≠ 0 := by
    have hcn : χ.completed s ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
      have hh := hdist i
      rw [hi, sub_self, norm_zero] at hh
      linarith
    rw [χ.L_eq_completed_mul_all]
    exact mul_ne_zero hcn (χ.gammaInverse_ne_zero s (by linarith))
  refine ⟨hne, ?_⟩
  have hb := hbound χ s (δ / 2) hspos hs2 (by positivity) hdist
  have hlogs : Real.log χ.modulus + Real.log (|s.im| + 2) + 1 ≤ H := by
    have hh := Real.log_le_log (by positivity : 0 < |s.im| + 2)
      (show |s.im| + 2 ≤ T + 4 by linarith)
    dsimp [H]
    linarith
  have hinv : (δ / 2)⁻¹ = 2 * H / c := by dsimp [δ]; field_simp
  have hcost : 1 + (δ / 2)⁻¹ ≤ H * (1 + 2 / c) := by
    rw [hinv]
    calc
      1 + 2 * H / c ≤ H + 2 * H / c := add_le_add hH le_rfl
      _ = H * (1 + 2 / c) := by ring
  calc
    _ ≤ C0 * H * (H * (1 + 2 / c)) := hb.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hlogs hC0.le) hcost
        (by positivity) (by positivity))
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterRieszLocalBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem character_riesz_local_bound : ∃ c A B E : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ c ≤ actualPageConstant / 10 ∧ 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      ∃ e : Option ℕ,
        (∀ i, e = some i → 1 - 2 * c / H < ((actualCharacterZeros χ).zeros i).re ∧
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
        (∀ i, 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) ∧
        ∀ X b : ℝ, 1 ≤ X → 1 < b → b ≤ 2 →
          ‖characterRieszMean χ X - characterRieszZeroTerm χ X e‖ ≤
            A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
              2 * (1 / (b - 1) + E) * X ^ b / T := by
  obtain ⟨c, C, hc, hc4, hcp, hC, hdata⟩ := character_riesz_boundary_data
  obtain ⟨K, E, hK, hE, hrect⟩ := characterRieszMean_residue_rectangle_bound
  refine ⟨c, K * C, 4 * C, E, hc, hc4, hcp, by positivity, by positivity, hE, ?_⟩
  intro χ T hT
  dsimp only
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have htlog : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  have hδ : 0 < c / H := div_pos hc hHp
  have hδ4 : c / H ≤ 1 / 4 := calc
    c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
    _ ≤ 1 / 4 := by simpa using hc4
  obtain ⟨hr, hu, a, ha, ha', hedge⟩ := hdata χ T hT
  change 1 - 2 * c / H ≤ a at ha
  change a ≤ 1 - c / H at ha'
  have ha0 : 1 / 2 ≤ a := by rw [mul_div_assoc] at ha; linarith
  have ha1 : a < 1 := by linarith
  have hreal (i : ℕ) (hi : a ≤ ((actualCharacterZeros χ).zeros i).re)
      (hit : |((actualCharacterZeros χ).zeros i).im| ≤ T) :
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
        analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1 := by
    apply hr i (by linarith)
    change 1 - 4 * c / H ≤ _
    have hh : 0 ≤ c / H := hδ.le
    rw [mul_div_assoc] at ha ⊢
    linarith
  have huniq (i j : ℕ) (hi : a ≤ ((actualCharacterZeros χ).zeros i).re)
      (hj : a ≤ ((actualCharacterZeros χ).zeros j).re)
      (hit : |((actualCharacterZeros χ).zeros i).im| ≤ T)
      (hjt : |((actualCharacterZeros χ).zeros j).im| ≤ T) : i = j := by
    apply hu i j (by linarith) (by linarith)
    · change 1 - 4 * c / H ≤ _
      rw [mul_div_assoc] at ha ⊢
      linarith
    · change 1 - 4 * c / H ≤ _
      rw [mul_div_assoc] at ha ⊢
      linarith
  obtain ⟨e, he, hecomplete, heres⟩ := character_riesz_zero_selection χ a T
    (by linarith) ha1 (by linarith) (fun s hs ht => (hedge s (.inl ⟨hs, ht⟩)).1)
    hreal huniq
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hai, hsq, him⟩ := he i hi
    exact ⟨ha.trans_lt hai, hsq, him⟩
  · intro i hi hit
    exact hecomplete i (ha'.trans hi) hit
  · intro X b hX hb hb2
    have hab : a ≤ b := ha1.le.trans hb.le
    have hbound (s : ℂ) (hs : (s.re = a ∧ |s.im| ≤ T) ∨
        (a ≤ s.re ∧ s.re ≤ b ∧ |s.im| = T)) : ‖logDeriv χ.L s‖ ≤ C * H ^ 2 := by
      apply (hedge s _).2
      rcases hs with hs | hs
      · exact .inl hs
      · exact .inr ⟨hs.1, hs.2.1.trans hb2, hs.2.2⟩
    have hh := hrect χ X a b T (C * H ^ 2) (characterRieszZeroTerm χ X e)
      hX ha0 hab hb hb2 (by linarith) (by positivity)
      (heres X b (by linarith) hb) hbound
    have hx : X ^ a ≤ X ^ (1 - c / H) := Real.rpow_le_rpow_of_exponent_le hX ha'
    have hfirst := mul_le_mul_of_nonneg_left hx (show 0 ≤ K * (C * H ^ 2) by positivity)
    have hlen : b - a ≤ 2 := by linarith
    have hsecond := mul_le_mul_of_nonneg_left hlen
      (show 0 ≤ 2 * (C * H ^ 2 * X ^ b / T ^ 2) by positivity)
    calc
      _ ≤ K * (C * H ^ 2) * X ^ a +
          2 * (C * H ^ 2 * X ^ b / T ^ 2) * (b - a) +
          2 * (1 / (b - 1) + E) * X ^ b / T := hh
      _ ≤ K * (C * H ^ 2) * X ^ (1 - c / H) +
          2 * (C * H ^ 2 * X ^ b / T ^ 2) * 2 +
          2 * (1 / (b - 1) + E) * X ^ b / T := by linarith
      _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterRieszLocalDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem character_riesz_height_log_bound (χ : PrimitiveComplexCharacter) (y : ℝ)
    (hy : 5 ≤ y) (hχ : (χ.modulus : ℝ) ≤ Real.exp y) :
    0 < Real.log χ.modulus + Real.log (Real.exp y + 4) + 1 ∧
      Real.log χ.modulus + Real.log (Real.exp y + 4) + 1 ≤ 3 * y := by
  have hq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have ht : 0 ≤ Real.log (Real.exp y + 4) := Real.log_nonneg (by linarith [Real.exp_pos y])
  refine ⟨by linarith, ?_⟩
  have hqy : Real.log χ.modulus ≤ y := by
    simpa only [Real.log_exp] using Real.log_le_log (by exact_mod_cast χ.positive) hχ
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hty : Real.log (Real.exp y + 4) ≤ Real.log 2 + y := by
    calc
      _ ≤ Real.log (2 * Real.exp y) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem character_riesz_local_decay : ∃ c d : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ c ≤ actualPageConstant / 10 ∧ 0 < d ∧
    ∀ᶠ y : ℝ in atTop, ∀ χ : PrimitiveComplexCharacter, (χ.modulus : ℝ) ≤ Real.exp y →
      let H := Real.log χ.modulus + Real.log (Real.exp y + 4) + 1
      ∃ e : Option ℕ,
        (∀ i, e = some i → 1 - 2 * c / H < ((actualCharacterZeros χ).zeros i).re ∧
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
        (∀ i, 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          |((actualCharacterZeros χ).zeros i).im| ≤ Real.exp y → e = some i) ∧
        ‖characterRieszMean χ (Real.exp (y ^ 2)) -
            characterRieszZeroTerm χ (Real.exp (y ^ 2)) e‖ ≤
          3 * Real.exp (y ^ 2 - d * y) := by
  obtain ⟨c, A, B, E, hc, hc4, hcp, hA, hB, hE, hbound⟩ := character_riesz_local_bound
  refine ⟨c, c / 6, hc, hc4, hcp, by positivity, ?_⟩
  filter_upwards [riesz_exponential_error c A B E hc hc4 hA.le hB.le hE.le,
    eventually_ge_atTop (5 : ℝ)] with y hy hy5
  intro χ hχ
  have hy0 : 0 < y := by linarith
  have hT : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  obtain ⟨e, he, hec, hb⟩ := hbound χ (Real.exp y) hT
  refine ⟨e, he, hec, ?_⟩
  have hb1 : 1 < 1 + 1 / y ^ 2 := by
    have hh : 0 < 1 / y ^ 2 := by positivity
    linarith
  have hb2 : 1 + 1 / y ^ 2 ≤ 2 := by
    have hys : 1 ≤ y ^ 2 := by nlinarith
    have hh : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hys
    linarith
  have hr := hb (Real.exp (y ^ 2)) (1 + 1 / y ^ 2)
    (Real.one_le_exp (sq_nonneg y)) hb1 hb2
  obtain ⟨hH, hHy⟩ := character_riesz_height_log_bound χ y hy5 hχ
  exact hr.trans (hy _ hH hHy)

theorem character_riesz_local_sqrt_decay : ∃ c d : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ c ≤ actualPageConstant / 10 ∧ 0 < d ∧
    ∀ᶠ X : ℝ in atTop, ∀ χ : PrimitiveComplexCharacter,
      (χ.modulus : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      let T := Real.exp (Real.sqrt (Real.log X))
      let H := Real.log χ.modulus + Real.log (T + 4) + 1
      ∃ e : Option ℕ,
        (∀ i, e = some i → 1 - 2 * c / H < ((actualCharacterZeros χ).zeros i).re ∧
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
        (∀ i, 1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) ∧
        ‖characterRieszMean χ X - characterRieszZeroTerm χ X e‖ ≤
          3 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨c, d, hc, hc4, hcp, hd, h⟩ := character_riesz_local_decay
  refine ⟨c, d, hc, hc4, hcp, hd, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hx : 0 < X := by linarith
  have heq : Real.exp ((Real.sqrt (Real.log X)) ^ 2) = X := by
    rw [Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx]
  intro χ hχ
  obtain ⟨e, he, hec, hb⟩ := hX χ hχ
  refine ⟨e, he, hec, ?_⟩
  dsimp only [Function.comp_apply] at hb
  rw [heq, Real.exp_sub, Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx] at hb
  simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, neg_mul] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaTrigonometric.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem zeta_trigonometric_nonneg (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I)).re +
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have hprincipal (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1]
    exact map_one _
  simpa only [one_pow, hprincipal, one_mul] using
    complex_character_trigonometric_sum_nonneg (1 : DirichletCharacter ℂ 1) σ t hσ

theorem zeta_near_zero_trigonometric_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (ρ : ℂ), regularizedZeta ρ = 0 → 1 / 2 ≤ ρ.re →
      ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
        4 / (σ - ρ.re) ≤ 3 / (σ - 1) +
          4 * realZeroKernel (σ - 1) ρ.im +
          realZeroKernel (σ - 1) (2 * ρ.im) + C * (Real.log (|ρ.im| + 2) + 1) := by
  obtain ⟨A, hA, ha⟩ := zeta_near_zero_gap_bound
  obtain ⟨B, hB, hb⟩ := exists_vonMangoldt_logarithmic_upper
  obtain ⟨V, hV, hv⟩ := exists_vonMangoldt_series_bound
  refine ⟨4 * A + 2 * B + 3 * V, by positivity, ?_⟩
  intro ρ hρ hρhalf σ hσ hσ2
  let s : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I
  have ht := zeta_trigonometric_nonneg σ ρ.im hσ
  have hgap := ha ρ hρ hρhalf σ hσ hσ2
  have hright := hb ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I)
    (by simpa using hσ) (by simpa using hσ2)
  have hreal := (Complex.re_le_norm _).trans (hv σ hσ hσ2)
  have hformula := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := s) (by simpa [s] using hσ)
  change LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = _ at hformula
  have hreg := regularizedZeta_logDeriv s (by simpa [s] using hσ)
  have hker : ((s - 1)⁻¹).re = realZeroKernel (σ - 1) ρ.im := by
    simpa [s] using realZeroKernel_complex_sub s 1
  have hid : (logDeriv regularizedZeta s).re = realZeroKernel (σ - 1) ρ.im -
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s).re := by
    rw [hreg, Complex.add_re, hker, hformula, neg_div, Complex.neg_re]
    simp only [logDeriv_apply]
    ring
  change 1 / (σ - ρ.re) ≤ (logDeriv regularizedZeta s).re + _ at hgap
  rw [hid] at hgap
  have hdouble := log_double_abs_height_le ρ.im
  have hlog : 0 ≤ Real.log (|ρ.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
  have hBdouble := mul_le_mul_of_nonneg_left hdouble hB.le
  have hAlog := mul_nonneg hA.le hlog
  have hBlog := mul_nonneg hB.le hlog
  have hVlog := mul_nonneg hV.le hlog
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero] at hright
  dsimp only [s] at hgap
  simp only [div_eq_mul_inv] at hreal hgap ⊢
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaZeroFreeRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric
open scoped Topology

theorem regularizedZeta_small_height_gap : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
    ∀ ρ : ℂ, regularizedZeta ρ = 0 → 1 - r ≤ ρ.re → r ≤ |ρ.im| := by
  have hn := (regularizedZeta_analytic 1).continuousAt.eventually_ne
    (show regularizedZeta 1 ≠ 0 by simp)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hn
  let r := min (R / 4) (1 / 4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrR : r ≤ R / 4 := min_le_left _ _
  refine ⟨r, hr, min_le_right _ _, ?_⟩
  intro ρ hρ hnear
  have hρ1 := regularizedZeta_zero_re_lt_one ρ hρ
  by_contra hnot
  have hi : |ρ.im| < r := lt_of_not_ge hnot
  have hdist : dist ρ 1 < R := by
    rw [dist_eq_norm]
    have hb := Complex.norm_le_abs_re_add_abs_im (ρ - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero, abs_of_neg (show ρ.re - 1 < 0 by linarith)] at hb
    linarith
  exact hball hdist hρ

theorem realZeroKernel_away_bound (r δ t : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : r ≤ |t|) : realZeroKernel δ t ≤ 1 / r ^ 2 := by
  have ht2 : r ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
  unfold realZeroKernel
  calc
    δ / (δ ^ 2 + t ^ 2) ≤ 1 / (δ ^ 2 + t ^ 2) :=
      div_le_div_of_nonneg_right hδ1 (by positivity)
    _ ≤ 1 / r ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

theorem regularizedZeta_zero_free_region : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
    ∀ ρ : ℂ, regularizedZeta ρ = 0 →
      c / (Real.log (|ρ.im| + 2) + 1) ≤ 1 - ρ.re := by
  obtain ⟨r, hr, hr4, hsmall⟩ := regularizedZeta_small_height_gap
  obtain ⟨C, hC, hbound⟩ := zeta_near_zero_trigonometric_bound
  let D := C + 5 / r ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let c := min r (1 / (2000 * (D + 1)))
  have hc : 0 < c := lt_min hr (by positivity)
  have hcr : c ≤ r := min_le_left _ _
  have hcc : c ≤ 1 / (2000 * (D + 1)) := min_le_right _ _
  refine ⟨c, hc, hcr.trans hr4, ?_⟩
  intro ρ hρ
  let H := Real.log (|ρ.im| + 2) + 1
  have hH : 1 ≤ H := by
    have hh := Real.log_nonneg (show 1 ≤ |ρ.im| + 2 by linarith [abs_nonneg ρ.im])
    dsimp [H]
    linarith
  have hHp : 0 < H := by linarith
  let δ := 1 / (100 * (D + 1) * H)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hbudget : δ * (D * H) ≤ 1 / 100 := by
    dsimp [δ]
    have he : (1 / (100 * (D + 1) * H)) * (D * H) = D / (100 * (D + 1)) := by
      field_simp
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hcut : c / H ≤ δ / 20 := by
    have hh := div_le_div_of_nonneg_right hcc hHp.le
    apply hh.trans_eq
    dsimp [δ]
    field_simp
    ring
  have hcrH : c / H ≤ r := by
    calc
      c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
      _ ≤ r := by simpa using hcr
  by_contra hnot
  have hnear : 1 - δ / 20 ≤ ρ.re := by
    change ¬c / H ≤ 1 - ρ.re at hnot
    linarith [lt_of_not_ge hnot]
  have hnearR : 1 - r ≤ ρ.re := by
    change ¬c / H ≤ 1 - ρ.re at hnot
    linarith [lt_of_not_ge hnot]
  have hhalf : 1 / 2 ≤ ρ.re := by linarith
  have hi := hsmall ρ hρ hnearR
  have hk1 := realZeroKernel_away_bound r δ ρ.im hr hδ hδ1 hi
  have hk2 := realZeroKernel_away_bound r δ (2 * ρ.im) hr hδ hδ1 (by
    rw [abs_mul]
    norm_num
    linarith)
  have hupper := hbound ρ hρ hhalf (1 + δ) (by linarith) (by linarith)
  simp only [add_sub_cancel_left] at hupper
  have hcost : 5 / r ^ 2 ≤ (5 / r ^ 2) * H := by
    exact le_mul_of_one_le_right (by positivity) hH
  have hup : 4 / (1 + δ - ρ.re) ≤ 3 / δ + D * H := by
    dsimp [D, H]
    dsimp [H] at hcost
    simp only [div_eq_mul_inv] at hk1 hk2 hupper hcost ⊢
    nlinarith
  have hρ1 := regularizedZeta_zero_re_lt_one ρ hρ
  have hmass := real_zero_shifted_mass δ (1 + δ - ρ.re) hδ (by linarith) (by linarith)
  have hp := mul_le_mul_of_nonneg_left hup hδ.le
  have he : δ * (3 / δ + D * H) = 3 + δ * (D * H) := by field_simp
  rw [he] at hp
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology Interval

theorem regularizedZeta_logDeriv_off_one (s : ℂ) (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv regularizedZeta s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have he : regularizedZeta =ᶠ[𝓝 s] ((fun z : ℂ => z - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact regularizedZeta_eq z hz
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_mul (f := fun z : ℂ => z - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hs) hz (differentiableAt_id.sub_const _) (differentiableAt_riemannZeta hs)]
  simp [logDeriv_apply]

noncomputable def principalRieszContour (X : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * rieszContourWeight X s

theorem principalRieszContour_rectangle (X : ℝ) (hX : 0 < X) (a b c d : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hc : c < 0) (hd : 0 < d)
    (hne : ∀ s ∈ uIcc a b ×ℂ uIcc c d, regularizedZeta s ≠ 0) :
    rectangleBoundaryIntegral (principalRieszContour X) a b c d =
      (2 * (Real.pi : ℂ) * I) * (X / 2 : ℝ) := by
  let g : ℂ → ℂ := fun s => -logDeriv regularizedZeta s * rieszContourWeight X s
  let p : ℂ → ℂ := fun s => rieszContourWeight X s / (s - 1)
  have hspos (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc c d) : 0 < s.re :=
    ha.trans_le ((uIcc_of_le (ha1.trans hb).le) ▸ hs.1).1
  have hg : ∀ s ∈ uIcc a b ×ℂ uIcc c d, AnalyticAt ℂ g s := by
    intro s hs
    exact (((regularizedZeta_analytic s).deriv.div (regularizedZeta_analytic s)
      (hne s hs)).neg).mul (rieszContourWeight_analyticAt X hX s (hspos s hs))
  have hnot (s : ℂ) (hs : s ∈ contourRectangleBoundary a b c d) : s ≠ 1 :=
    contourBoundary_ne_interior ⟨ha1, hb, hc, hd⟩ hs
  have hgI : RectangleIntegrable g a b c d := rectangleIntegrable_of_continuousOn
    (fun s hs => (hg s ⟨hs.1, hs.2.1⟩).continuousAt.continuousWithinAt)
  have hpI : RectangleIntegrable p a b c d := by
    apply rectangleIntegrable_of_continuousOn
    intro s hs
    exact ((rieszContourWeight_analyticAt X hX s (hspos s ⟨hs.1, hs.2.1⟩)).div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hnot s hs))).continuousAt.continuousWithinAt
  have heq : rectangleBoundaryIntegral (principalRieszContour X) a b c d =
      rectangleBoundaryIntegral (fun s => g s + p s) a b c d := by
    apply rectangleBoundaryIntegral_congr
    intro s hs
    have hz : riemannZeta s ≠ 0 := by
      intro he
      apply hne s ⟨hs.1, hs.2.1⟩
      rw [regularizedZeta_eq s (hnot s hs), he, mul_zero]
    have hh := regularizedZeta_logDeriv_off_one s (hnot s hs) hz
    dsimp [principalRieszContour, g, p]
    rw [hh]
    ring
  rw [heq, rectangleBoundaryIntegral_add hgI hpI, rectangleBoundaryIntegral_eq_zero hg, zero_add]
  have hp := riesz_pole_rectangle X hX 1 a b c d ha ha1 hb hc hd
  change rectangleBoundaryIntegral (fun s => rieszContourWeight X s / (s - 1)) a b c d = _ at hp
  have hweight : rieszContourWeight X (1 : ℂ) = (X / 2 : ℝ) := by
    simp [rieszContourWeight, rieszMellinKernel]
    ring
  simpa only [p, Complex.ofReal_one, hweight] using hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem zeta_logDeriv_from_regularized (s : ℂ) (hs : s ≠ 1)
    (hz : regularizedZeta s ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ ‖s - 1‖) :
    ‖logDeriv riemannZeta s‖ ≤ ‖logDeriv regularizedZeta s‖ + 1 / δ := by
  have hzne : riemannZeta s ≠ 0 := by
    intro he
    apply hz
    rw [regularizedZeta_eq s hs, he, mul_zero]
  have he : logDeriv riemannZeta s = logDeriv regularizedZeta s - (s - 1)⁻¹ := by
    rw [regularizedZeta_logDeriv_off_one s hs hzne]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_inv, ← one_div]
  exact div_le_div_of_nonneg_left zero_le_one hδ hd

theorem zeta_logDeriv_right_continuous (b : ℝ) (hb : 1 < b) :
    Continuous (fun t : ℝ => -logDeriv riemannZeta (rieszMellinLine b t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs : rieszMellinLine b t ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [rieszMellinLine_re, Complex.one_re] at hh
    linarith
  have ha := analyticOn_riemannZeta (rieszMellinLine b t) hs
  have hn := riemannZeta_ne_zero_of_one_le_re (by simpa using hb.le : 1 ≤ (rieszMellinLine b t).re)
  exact (((ha.deriv.div ha hn).neg).continuousAt).comp (rieszMellinLine_continuous b).continuousAt

theorem principalRieszMean_rectangle_bound : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ X a b T M : ℝ, 1 ≤ X → 1 / 2 ≤ a → a < 1 → 1 < b → b ≤ 2 → 0 < T → 0 ≤ M →
      (∀ s ∈ uIcc a b ×ℂ uIcc (-T) T, regularizedZeta s ≠ 0) →
      (∀ s ∈ uIcc a b ×ℂ uIcc (-T) T, ‖logDeriv regularizedZeta s‖ ≤ M) →
      ‖principalRieszMean X - (X / 2 : ℝ)‖ ≤
        K * (M + 1 / (1 - a)) * X ^ a +
        2 * ((M + 1 / T) * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨K, hK, hleft⟩ := weightedRiesz_left_segment_bound
  obtain ⟨C, hC, hright⟩ := zeta_logDeriv_right_pole_bound
  refine ⟨K, C, hK, hC, ?_⟩
  intro X a b T M hX ha ha1 hb hb2 hT hM hne hbound
  have hXp : 0 < X := by linarith
  have hab : a ≤ b := by linarith
  have hmem (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : t ∈ Icc (-T) T) :
      (σ : ℂ) + (t : ℂ) * I ∈ uIcc a b ×ℂ uIcc (-T) T := by
    constructor
    · simpa [uIcc_of_le hab] using hσ
    · simpa [uIcc_of_le (show -T ≤ T by linarith)] using ht
  have hlow (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖-logDeriv riemannZeta (rieszMellinLine a t)‖ ≤ M + 1 / (1 - a) := by
    have hs : rieszMellinLine a t ≠ 1 := by
      intro he
      have hh := congrArg Complex.re he
      simp only [rieszMellinLine_re, Complex.one_re] at hh
      linarith
    have hd : 1 - a ≤ ‖rieszMellinLine a t - 1‖ := by
      have hh := Complex.abs_re_le_norm (rieszMellinLine a t - 1)
      simpa [abs_of_neg (show a - 1 < 0 by linarith)] using hh
    have hm := hmem a t ⟨le_rfl, hab⟩ ht
    simpa only [norm_neg] using (zeta_logDeriv_from_regularized _ hs (hne _ hm)
      (1 - a) (by linarith) hd).trans (add_le_add (hbound _ hm) le_rfl)
  have hedge (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : |t| = T) :
      ‖-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M + 1 / T := by
    have hi : (((σ : ℂ) + (t : ℂ) * I) - 1).im = t := by simp
    have hd : T ≤ ‖((σ : ℂ) + (t : ℂ) * I) - 1‖ := by
      have hh := Complex.abs_im_le_norm (((σ : ℂ) + (t : ℂ) * I) - 1)
      rwa [hi, ht] at hh
    have hs : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro he
      rw [he, sub_self, norm_zero] at hd
      linarith
    have hm := hmem σ t hσ (abs_le.mp (le_of_eq ht))
    simpa only [norm_neg] using (zeta_logDeriv_from_regularized _ hs (hne _ hm)
      T hT hd).trans (add_le_add (hbound _ hm) le_rfl)
  have hl := hleft (fun s => -logDeriv riemannZeta s) X a T (M + 1 / (1 - a))
    hXp ha (by positivity) hlow
  have hl' : ‖∫ t in -T..T, principalRieszContour X ((a : ℂ) + (t : ℂ) * I)‖ ≤
      K * (M + 1 / (1 - a)) * X ^ a := by
    simpa only [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
      integral_Icc_eq_integral_Ioc, principalRieszContour, rieszContourWeight,
      rieszVerticalWeight, rieszMellinLine] using hl
  have hu := weightedRiesz_horizontal_segment_bound (fun s => -logDeriv riemannZeta s)
    X a b T (M + 1 / T) hX hab (by simpa [abs_of_pos hT]) (by positivity)
    (fun σ hσ => hedge σ T hσ (abs_of_pos hT))
  have hd := weightedRiesz_horizontal_segment_bound (fun s => -logDeriv riemannZeta s)
    X a b (-T) (M + 1 / T) hX hab (by simpa [abs_neg, abs_of_pos hT]) (by positivity)
    (fun σ hσ => hedge σ (-T) hσ (by rw [abs_neg, abs_of_pos hT]))
  rw [neg_sq] at hd
  have hr := principalRieszContour_rectangle X hXp a b (-T) T (by linarith) ha1 hb
    (by linarith) hT hne
  have hr' : rectangleBoundaryIntegral (principalRieszContour X) a b (-T) T =
      I * (((2 * Real.pi : ℝ) : ℂ) * (X / 2 : ℝ)) := by
    rw [hr]
    push_cast
    ring
  have hv := rectangle_vertical_shift_residue_norm_bound _ a b (-T) T _ hr'
  have hrightBound (t : ℝ) : ‖-logDeriv riemannZeta (rieszMellinLine b t)‖ ≤ 1 / (b - 1) + C := by
    simpa only [norm_neg, rieszMellinLine_re] using hright (rieszMellinLine b t) (by simpa using hb) (by simpa using hb2)
  have ht := riesz_residue_truncation (fun s => -logDeriv riemannZeta s) X b
    (1 / (b - 1) + C) T (X / 2 : ℝ) hXp hb.le (by positivity) hT
    (zeta_logDeriv_right_continuous b hb) hrightBound
  rw [← principalRieszMean_eq_vertical_logDerivative X b hXp hb] at ht
  change ‖(∫ t in -T..T, principalRieszContour X ((b : ℂ) + (t : ℂ) * I)) - _‖ ≤ _ at hv
  change ‖principalRieszMean X - (X / 2 : ℝ)‖ ≤
    ‖(∫ t in -T..T, principalRieszContour X ((b : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ) * (X / 2 : ℝ)‖ + _ at ht
  change ‖∫ σ in a..b, principalRieszContour X ((σ : ℂ) + (T : ℂ) * I)‖ ≤ _ at hu
  change ‖∫ σ in a..b, principalRieszContour X ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ _ at hd
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaLocalSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem zeta_local_mass_bound : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ,
    (∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℝ)) ≤
      D * Real.log (|t| + 2) := by
  let D := (Real.log 96 / Real.log 2 + 2) / Real.log (7 / 6)
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h96 : 0 < Real.log (96 : ℝ) := Real.log_pos (by norm_num)
  have h76 : 0 < Real.log (7 / 6 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro t
  have hL : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hconst : Real.log 96 ≤ (Real.log 96 / Real.log 2) * Real.log (|t| + 2) := by
    have hm := mul_le_mul_of_nonneg_left hL (div_nonneg h96.le h2.le)
    have he : (Real.log 96 / Real.log 2) * Real.log 2 = Real.log 96 := by field_simp
    rwa [he] at hm
  apply (zetaDiskZeros_mass_bound t).trans
  have hlog : Real.log (96 * (|t| + 2) ^ 2) = Real.log 96 + 2 * Real.log (|t| + 2) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rfl
  rw [hlog]
  dsimp [D]
  apply (div_le_iff₀ h76).mpr
  have he : (Real.log 96 / Real.log 2 + 2) / Real.log (7 / 6) *
      Real.log (|t| + 2) * Real.log (7 / 6) =
      (Real.log 96 / Real.log 2 + 2) * Real.log (|t| + 2) := by field_simp
  rw [he]
  nlinarith

theorem zeta_local_logDeriv_separated : ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ) (w : ℂ) (δ : ℝ), ‖w‖ ≤ 5 / 4 → zetaAtHeight t w ≠ 0 → 0 < δ →
      (∀ z ∈ zetaDiskZeros t, δ ≤ ‖w - z‖) →
      ‖logDeriv (zetaAtHeight t) w‖ ≤
        C * Real.log (|t| + 2) * (1 + δ⁻¹) := by
  obtain ⟨A, hA, ha⟩ := zeta_local_factor_bound
  obtain ⟨D, hD, hd⟩ := zeta_local_mass_bound
  refine ⟨A + D, by positivity, ?_⟩
  intro t w δ hw hne hδ hsep
  have hsum : ‖∑ z ∈ zetaDiskZeros t,
      (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z)‖ ≤
        (∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℝ)) / δ := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro z hz
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (hsep z hz)
  have hmass := div_le_div_of_nonneg_right (hd t) hδ.le
  have he := norm_le_norm_sub_add (logDeriv (zetaAtHeight t) w)
    (∑ z ∈ zetaDiskZeros t, (analyticOrderNatAt (zetaAtHeight t) z : ℂ) / (w - z))
  have herr := ha t w hw hne
  have hlog : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hAlog := mul_nonneg hA.le hlog
  have hDlog := mul_nonneg hD.le hlog
  have hAinv := mul_nonneg hAlog (inv_nonneg.mpr hδ.le)
  simp only [div_eq_mul_inv] at hmass hsum he herr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZetaZeroFreeLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem zeta_zero_free_logDeriv_data : ∃ c C : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ s : ℂ, 1 - c / (Real.log (T + 4) + 1) ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        regularizedZeta s ≠ 0 ∧ ‖logDeriv regularizedZeta s‖ ≤
          C * (Real.log (T + 4) + 1) ^ 2 := by
  obtain ⟨c0, hc0, _, hregion⟩ := regularizedZeta_zero_free_region
  obtain ⟨B, hB, hbound⟩ := zeta_local_logDeriv_separated
  let c := min (c0 / 4) (1 / 4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcc : 4 * c ≤ c0 := by
    have hh := min_le_left (c0 / 4) (1 / 4)
    dsimp [c]
    linarith
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  refine ⟨c, B * (1 + c⁻¹), hc, hc4, by positivity, ?_⟩
  intro T hT s hs hs2 ht
  let H := Real.log (T + 4) + 1
  have hH : 1 ≤ H := by
    have hh := Real.log_nonneg (show 1 ≤ T + 4 by linarith)
    dsimp [H]
    linarith
  have hHp : 0 < H := by linarith
  let δ := c / H
  have hδ : 0 < δ := div_pos hc hHp
  have hδ4 : δ ≤ 1 / 4 := by
    calc
      c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
      _ ≤ 1 / 4 := by simpa using hc4
  change 1 - δ ≤ s.re at hs
  have hgap (ρ : ℂ) (hρ : regularizedZeta ρ = 0) (hρt : |ρ.im| ≤ T + 2) :
      4 * δ ≤ 1 - ρ.re := by
    have hden : 0 < Real.log (|ρ.im| + 2) + 1 := by
      have hh := Real.log_nonneg (show 1 ≤ |ρ.im| + 2 by linarith [abs_nonneg ρ.im])
      linarith
    have hd : Real.log (|ρ.im| + 2) + 1 ≤ H := by
      dsimp [H]
      exact add_le_add (Real.log_le_log (by positivity) (by linarith)) le_rfl
    calc
      4 * δ ≤ c0 / H := by
        dsimp [δ]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hcc hHp.le
      _ ≤ c0 / (Real.log (|ρ.im| + 2) + 1) := div_le_div_of_nonneg_left hc0.le hden hd
      _ ≤ 1 - ρ.re := hregion ρ hρ
  have hne : regularizedZeta s ≠ 0 := by
    intro he
    have hh := hgap s he (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  let w : ℂ := s - characterZeroCenter s.im
  have hwval : w = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [w, characterZeroCenter]
  have hw : ‖w‖ ≤ 5 / 4 := by
    rw [hwval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hf : zetaAtHeight s.im w ≠ 0 := by
    simpa only [zetaAtHeight, w, sub_add_cancel] using hne
  have hsep (z : ℂ) (hz : z ∈ zetaDiskZeros s.im) : δ ≤ ‖w - z‖ := by
    have hzero : regularizedZeta (z + characterZeroCenter s.im) = 0 :=
      ((mem_zetaDiskZeros s.im z).mp hz).2
    have hzi := Complex.abs_im_le_norm z
    have hzn := ((mem_zetaDiskZeros s.im z).mp hz).1
    have htri := abs_add_le z.im s.im
    have hzt : |(z + characterZeroCenter s.im).im| ≤ T + 2 := by
      simp only [Complex.add_im, characterZeroCenter_im]
      linarith
    have hh := hgap (z + characterZeroCenter s.im) hzero hzt
    have hre : δ ≤ (w - z).re := by
      rw [hwval]
      simp only [Complex.sub_re, Complex.ofReal_re]
      simp only [Complex.add_re, characterZeroCenter_re] at hh
      linarith
    exact hre.trans (Complex.re_le_norm _)
  have hb := hbound s.im w δ hw hf hδ hsep
  rw [zetaAtHeight_logDeriv_translate, show w + characterZeroCenter s.im = s by
    dsimp [w]; abel] at hb
  have hlog : Real.log (|s.im| + 2) ≤ H := by
    have hh : Real.log (|s.im| + 2) ≤ Real.log (T + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    dsimp [H]
    linarith
  have hcost : 1 + δ⁻¹ ≤ H * (1 + c⁻¹) := by
    have he : δ⁻¹ = H * c⁻¹ := by dsimp [δ]; rw [inv_div]; ring
    rw [he]
    nlinarith
  calc
    _ ≤ B * H * (H * (1 + c⁻¹)) := hb.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hlog hB.le) hcost (by positivity) (by positivity))
    _ = _ := by dsimp [H]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszSupply.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped Interval

theorem principal_riesz_general_bound : ∃ c A B E : ℝ,
    0 < c ∧ c ≤ 1 / 4 ∧ 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ T X b : ℝ, 2 ≤ T → 1 ≤ X → 1 < b → b ≤ 2 →
      let H := Real.log (T + 4) + 1
      ‖principalRieszMean X - (X / 2 : ℝ)‖ ≤
        A * H ^ 2 * X ^ (1 - c / H) + B * H ^ 2 * X ^ b / T ^ 2 +
          2 * (1 / (b - 1) + E) * X ^ b / T := by
  obtain ⟨c, M0, hc, hc4, hM0, hdata⟩ := zeta_zero_free_logDeriv_data
  obtain ⟨K, E, hK, hE, hrect⟩ := principalRieszMean_rectangle_bound
  refine ⟨c, K * (M0 + c⁻¹), 4 * (M0 + 1), E, hc, hc4,
    by positivity, by positivity, hE, ?_⟩
  intro T X b hT hX hb hb2
  dsimp only
  let H := Real.log (T + 4) + 1
  let a := 1 - c / H
  have hH : 1 ≤ H := by
    have hh := Real.log_nonneg (show 1 ≤ T + 4 by linarith)
    dsimp [H]
    linarith
  have hHp : 0 < H := by linarith
  have hfrac : 0 < c / H := div_pos hc hHp
  have hfrac4 : c / H ≤ 1 / 4 := by
    calc
      c / H ≤ c / 1 := div_le_div_of_nonneg_left hc.le (by norm_num) hH
      _ ≤ 1 / 4 := by simpa using hc4
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hab : a ≤ b := by linarith
  have hpoint (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc (-T) T) :
      regularizedZeta s ≠ 0 ∧ ‖logDeriv regularizedZeta s‖ ≤ M0 * H ^ 2 := by
    have hre : a ≤ s.re ∧ s.re ≤ b := by simpa [uIcc_of_le hab] using hs.1
    have him : -T ≤ s.im ∧ s.im ≤ T := by
      simpa [uIcc_of_le (show -T ≤ T by linarith)] using hs.2
    exact hdata T hT s hre.1 (hre.2.trans hb2) (abs_le.mpr him)
  have hh := hrect X a b T (M0 * H ^ 2) hX ha ha1 hb hb2 (by linarith) (by positivity)
    (fun s hs => (hpoint s hs).1) (fun s hs => (hpoint s hs).2)
  have hinv : 1 / (1 - a) = H * c⁻¹ := by
    dsimp [a]
    rw [show 1 - (1 - c / H) = c / H by ring, one_div, inv_div]
    ring
  have hlow : M0 * H ^ 2 + 1 / (1 - a) ≤ (M0 + c⁻¹) * H ^ 2 := by
    rw [hinv]
    have hh := mul_nonneg (inv_nonneg.mpr hc.le) (show 0 ≤ H ^ 2 - H by nlinarith)
    nlinarith
  have hhigh : M0 * H ^ 2 + 1 / T ≤ (M0 + 1) * H ^ 2 := by
    have hi : 1 / T ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have hlength : b - a ≤ 2 := by linarith
  have hfirst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hK.le)
    (Real.rpow_nonneg (by linarith : 0 ≤ X) a)
  have hsecond : 2 * ((M0 * H ^ 2 + 1 / T) * X ^ b / T ^ 2) * (b - a) ≤
      4 * (M0 + 1) * H ^ 2 * X ^ b / T ^ 2 := by
    have hmult := mul_le_mul_of_nonneg_right hhigh
      (show 0 ≤ X ^ b / T ^ 2 by positivity)
    have hprod := mul_le_mul hmult hlength (sub_nonneg.mpr hab)
      (show 0 ≤ (M0 + 1) * H ^ 2 * (X ^ b / T ^ 2) by positivity)
    convert mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
  have hfirst' : K * (M0 * H ^ 2 + 1 / (1 - a)) * X ^ a ≤
      (K * (M0 + c⁻¹)) * H ^ 2 * X ^ a := by
    convert hfirst using 1
    ring
  calc
    _ ≤ K * (M0 * H ^ 2 + 1 / (1 - a)) * X ^ a +
        2 * ((M0 * H ^ 2 + 1 / T) * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + E) * X ^ b / T := hh
    _ ≤ (K * (M0 + c⁻¹)) * H ^ 2 * X ^ a +
        4 * (M0 + 1) * H ^ 2 * X ^ b / T ^ 2 +
        2 * (1 / (b - 1) + E) * X ^ b / T := by linarith
    _ = _ := rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem principal_riesz_height_log_bound (y : ℝ) (hy : 5 ≤ y) :
    0 < Real.log (Real.exp y + 4) + 1 ∧ Real.log (Real.exp y + 4) + 1 ≤ 3 * y := by
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hlog : 0 ≤ Real.log (Real.exp y + 4) := Real.log_nonneg (by linarith)
  refine ⟨by linarith, ?_⟩
  have hh : Real.log (Real.exp y + 4) ≤ Real.log 2 + y := by
    calc
      _ ≤ Real.log (2 * Real.exp y) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem principal_riesz_decay : ∃ d : ℝ, 0 < d ∧ ∀ᶠ y : ℝ in atTop,
    ‖principalRieszMean (Real.exp (y ^ 2)) - (Real.exp (y ^ 2) / 2 : ℝ)‖ ≤
      3 * Real.exp (y ^ 2 - d * y) := by
  obtain ⟨c, A, B, E, hc, hc4, hA, hB, hE, hbound⟩ := principal_riesz_general_bound
  refine ⟨c / 6, by positivity, ?_⟩
  filter_upwards [riesz_exponential_error c A B E hc hc4 hA.le hB.le hE.le,
    eventually_ge_atTop (5 : ℝ)] with y hy hy5
  have hy0 : 0 < y := by linarith
  have hT : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hb1 : 1 < 1 + 1 / y ^ 2 := by
    have hh : 0 < 1 / y ^ 2 := by positivity
    linarith
  have hb2 : 1 + 1 / y ^ 2 ≤ 2 := by
    have hys : 1 ≤ y ^ 2 := by nlinarith
    have hh : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hys
    linarith
  have hh := hbound (Real.exp y) (Real.exp (y ^ 2)) (1 + 1 / y ^ 2) hT
    (Real.one_le_exp (sq_nonneg y)) hb1 hb2
  obtain ⟨hH, hHy⟩ := principal_riesz_height_log_bound y hy5
  exact hh.trans (hy _ hH hHy)

theorem principal_riesz_sqrt_decay : ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℝ in atTop,
    ‖principalRieszMean X - (X / 2 : ℝ)‖ ≤
      3 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, h⟩ := principal_riesz_decay
  refine ⟨d, hd, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hx : 0 < X := by linarith
  have heq : Real.exp ((Real.sqrt (Real.log X)) ^ 2) = X := by
    rw [Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx]
  dsimp only [Function.comp_apply] at hX
  rw [heq, Real.exp_sub, Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log hx] at hX
  simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, neg_mul] using hX

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterContourDiskZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric

theorem PrimitiveComplexCharacter.L_ne_zero_negative_small (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : -1 < z.re) (hz' : z.re ≤ 0) (hne : z ≠ 0) : χ.L z ≠ 0 := by
  rw [χ.L_eq_completed_mul z hne]
  apply mul_ne_zero (χ.completed_ne_zero_left z hz')
  classical
  unfold PrimitiveComplexCharacter.gammaInverse DirichletCharacter.gammaFactor
  split_ifs
  · rw [gammaReal_inverse_factor]
    apply mul_ne_zero hne
    apply mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
    apply inv_ne_zero
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [add_re]
    norm_num
    linarith
  · apply inv_ne_zero
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [add_re, one_re]
    linarith

theorem characterContourZeros_critical (χ : PrimitiveComplexCharacter) (t : ℝ)
    (ht : 3 ≤ |t|) (z : ℂ) (hz : z ∈ characterContourZeros χ t) :
    z ∈ complexCharacterZeros χ ∧ |z.im| ≤ |t| + 3 := by
  obtain ⟨hzball, hzero⟩ := (mem_characterContourZeros χ t z).mp hz
  have hn : ‖z - characterZeroCenter t‖ ≤ 21 / 8 := by
    simpa only [mem_closedBall, dist_eq_norm] using hzball
  have hre := (abs_re_le_norm (z - characterZeroCenter t)).trans hn
  have him := (abs_im_le_norm (z - characterZeroCenter t)).trans hn
  simp only [sub_re, sub_im, characterZeroCenter_re, characterZeroCenter_im] at hre him
  have hz0 : z ≠ 0 := by
    intro he
    rw [he] at him
    simp only [zero_im, zero_sub, abs_neg] at him
    linarith
  have hpos : 0 < z.re := by
    by_contra he
    exact χ.L_ne_zero_negative_small z (by linarith [(abs_le.mp hre).1]) (not_lt.mp he) hz0 hzero
  have hlt : z.re < 1 := by
    by_contra he
    exact χ.L_ne_zero_one_le_re z (not_lt.mp he) hzero
  refine ⟨⟨hpos, hlt, hzero⟩, ?_⟩
  calc
    |z.im| = |(z.im - t) + t| := by congr 1; ring
    _ ≤ |z.im - t| + |t| := abs_add_le _ _
    _ ≤ |t| + 3 := by linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterContourLogGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric

theorem character_contour_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ∃ M : ℝ, 1 ≤ M ∧
      (∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ), ‖χ.L z‖ ≤ M) ∧
      Real.log (3 * M) ≤ B * (1 + |t|) := by
  obtain ⟨C, hC, hbound⟩ := character_L_contour_disk_growth
  let D := max C 1
  let Q := 3 * D * (χ.modulus : ℝ) ^ 4
  let B := |Real.log Q| + 20 + 4 * Real.pi
  have hD : 1 ≤ D := le_max_right _ _
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqpos : 0 < (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro t
  let M := D * (χ.modulus : ℝ) ^ 4 * (9 + |t|) * Real.exp (Real.pi * (|t| + 3))
  have hM : 1 ≤ M := by
    dsimp [M]
    have hpow : 1 ≤ (χ.modulus : ℝ) ^ 4 := one_le_pow₀ hq
    have he : 1 ≤ Real.exp (Real.pi * (|t| + 3)) := Real.one_le_exp (by positivity)
    have hmul : 1 ≤ D * (χ.modulus : ℝ) ^ 4 := one_le_mul_of_one_le_of_one_le hD hpow
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hmul (by linarith [abs_nonneg t])) he
  refine ⟨M, hM, ?_, ?_⟩
  · intro z hz
    apply (hbound χ t z hz).trans
    dsimp [M, D]
    gcongr
    exact le_max_left _ _
  · have hMprod : 3 * M = Q * (9 + |t|) * Real.exp (Real.pi * (|t| + 3)) := by
      dsimp [M, Q]
      ring
    rw [hMprod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hQ.ne' (by positivity), Real.log_exp]
    have hlog : Real.log (9 + |t|) ≤ 8 + |t| := by
      have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 9 + |t|)
      linarith
    have hb : 1 + Real.pi ≤ B := by
      dsimp [B]
      nlinarith [Real.pi_pos, abs_nonneg (Real.log Q)]
    have hc : Real.log Q + 8 + 3 * Real.pi ≤ B := by
      dsimp [B]
      nlinarith [le_abs_self (Real.log Q), Real.pi_pos]
    have hh := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
    nlinarith

end Ostmann

end OAI

end
