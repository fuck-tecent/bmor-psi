import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterResolventBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityCompletedStrip
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityLocalizedPolynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourZeroSet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Mathlib.Analysis.Complex.AbsMax
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedLogDerivativeSeparated.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped BigOperators Topology

theorem completed_logDeriv_difference_bound (χ : PrimitiveComplexCharacter)
    (s w : ℂ) (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hw : w.re = 2) (hshift : ‖w - s‖ ≤ A)
    (hsep : ∀ i : ℕ, δ ≤ ‖s - (actualCharacterZeros χ).zeros i‖) :
    ‖logDeriv χ.completed s - logDeriv χ.completed w‖ ≤
      A * (1 + A / δ) * characterRealZeroSum χ w := by
  have hsne : χ.completed s ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := actualCharacterZeros_complete χ s ((χ.completed_zero_iff s).mp hz)
    have hh := hsep i
    rw [hi, sub_self, norm_zero] at hh
    linarith
  have hwne : χ.completed w ≠ 0 := χ.completed_ne_zero_right w (by linarith)
  have hsum := character_real_zero_summable χ w (by linarith) (by linarith)
  have hbound (n : ℕ) :
      ‖completedZeroPartialFraction χ ((n : ℝ) + 1) s -
        completedZeroPartialFraction χ ((n : ℝ) + 1) w‖ ≤
          A * (1 + A / δ) * characterRealZeroSum χ w := by
    rw [completedZeroPartialFraction_index_sum χ (faithfulCharacterZeroEquiv χ),
      completedZeroPartialFraction_index_sum χ (faithfulCharacterZeroEquiv χ),
      ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ (actualCharacterZeros χ).diskIndices ((n : ℝ) + 1),
          (A * (1 + A / δ)) * ((w - (actualCharacterZeros χ).zeros i)⁻¹).re := by
        apply Finset.sum_le_sum
        intro i _
        exact zero_resolvent_difference_bound s w _ A δ hA hδ (hsep i) hshift (by
          change 1 ≤ w.re - ((actualCharacterZeros χ).zeros i).re
          rw [hw]
          linarith [((actualCharacterZeros χ).in_strip i).2])
      _ ≤ A * (1 + A / δ) * characterRealZeroSum χ w := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum _ (fun i _ => by
          rw [realZeroKernel_complex_sub]
          exact realZeroKernel_nonneg (by linarith [((actualCharacterZeros χ).in_strip i).2]))
  have hlim := (completed_partial_fraction_difference_tendsto χ w s hwne hsne).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterNearZeroSimple.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem actual_character_zero_simple (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hunique : ∀ j : ℕ, (actualCharacterZeros χ).zeros j = (actualCharacterZeros χ).zeros i → j = i) :
    analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1 := by
  let Z := actualCharacterZeros χ
  let z := Z.zeros i
  let T := |z.im|
  have hz : z ∈ criticalZerosUpTo χ T := by
    apply mem_criticalZerosUpTo.mpr
    exact ⟨⟨(Z.in_strip i).1, (Z.in_strip i).2, Z.actual_zero i⟩, le_rfl⟩
  have hf := characterZeroEnumeration_fiber_card χ (faithfulCharacterZeroEquiv χ) T z hz
  change ((Z.heightIndices T).filter (fun j => Z.zeros j = z)).card = analyticOrderNatAt χ.L z at hf
  have hsingle : (Z.heightIndices T).filter (fun j => Z.zeros j = z) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hj
      exact hunique j hj.2
    · intro hj
      subst j
      exact ⟨(Z.mem_heightIndices T i).mpr le_rfl, rfl⟩
  rw [hsingle, Finset.card_singleton] at hf
  exact hf.symm

theorem character_near_zero_simple : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : PrimitiveComplexCharacter) (T : ℝ), 2 ≤ T →
      let H := Real.log χ.modulus + Real.log (T + 2) + 1
      (∀ i : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
          χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
            analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1) ∧
      (∀ i j : ℕ, |((actualCharacterZeros χ).zeros i).im| ≤ T →
        |((actualCharacterZeros χ).zeros j).im| ≤ T →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros i).re →
        1 - c / H ≤ ((actualCharacterZeros χ).zeros j).re → i = j) := by
  obtain ⟨c, hc, hdata⟩ := character_near_zero_unique
  refine ⟨c, hc, ?_⟩
  intro χ T hT
  obtain ⟨hreal, huniq⟩ := hdata χ T hT
  refine ⟨?_, huniq⟩
  intro i hi hnear
  obtain ⟨hsq, him⟩ := hreal i hi hnear
  refine ⟨hsq, him, actual_character_zero_simple χ i ?_⟩
  intro j hj
  apply huniq j i _ hi _ hnear
  · simpa only [hj] using hi
  · simpa only [hj] using hnear

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterRieszZeroSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped Interval

noncomputable def characterRieszZeroTerm (χ : PrimitiveComplexCharacter) (X : ℝ)
    (e : Option ℕ) : ℂ :=
  match e with
  | none => 0
  | some i => -rieszContourWeight X ((actualCharacterZeros χ).zeros i)

theorem character_zero_enumerated_of_re_pos (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 0 < s.re) (hz : χ.L s = 0) :
    ∃ i, (actualCharacterZeros χ).zeros i = s := by
  apply actualCharacterZeros_complete
  refine ⟨hs, ?_, hz⟩
  by_contra hn
  exact χ.L_ne_zero_one_le_re s (not_lt.mp hn) hz

theorem character_riesz_zero_selection (χ : PrimitiveComplexCharacter) (a T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hT : 0 < T)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → χ.L s ≠ 0)
    (hreal : ∀ i : ℕ, a ≤ ((actualCharacterZeros χ).zeros i).re →
      |((actualCharacterZeros χ).zeros i).im| ≤ T →
      χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0 ∧
        analyticOrderNatAt χ.L ((actualCharacterZeros χ).zeros i) = 1)
    (hunique : ∀ i j : ℕ, a ≤ ((actualCharacterZeros χ).zeros i).re →
      a ≤ ((actualCharacterZeros χ).zeros j).re →
      |((actualCharacterZeros χ).zeros i).im| ≤ T →
      |((actualCharacterZeros χ).zeros j).im| ≤ T → i = j) :
    ∃ e : Option ℕ,
      (∀ i : ℕ, e = some i → a < ((actualCharacterZeros χ).zeros i).re ∧
        χ.character ^ 2 = 1 ∧ ((actualCharacterZeros χ).zeros i).im = 0) ∧
      (∀ i : ℕ, a ≤ ((actualCharacterZeros χ).zeros i).re →
        |((actualCharacterZeros χ).zeros i).im| ≤ T → e = some i) ∧
      ∀ X b : ℝ, 0 < X → 1 < b →
        rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
          a b (-T) T = I * (((2 * Real.pi : ℝ) : ℂ) * characterRieszZeroTerm χ X e) := by
  classical
  let Z := actualCharacterZeros χ
  by_cases hex : ∃ i : ℕ, a ≤ (Z.zeros i).re ∧ |(Z.zeros i).im| ≤ T
  · obtain ⟨i, hi, hit⟩ := hex
    obtain ⟨hsq, him, hm⟩ := hreal i hi hit
    change (Z.zeros i).im = 0 at him
    have hai : a < (Z.zeros i).re := by
      apply lt_of_le_of_ne hi
      intro he
      exact hleft (Z.zeros i) he.symm hit (Z.actual_zero i)
    refine ⟨some i, ?_, ?_, ?_⟩
    · intro j hj
      cases Option.some.inj hj
      exact ⟨hai, hsq, him⟩
    · intro j hj hjt
      rw [hunique j i hj hi hjt hit]
    · intro X b hX hb
      have hzeros (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc (-T) T) (hz : χ.L s = 0) :
          s = Z.zeros i := by
        have hab : a ≤ b := ha1.le.trans hb.le
        have hsr : a ≤ s.re := ((uIcc_of_le hab) ▸ hs.1).1
        have hst : |s.im| ≤ T := by
          apply abs_le.mpr
          simpa only [uIcc_of_le (by linarith : -T ≤ T), mem_preimage, mem_Icc] using hs.2
        obtain ⟨j, hj⟩ := character_zero_enumerated_of_re_pos χ s (ha.trans_le hsr) hz
        have hji := hunique j i (by simpa only [hj] using hsr) hi
          (by simpa only [hj] using hst) hit
        change Z.zeros j = s at hj
        simpa only [hji] using hj.symm
      have hr := rieszContour_single_zero_rectangle χ X hX a b (-T) T (Z.zeros i)
        ha hai ((Z.in_strip i).2.trans hb) (by simpa only [him] using neg_neg_of_pos hT)
        (by simpa only [him] using hT) hzeros
      rw [hm] at hr
      simp only [Nat.cast_one, one_mul] at hr
      rw [hr]
      simp only [characterRieszZeroTerm]
      push_cast
      ring
  · refine ⟨none, by simp, ?_, ?_⟩
    · intro i hi hit
      exact (hex ⟨i, hi, hit⟩).elim
    · intro X b hX hb
      have hab : a ≤ b := ha1.le.trans hb.le
      have hzero := rieszContour_rectangle_zero χ X hX a b (-T) T ha hab
      have hn (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc (-T) T) : χ.L s ≠ 0 := by
        intro hz
        have hsr : a ≤ s.re := ((uIcc_of_le hab) ▸ hs.1).1
        have hst : |s.im| ≤ T := by
          apply abs_le.mpr
          simpa only [uIcc_of_le (by linarith : -T ≤ T), mem_preimage, mem_Icc] using hs.2
        obtain ⟨i, hi⟩ := character_zero_enumerated_of_re_pos χ s (ha.trans_le hsr) hz
        change Z.zeros i = s at hi
        exact hex ⟨i, by simpa only [hi] using hsr, by simpa only [hi] using hst⟩
      rw [hzero hn]
      simp [characterRieszZeroTerm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterIndexedRealZero.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def indexedRealZero (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    PrimitiveRealZero where
  modulus := χ.modulus
  positive := χ.positive
  character := (χ.asReal hsq).character
  primitive := (χ.asReal hsq).primitive
  nontrivial := (χ.asReal hsq).nontrivial
  beta := ((actualCharacterZeros χ).zeros i).re
  beta_pos := ((actualCharacterZeros χ).in_strip i).1
  beta_lt_one := ((actualCharacterZeros χ).in_strip i).2
  zero := by
    change (χ.asReal hsq).asComplex.L (((actualCharacterZeros χ).zeros i).re : ℂ) = 0
    rw [χ.asReal_asComplex hsq]
    have he : (((actualCharacterZeros χ).zeros i).re : ℂ) = (actualCharacterZeros χ).zeros i := by
      apply Complex.ext <;> simp [him]
    rw [he]
    exact (actualCharacterZeros χ).actual_zero i

@[simp] theorem indexedRealZero_modulus (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    (indexedRealZero χ i hsq him).modulus = χ.modulus := rfl

@[simp] theorem indexedRealZero_beta (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    (indexedRealZero χ i hsq him).beta = ((actualCharacterZeros χ).zeros i).re := rfl

@[simp] theorem indexedRealZero_character (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0) :
    (indexedRealZero χ i hsq him).asRealCharacter.asComplex = χ := χ.asReal_asComplex hsq

theorem indexedRealZero_canonical (χ : PrimitiveComplexCharacter) (i : ℕ)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0)
    (q : ℕ) (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q)
    (hnear : 1 - actualPageConstant / Real.log (4 * (q : ℝ)) ≤
      ((actualCharacterZeros χ).zeros i).re) :
    actualLocalZero q = some (indexedRealZero χ i hsq him) :=
  actualLocalZero_complete q hq _ hdvd hnear

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareGaussian.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

noncomputable def densitySquareGaussian (χ : PrimitiveComplexCharacter) (s w : ℂ) : ℂ :=
  densityCompletedSquare χ (s + w) * Complex.exp (w ^ 2)

 theorem densitySquareGaussian_analytic (χ : PrimitiveComplexCharacter) (s w : ℂ) :
    AnalyticAt ℂ (densitySquareGaussian χ s) w := by
  exact ((densityCompletedSquare_analytic χ (s + w)).comp
    (analyticAt_const.add analyticAt_id)).mul ((analyticAt_id.pow 2).cexp)

 theorem densitySquareGaussian_reflection (χ : PrimitiveComplexCharacter) (s w : ℂ) :
    densitySquareGaussian χ s (-w) =
      (@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
        densitySquareGaussian χ.inverse (1 - s) w := by
  rw [densitySquareGaussian, densityCompletedSquare_reflection]
  simp only [neg_sq, densitySquareGaussian]
  rw [show 1 - (s + -w) = (1 - s) + w by ring]
  ring

 theorem densitySquareGaussian_rectangle (χ : PrimitiveComplexCharacter) (s : ℂ)
    (a b T : ℝ) (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectangleBoundaryIntegral (fun w => densitySquareGaussian χ s w / w) a b (-T) T =
      (2 * (Real.pi : ℂ) * I) * densityCompletedSquare χ s := by
  have h := rectangle_analytic_pole (densitySquareGaussian χ s) a b (-T) T ha hb
    (by linarith) hT (fun w _ => densitySquareGaussian_analytic χ s w)
  simpa only [densitySquareGaussian, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    Complex.exp_zero, mul_one] using h

 theorem densitySquareGaussian_normalized (χ : PrimitiveComplexCharacter) (s w : ℂ)
    (hs : 0 < s.re) (hsw : 0 < (s + w).re) :
    densitySquareGaussian χ s w / densitySquareNormalizer χ s =
      densityCompletedSquareWeight χ s w * χ.L (s + w) ^ 2 := by
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hp : (χ.modulus : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  have hg : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    intro he
    exact χ.gammaInverse_ne_zero s hs
      (by simp only [PrimitiveComplexCharacter.gammaInverse, he, inv_zero])
  rw [densitySquareGaussian, densityCompletedSquare_eq χ (s + w) hsw,
    Complex.cpow_add _ _ hq]
  unfold densitySquareNormalizer densityCompletedSquareWeight
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityGaussianEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter MeasureTheory
open scoped Topology

noncomputable def densityGaussianEnvelope (u : ℝ) : ℝ := (1 + u ^ 2) * Real.exp (-(u ^ 2))

 theorem densityGaussianEnvelope_nonneg (u : ℝ) : 0 ≤ densityGaussianEnvelope u := by
  unfold densityGaussianEnvelope
  positivity

 theorem densityGaussianEnvelope_integrable : Integrable densityGaussianEnvelope := by
  have h0 := integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)
    (s := (2 : ℝ)) (by norm_num)
  convert h0.add h2 using 1
  funext u
  simp only [densityGaussianEnvelope, Real.rpow_two, neg_mul, one_mul, add_mul, Pi.add_apply]

 theorem densityGaussianEnvelope_tendsto :
    Tendsto densityGaussianEnvelope atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hp
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hp
  convert h0.add h1 using 1
  · funext u
    simp only [densityGaussianEnvelope, Function.comp_apply, pow_one, add_mul, one_mul]
  · norm_num

 theorem densitySquareGaussian_band_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) : ∃ K : ℝ, 0 < K ∧ ∀ x u : ℝ, |x| ≤ 1 →
      ‖densitySquareGaussian χ s ((x : ℂ) + u * I)‖ ≤ K * densityGaussianEnvelope u := by
  obtain ⟨C, hC, hb⟩ := density_completed_square_strip_bound
  let a := |s.im| + 2
  let K := C * ((χ.modulus : ℝ) + 1) ^ 6 * 2 * a ^ 2 * Real.exp 1
  have ha : 2 ≤ a := by dsimp [a]; linarith [abs_nonneg s.im]
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro x u hx
  have hz : -(1 / 2 : ℝ) ≤ (s + ((x : ℂ) + u * I)).re ∧
      (s + ((x : ℂ) + u * I)).re ≤ 3 / 2 := by
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
      zero_mul, sub_self, add_zero, hs]
    exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have hi : |(s + ((x : ℂ) + u * I)).im| + 2 ≤ a + |u| := by
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_one,
      zero_mul, add_zero, zero_add]
    dsimp [a]
    linarith [abs_add_le s.im u]
  have hpoly : (|(s + ((x : ℂ) + u * I)).im| + 2) ^ 2 ≤ 2 * a ^ 2 * (1 + u ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ |(s + ((x : ℂ) + u * I)).im| + 2) hi 2
    have haa : 1 ≤ a ^ 2 := by nlinarith
    have h2 := mul_nonneg (sub_nonneg.mpr haa) (sq_nonneg u)
    nlinarith [sq_nonneg (a - |u|), sq_abs u]
  have hexp : ‖Complex.exp (((x : ℂ) + u * I) ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(u ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hxx : x ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
    have hre : (((x : ℂ) + u * I) ^ 2).re = x ^ 2 - u ^ 2 := by
      simp [pow_two, mul_re, mul_im]
    rw [hre]
    linarith
  rw [densitySquareGaussian, norm_mul]
  calc
    _ ≤ (C * ((χ.modulus : ℝ) + 1) ^ 6 * (|(s + ((x : ℂ) + u * I)).im| + 2) ^ 2) *
        (Real.exp 1 * Real.exp (-(u ^ 2))) :=
      mul_le_mul (hb χ _ hz.1 hz.2) hexp (norm_nonneg _) (by positivity)
    _ ≤ (C * ((χ.modulus : ℝ) + 1) ^ 6 * (2 * a ^ 2 * (1 + u ^ 2))) *
        (Real.exp 1 * Real.exp (-(u ^ 2))) := by gcongr
    _ = K * densityGaussianEnvelope u := by dsimp [K, densityGaussianEnvelope]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareContour.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable def densitySquareContour (χ : PrimitiveComplexCharacter) (s w : ℂ) : ℂ :=
  densitySquareGaussian χ s w / w

 theorem densitySquareContour_bound (χ : PrimitiveComplexCharacter) (s : ℂ) (K : ℝ)
    (hK : ∀ x u : ℝ, |x| ≤ 1 →
      ‖densitySquareGaussian χ s ((x : ℂ) + u * I)‖ ≤ K * densityGaussianEnvelope u)
    (x u : ℝ) (hx : |x| ≤ 1) (hn : 1 ≤ ‖(x : ℂ) + u * I‖) :
    ‖densitySquareContour χ s ((x : ℂ) + u * I)‖ ≤ K * densityGaussianEnvelope u := by
  rw [densitySquareContour, norm_div]
  exact (div_le_self (norm_nonneg _) hn).trans (hK x u hx)

 theorem densitySquareContour_vertical_integrable (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (x : ℝ) (hx : |x| = 1) :
    Integrable (fun u : ℝ => densitySquareContour χ s ((x : ℂ) + u * I)) := by
  obtain ⟨K, _, hK⟩ := densitySquareGaussian_band_bound χ s hs
  have hcont : Continuous (fun u : ℝ => densitySquareContour χ s ((x : ℂ) + u * I)) := by
    have hF : Continuous (densitySquareGaussian χ s) :=
      continuous_iff_continuousAt.mpr (fun w => (densitySquareGaussian_analytic χ s w).continuousAt)
    apply (hF.comp (by fun_prop)).div (by fun_prop)
    intro u he
    have hr := congrArg Complex.re he
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
      zero_mul, sub_self, add_zero, zero_re] at hr
    simp [hr] at hx
  apply (densityGaussianEnvelope_integrable.const_mul K).mono' hcont.aestronglyMeasurable
  filter_upwards with u
  apply densitySquareContour_bound χ s K hK x u hx.le
  have hn := Complex.abs_re_le_norm ((x : ℂ) + u * I)
  simpa only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
    zero_mul, sub_self, add_zero, hx] using hn

 theorem densitySquareContour_horizontal_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (K : ℝ) (hK : ∀ x u : ℝ, |x| ≤ 1 →
      ‖densitySquareGaussian χ s ((x : ℂ) + u * I)‖ ≤ K * densityGaussianEnvelope u)
    (u : ℝ) (hu : 1 ≤ |u|) :
    ‖∫ x in (-1 : ℝ)..1, densitySquareContour χ s ((x : ℂ) + u * I)‖ ≤
      2 * K * densityGaussianEnvelope u := by
  have hb : ∀ x ∈ Ι (-1 : ℝ) 1,
      ‖densitySquareContour χ s ((x : ℂ) + u * I)‖ ≤ K * densityGaussianEnvelope u := by
    intro x hx
    have hxm : -1 ≤ x ∧ x ≤ 1 := by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      exact ⟨hx.1.le, hx.2⟩
    apply densitySquareContour_bound χ s K hK x u (abs_le.mpr hxm)
    have hn := Complex.abs_im_le_norm ((x : ℂ) + u * I)
    have he : (((x : ℂ) + u * I).im) = u := by simp
    rw [he] at hn
    exact hu.trans hn
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  norm_num at h
  convert h using 1
  ring

 theorem densitySquareContour_horizontal_tendsto (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    Tendsto (fun u : ℝ => ∫ x in (-1 : ℝ)..1,
      densitySquareContour χ s ((x : ℂ) + u * I)) atTop (𝓝 0) ∧
    Tendsto (fun u : ℝ => ∫ x in (-1 : ℝ)..1,
      densitySquareContour χ s ((x : ℂ) + (-u) * I)) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := densitySquareGaussian_band_bound χ s hs
  have he : Tendsto (fun u => 2 * K * densityGaussianEnvelope u) atTop (𝓝 0) := by
    simpa only [mul_zero] using densityGaussianEnvelope_tendsto.const_mul (2 * K)
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ he
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact densitySquareContour_horizontal_bound χ s K hK u (by simpa [abs_of_pos (by linarith : 0 < u)])
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ he
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have h := densitySquareContour_horizontal_bound χ s K hK (-u)
      (by simpa [abs_of_pos (by linarith : 0 < u)])
    simpa only [densityGaussianEnvelope, neg_sq, Complex.ofReal_neg] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareEquation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter MeasureTheory
open scoped Topology Interval

 theorem densitySquareContour_limit (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    I * (∫ u : ℝ, densitySquareContour χ s (1 + u * I)) -
      I * (∫ u : ℝ, densitySquareContour χ s (-1 + u * I)) =
      (2 * (Real.pi : ℂ) * I) * densityCompletedSquare χ s := by
  obtain ⟨htop, hbot⟩ := densitySquareContour_horizontal_tendsto χ s hs
  have hr := intervalIntegral_tendsto_integral
    (densitySquareContour_vertical_integrable χ s hs 1 (by norm_num))
    tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral
    (densitySquareContour_vertical_integrable χ s hs (-1) (by norm_num))
    tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
  have hlim' : Tendsto (fun T : ℝ =>
      rectangleBoundaryIntegral (densitySquareContour χ s) (-1) 1 (-T) T) atTop
      (𝓝 (I * (∫ u : ℝ, densitySquareContour χ s (1 + u * I)) -
        I * (∫ u : ℝ, densitySquareContour χ s (-1 + u * I)))) := by
    simpa [rectangleBoundaryIntegral] using hlim
  apply tendsto_nhds_unique hlim'
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (densitySquareGaussian_rectangle χ s (-1) 1 T (by norm_num) (by norm_num)
    (by linarith)).symm

 theorem densitySquareContour_left_reflection (χ : PrimitiveComplexCharacter) (s : ℂ) :
    (∫ u : ℝ, densitySquareContour χ s (-1 + u * I)) =
      -(@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
        ∫ u : ℝ, densitySquareContour χ.inverse (1 - s) (1 + u * I) := by
  have he (u : ℝ) : densitySquareContour χ s (-1 + (-u) * I) =
      -(@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
        densitySquareContour χ.inverse (1 - s) (1 + u * I) := by
    have hw : (-1 : ℂ) + (-u) * I = -(1 + (u : ℂ) * I) := by ring
    rw [densitySquareContour, hw, densitySquareGaussian_reflection, densitySquareContour, div_neg]
    ring
  calc
    _ = ∫ u : ℝ, densitySquareContour χ s (-1 + (-u) * I) := by
      symm
      simpa only [Complex.ofReal_neg] using
        integral_neg_eq_self (fun u : ℝ => densitySquareContour χ s (-1 + u * I)) volume
    _ = _ := by simp_rw [he]; rw [integral_const_mul]

noncomputable def densitySquareIntegral (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, densitySquareContour χ s (1 + u * I)

 theorem densityCompletedSquare_equation (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    densityCompletedSquare χ s = densitySquareIntegral χ s +
      (@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
        densitySquareIntegral χ.inverse (1 - s) := by
  have h := densitySquareContour_limit χ s hs
  rw [densitySquareContour_left_reflection] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (2 * (Real.pi : ℂ)) * densityCompletedSquare χ s =
      (∫ u : ℝ, densitySquareContour χ s (1 + u * I)) +
      (@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
        ∫ u : ℝ, densitySquareContour χ.inverse (1 - s) (1 + u * I) := by
    apply mul_left_cancel₀ (show (I : ℂ) ≠ 0 from I_ne_zero)
    calc
      _ = (2 * (Real.pi : ℂ) * I) * densityCompletedSquare χ s := by ring
      _ = _ := h.symm.trans (by ring)
  unfold densitySquareIntegral
  field_simp
  simp_rw [mul_comm I]
  linear_combination he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityNormalizedEquation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped ComplexConjugate

noncomputable def densitySmoothedSquare (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  densitySquareIntegral χ s / densitySquareNormalizer χ s

noncomputable def densitySquareRootFactor (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  (@DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character) ^ 2 *
    densitySquareNormalizer χ.inverse (1 - s) / densitySquareNormalizer χ s

 theorem density_critical_reflection (s : ℂ) (hs : s.re = 1 / 2) : 1 - s = conj s := by
  apply Complex.ext <;> simp [hs]
  ring

 theorem densitySquareNormalizer_reflected_norm (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    ‖densitySquareNormalizer χ.inverse (1 - s)‖ = ‖densitySquareNormalizer χ s‖ := by
  have hq : (0 : ℝ) < χ.modulus := by exact_mod_cast χ.positive
  rw [density_critical_reflection s hs]
  unfold densitySquareNormalizer
  rw [χ.gammaFactor_inverse_conj]
  simp only [norm_mul, norm_pow, norm_conj, PrimitiveComplexCharacter.inverse_modulus]
  congr 1
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq,
    Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.conj_re]

 theorem densitySquareRootFactor_norm (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) : ‖densitySquareRootFactor χ s‖ = 1 := by
  rw [densitySquareRootFactor, norm_div, norm_mul, norm_pow, χ.rootNumber_norm_eq_one,
    one_pow, one_mul, densitySquareNormalizer_reflected_norm χ s hs]
  exact div_self (norm_ne_zero_iff.mpr (densitySquareNormalizer_ne_zero χ s (by linarith)))

 theorem density_L_square_equation (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    χ.L s ^ 2 = densitySmoothedSquare χ s +
      densitySquareRootFactor χ s * densitySmoothedSquare χ.inverse (1 - s) := by
  have hp : 0 < s.re := by linarith
  have hi : 0 < (1 - s).re := by simp; linarith
  have hn := densitySquareNormalizer_ne_zero χ s hp
  have hni := densitySquareNormalizer_ne_zero χ.inverse (1 - s) hi
  have he := congrArg (fun z : ℂ => z / densitySquareNormalizer χ s)
    (densityCompletedSquare_equation χ s hs)
  rw [densityCompletedSquare_div χ s hp] at he
  rw [he]
  unfold densitySmoothedSquare densitySquareRootFactor
  field_simp

 theorem density_L_fourth_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    ‖χ.L s‖ ^ 4 ≤ 2 * ‖densitySmoothedSquare χ s‖ ^ 2 +
      2 * ‖densitySmoothedSquare χ.inverse (1 - s)‖ ^ 2 := by
  have he := norm_add_le (densitySmoothedSquare χ s)
    (densitySquareRootFactor χ s * densitySmoothedSquare χ.inverse (1 - s))
  rw [← density_L_square_equation χ s hs, norm_pow, norm_mul,
    densitySquareRootFactor_norm χ s hs, one_mul] at he
  have hh := pow_le_pow_left₀ (sq_nonneg ‖χ.L s‖) he 2
  nlinarith [sq_nonneg (‖densitySmoothedSquare χ s‖ -
    ‖densitySmoothedSquare χ.inverse (1 - s)‖)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySmoothedKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

noncomputable def densitySquareKernel (χ : PrimitiveComplexCharacter) (s w : ℂ) : ℂ :=
  densityCompletedSquareWeight χ s w / w

set_option maxHeartbeats 1600000 in
theorem densitySmoothedSquare_integral (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    densitySmoothedSquare χ s = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ u : ℝ, densitySquareKernel χ s (1 + u * I) * χ.L (s + (1 + u * I)) ^ 2 := by
  unfold densitySmoothedSquare densitySquareIntegral
  rw [mul_div_assoc, ← integral_div]
  refine congrArg (fun t : ℂ => (2 * (Real.pi : ℂ))⁻¹ * t) ?_
  apply integral_congr_ae
  filter_upwards with u
  have hp : 0 < s.re := by linarith
  have hu : 0 < (s + (1 + (u : ℂ) * I)).re := by norm_num [hs]
  calc
    _ = (densitySquareGaussian χ s (1 + u * I) / densitySquareNormalizer χ s) /
        (1 + u * I) := by unfold densitySquareContour; ring
    _ = _ := by rw [densitySquareGaussian_normalized χ s _ hp hu]; unfold densitySquareKernel; ring

 theorem densitySquareKernel_line_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (u : ℝ) :
    ‖densitySquareKernel χ s (1 + u * I)‖ ≤
      (Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
        ((χ.modulus : ℝ) * (|s.im| + 2))) * Real.exp (-(u ^ 2) / 2) := by
  have hn : 1 ≤ ‖(1 : ℂ) + u * I‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + u * I)
  rw [densitySquareKernel, norm_div]
  apply (div_le_self (norm_nonneg _) hn).trans
  have h := densityCompletedSquareWeight_bound χ s (1 + u * I) hs
    (by norm_num) (by norm_num)
  simpa using h

set_option maxHeartbeats 1600000 in
theorem densitySquareKernel_line_continuous (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) : Continuous (fun u : ℝ => densitySquareKernel χ s (1 + u * I)) := by
  let vertical (u : ℝ) : ℂ := 1 + (u : ℂ) * I
  have hline : Continuous vertical :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hΓ : Continuous (fun u : ℝ =>
      DirichletCharacter.gammaFactor χ.character (s + vertical u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hpos : 0 < (s + vertical u).re := by norm_num [vertical, hs]
    have hshift : ContinuousAt (fun z : ℝ => s + vertical z) u :=
      (continuous_const.add hline).continuousAt
    exact ContinuousAt.comp (f := fun z : ℝ => s + vertical z)
      (χ.gammaFactor_differentiableAt_pos (s + vertical u) hpos).continuousAt hshift
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hpower : Continuous (fun u : ℝ => (χ.modulus : ℂ) ^ vertical u) :=
    (differentiable_id.const_cpow (Or.inl hq)).continuous.comp hline
  have hgamma : Continuous (fun u : ℝ =>
      (DirichletCharacter.gammaFactor χ.character (s + vertical u) /
        DirichletCharacter.gammaFactor χ.character s) ^ 2) :=
    (hΓ.div_const _).pow 2
  have hexp : Continuous (fun u : ℝ => Complex.exp (vertical u ^ 2)) :=
    Complex.continuous_exp.comp (hline.pow 2)
  have hnonzero (u : ℝ) : vertical u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [vertical] at hre
  exact ((hpower.mul hgamma).mul hexp).div hline hnonzero


end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityKernelStrip.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem densitySquareKernel_analytic (χ : PrimitiveComplexCharacter) (s w : ℂ)
    (hs : s.re = 1 / 2) (hw : 0 < w.re) :
    AnalyticAt ℂ (densitySquareKernel χ s) w := by
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hpos : 0 < (s + w).re := by simp only [add_re]; linarith
  have hΓ : AnalyticAt ℂ (DirichletCharacter.gammaFactor χ.character) (s + w) := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds (show (s + w) ∈ {w : ℂ | 0 < w.re} from hpos)] with z hz
    change 0 < z.re at hz
    exact χ.gammaFactor_differentiableAt_pos z hz
  have hd : AnalyticAt ℂ (fun z => DirichletCharacter.gammaFactor χ.character (s + z)) w :=
    hΓ.comp (analyticAt_const.add analyticAt_id)
  have hgn : DirichletCharacter.gammaFactor χ.character s ≠ 0 := by
    intro he
    exact χ.gammaInverse_ne_zero s (by linarith)
      (by simp only [PrimitiveComplexCharacter.gammaInverse, he, inv_zero])
  have hwn : w ≠ 0 := by intro h; simp [h] at hw
  exact ((((differentiable_id.const_cpow (Or.inl hq)).analyticAt w).mul
    ((hd.div analyticAt_const hgn).pow 2)).mul ((analyticAt_id.pow 2).cexp)).div analyticAt_id hwn

 theorem densitySquareKernel_strip_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (c x u : ℝ) (hc : 0 < c) (hcx : c ≤ x) (hx : x ≤ 1) :
    ‖densitySquareKernel χ s ((x : ℂ) + u * I)‖ ≤
      (Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
        ((χ.modulus : ℝ) * (|s.im| + 2)) / c) * Real.exp (-(u ^ 2) / 2) := by
  let B := (χ.modulus : ℝ) * (|s.im| + 2)
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [abs_nonneg s.im]
  have hw0 : 0 ≤ (((x : ℂ) + u * I).re) := by simp; linarith
  have hw2 : (((x : ℂ) + u * I).re) ≤ 2 := by simp; linarith
  have hb := densityCompletedSquareWeight_bound χ s ((x : ℂ) + u * I) hs hw0 hw2
  have he : ((x : ℂ) + u * I).re = x := by simp
  have hi : ((x : ℂ) + u * I).im = u := by simp
  rw [he, hi] at hb
  have hp : B ^ x ≤ B :=
    (Real.rpow_le_rpow_of_exponent_le hB hx).trans_eq (Real.rpow_one B)
  have hcn : c ≤ ‖(x : ℂ) + u * I‖ := by
    exact hcx.trans (by simpa only [he] using Complex.re_le_norm ((x : ℂ) + u * I))
  rw [densitySquareKernel, norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) hc hcn).trans
  apply (div_le_div_of_nonneg_right hb hc.le).trans
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (Real.exp_nonneg (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
      2 * (59 + |Real.eulerMascheroniConstant|) ^ 2))) (Real.exp_nonneg (-(u ^ 2) / 2))
  have hd := div_le_div_of_nonneg_right h hc.le
  convert hd using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroQuotientBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem characterZeroPolynomial_norm_le (χ : PrimitiveComplexCharacter) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (_hr : 0 ≤ r) (hS : ∀ w ∈ S, ‖z - w‖ ≤ r) :
    ‖characterZeroPolynomial χ S z‖ ≤ r ^ (∑ w ∈ S, analyticOrderNatAt χ.L w) := by
  simp only [characterZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hS w hw) _)

theorem characterZeroPolynomial_norm_ge (χ : PrimitiveComplexCharacter) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hS : ∀ w ∈ S, r ≤ ‖z - w‖) :
    r ^ (∑ w ∈ S, analyticOrderNatAt χ.L w) ≤ ‖characterZeroPolynomial χ S z‖ := by
  simp only [characterZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hr _)
    (fun w hw => pow_le_pow_left₀ hr (hS w hw) _)

theorem character_contour_quotient_exists (χ : PrimitiveComplexCharacter) (t : ℝ) :
    ∃ g : ℂ → ℂ, (∀ s, AnalyticAt ℂ g s) ∧
      (∀ s, χ.L s = characterZeroPolynomial χ (characterContourZeros χ t) s * g s) ∧
      (∀ s ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ), g s ≠ 0) := by
  obtain ⟨g, hg, he, hne⟩ := character_remove_finite_zeros χ (characterContourZeros χ t)
  refine ⟨g, hg, he, ?_⟩
  intro s hs
  by_cases hz : s ∈ characterContourZeros χ t
  · exact hne s hz
  · intro hh
    have hf : χ.L s = 0 := by rw [he, hh, mul_zero]
    exact hz ((mem_characterContourZeros χ t s).mpr ⟨hs, hf⟩)


theorem character_contour_quotient_bound (χ : PrimitiveComplexCharacter) (t M : ℝ)
    (_hM : 0 ≤ M)
    (hbound : ∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ), ‖χ.L z‖ ≤ M)
    (g : ℂ → ℂ) (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ s, χ.L s = characterZeroPolynomial χ (characterContourZeros χ t) s * g s) :
    ∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ),
      ‖g z‖ ≤ M * 8 ^ (∑ w ∈ characterContourZeros χ t, analyticOrderNatAt χ.L w) := by
  let N := ∑ w ∈ characterContourZeros χ t, analyticOrderNatAt χ.L w
  have hb : ∀ z ∈ sphere (characterZeroCenter t) (11 / 4 : ℝ), ‖g z‖ ≤ M * 8 ^ N := by
    intro z hz
    have hdist : ‖z - characterZeroCenter t‖ = 11 / 4 := by
      simpa only [mem_sphere, dist_eq_norm] using hz
    have hlower : (1 / 8 : ℝ) ^ N ≤ ‖characterZeroPolynomial χ (characterContourZeros χ t) z‖ := by
      apply characterZeroPolynomial_norm_ge χ _ z (1 / 8) (by norm_num)
      intro w hw
      have hw' := ((mem_characterContourZeros χ t w).mp hw).1
      have hdw : ‖w - characterZeroCenter t‖ ≤ 21 / 8 := by
        simpa only [mem_closedBall, dist_eq_norm] using hw'
      have hh := norm_sub_le (z - w) (characterZeroCenter t - w)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (characterZeroCenter t)] at hh
      linarith
    have hnorm := hbound z (sphere_subset_closedBall hz)
    rw [he z, norm_mul] at hnorm
    have hprod : (1 / 8 : ℝ) ^ N * ‖g z‖ ≤ M :=
      (mul_le_mul_of_nonneg_right hlower (norm_nonneg _)).trans hnorm
    have hh := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 8) N)).mpr (by simpa only [mul_comm] using hprod)
    simpa only [one_div, inv_pow, div_inv_eq_mul] using hh
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (characterZeroCenter t) (11 / 4)) isBounded_ball (f := g)
  · exact DiffContOnCl.mk_ball (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
      (fun w _ => (hg w).continuousAt.continuousWithinAt)
  · rw [frontier_ball (characterZeroCenter t) (by norm_num : (11 / 4 : ℝ) ≠ 0)]
    exact hb
  · rwa [closure_ball (characterZeroCenter t) (by norm_num : (11 / 4 : ℝ) ≠ 0)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroQuotientLog.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem character_contour_quotient_log_bound (χ : PrimitiveComplexCharacter) (t M : ℝ)
    (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ), ‖χ.L z‖ ≤ M)
    (g : ℂ → ℂ) (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ s, χ.L s = characterZeroPolynomial χ (characterContourZeros χ t) s * g s)
    (hne : ∀ s ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ), g s ≠ 0) :
    ∀ z ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ),
      Real.log ‖g z‖ - Real.log ‖g (characterZeroCenter t)‖ ≤
        Real.log (3 * M) +
          (∑ w ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L w : ℝ)) * Real.log 21 := by
  let N := ∑ w ∈ characterContourZeros χ t, analyticOrderNatAt χ.L w
  have hc : characterZeroCenter t ∈ closedBall (characterZeroCenter t) (21 / 8 : ℝ) :=
    mem_closedBall_self (by norm_num)
  have hgc : 0 < ‖g (characterZeroCenter t)‖ := norm_pos_iff.mpr (hne _ hc)
  have hp : ‖characterZeroPolynomial χ (characterContourZeros χ t) (characterZeroCenter t)‖ ≤
      (21 / 8 : ℝ) ^ N := by
    apply characterZeroPolynomial_norm_le χ _ _ _ (by norm_num)
    intro w hw
    rw [norm_sub_rev]
    exact (mem_closedBall_iff_norm.mp ((mem_characterContourZeros χ t w).mp hw).1)
  have hlo : (1 / 3 : ℝ) ≤ (21 / 8 : ℝ) ^ N * ‖g (characterZeroCenter t)‖ := by
    have hh := χ.L_lower_re_two (characterZeroCenter t) (characterZeroCenter_re t)
    rw [he, norm_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hpow : (8 : ℝ) ^ N * (21 / 8 : ℝ) ^ N = 21 ^ N := by
    rw [← mul_pow]
    norm_num
  have hm : M * 8 ^ N ≤ 3 * M * 21 ^ N * ‖g (characterZeroCenter t)‖ := by
    calc
      _ = (3 * M * 8 ^ N) * (1 / 3) := by ring
      _ ≤ (3 * M * 8 ^ N) * ((21 / 8) ^ N * ‖g (characterZeroCenter t)‖) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      _ = 3 * M * (8 ^ N * (21 / 8) ^ N) * ‖g (characterZeroCenter t)‖ := by ring
      _ = _ := by rw [hpow]
  intro z hz
  have hzouter : z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num) hz
  have hupper := character_contour_quotient_bound χ t M (by linarith) hbound g hg he z hzouter
  have hratio : ‖g z‖ / ‖g (characterZeroCenter t)‖ ≤ 3 * M * 21 ^ N :=
    (div_le_iff₀ hgc).mpr (hupper.trans hm)
  have hnz : 0 < ‖g z‖ := norm_pos_iff.mpr (hne z hz)
  rw [← Real.log_div hnz.ne' hgc.ne']
  apply (Real.log_le_log (div_pos hnz hgc) hratio).trans_eq
  rw [Real.log_mul (by positivity : 3 * M ≠ 0) (by positivity : (21 : ℝ) ^ N ≠ 0),
    Real.log_pow]
  simp only [N, Nat.cast_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GaussianContourShift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter MeasureTheory Set
open scoped Topology Interval

 theorem gaussian_strip_vertical_eq (f : ℂ → ℂ) (a b K : ℝ) (hab : a ≤ b)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → AnalyticAt ℂ f z)
    (hb : ∀ x ∈ Icc a b, ∀ u : ℝ, ‖f ((x : ℂ) + u * I)‖ ≤ K * Real.exp (-(u ^ 2) / 2)) :
    (∫ u : ℝ, f ((a : ℂ) + u * I)) = ∫ u : ℝ, f ((b : ℂ) + u * I) := by
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / 2)
  have hg : Integrable g := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    funext u
    dsimp [g]
    congr 1
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hp : Tendsto (fun u : ℝ => u ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num)
    simpa only [g, Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hp
  have hv (x : ℝ) (hx : x ∈ Icc a b) : Integrable (fun u : ℝ => f ((x : ℂ) + u * I)) := by
    have hc : Continuous (fun u : ℝ => f ((x : ℂ) + u * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      exact (hf _ (by simpa using hx.1) (by simpa using hx.2)).continuousAt.comp (by fun_prop)
    apply (hg.const_mul K).mono' hc.aestronglyMeasurable
    filter_upwards with u
    exact hb x hx u
  have hh (u : ℝ) : ‖∫ x in a..b, f ((x : ℂ) + u * I)‖ ≤
      (K * |b - a|) * g u := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x (hx : x ∈ Ι a b) => hb x
        (by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩) u)
    convert h using 1
    ring
  have htop : Tendsto (fun u : ℝ => ∫ x in a..b, f ((x : ℂ) + u * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hh (by simpa using hlim.const_mul (K * |b - a|))
  have hbot : Tendsto (fun u : ℝ => ∫ x in a..b, f ((x : ℂ) + (-u) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hlim.const_mul (K * |b - a|))
    intro u
    simpa only [g, neg_sq, Complex.ofReal_neg] using hh (-u)
  have hr := intervalIntegral_tendsto_integral (hv b ⟨hab, le_rfl⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral (hv a ⟨le_rfl, hab⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have hbd : Tendsto (fun T : ℝ => rectangleBoundaryIntegral f a b (-T) T) atTop
      (𝓝 (I * (∫ u : ℝ, f ((b : ℂ) + u * I)) - I * ∫ u : ℝ, f ((a : ℂ) + u * I))) := by
    simpa [rectangleBoundaryIntegral] using ((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
  have hz : ∀ T : ℝ, rectangleBoundaryIntegral f a b (-T) T = 0 := by
    intro T
    apply rectangleBoundaryIntegral_eq_zero
    intro z hz
    have hre : z.re ∈ Icc a b := by simpa only [uIcc_of_le hab, mem_preimage] using hz.1
    exact hf z hre.1 hre.2
  have he : I * (∫ u : ℝ, f ((b : ℂ) + u * I)) - I * (∫ u : ℝ, f ((a : ℂ) + u * I)) = 0 :=
    tendsto_nhds_unique hbd (tendsto_const_nhds.congr (fun T => (hz T).symm))
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp he)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFiniteContourShift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators

noncomputable def densityFiniteMellin (S : Finset ℕ) (a : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ n ∈ S, a n / (n : ℂ) ^ w

 theorem densityFiniteMellin_analytic (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 1 ≤ n) (w : ℂ) : AnalyticAt ℂ (densityFiniteMellin S a) w := by
  apply Finset.analyticAt_fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by have := hS n hn; omega : n ≠ 0)
  exact analyticAt_const.div ((differentiable_id.const_cpow (Or.inl hn0)).analyticAt w)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))

 theorem densityFiniteMellin_norm (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 1 ≤ n) (w : ℂ) (hw : 0 ≤ w.re) :
    ‖densityFiniteMellin S a w‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_div, norm_natCast_cpow_of_pos (lt_of_lt_of_le Nat.zero_lt_one (hS n hn))]
  apply div_le_self (norm_nonneg _)
  exact Real.one_le_rpow (by exact_mod_cast hS n hn) hw

noncomputable def densityFiniteKernel (χ : PrimitiveComplexCharacter) (s : ℂ)
    (S : Finset ℕ) (a : ℕ → ℂ) (w : ℂ) : ℂ :=
  densitySquareKernel χ s w * densityFiniteMellin S a w

 theorem densityFiniteKernel_shift (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (S : Finset ℕ) (a : ℕ → ℂ) (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ u : ℝ, densityFiniteKernel χ s S a ((c : ℂ) + u * I)) =
      ∫ u : ℝ, densityFiniteKernel χ s S a (1 + u * I) := by
  let K := Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
    2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
    ((χ.modulus : ℝ) * (|s.im| + 2)) / c
  apply gaussian_strip_vertical_eq (densityFiniteKernel χ s S a) c 1
    (K * ∑ n ∈ S, ‖a n‖) hc1
  · intro w hw hw1
    exact (densitySquareKernel_analytic χ s w hs (hc.trans_le hw)).mul
      (densityFiniteMellin_analytic S a hS w)
  · intro x hx u
    have hk := densitySquareKernel_strip_bound χ s hs c x u hc hx.1 hx.2
    have hm := densityFiniteMellin_norm S a hS ((x : ℂ) + u * I) (by simp; linarith [hx.1])
    rw [densityFiniteKernel, norm_mul]
    have h := mul_le_mul hk hm (norm_nonneg _) (by positivity)
    convert h using 1
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityWeightedCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory

 theorem density_weighted_cauchy (g p : ℝ → ℝ)
    (hg : Integrable g) (hgp : Integrable (fun u => g u * p u))
    (hgpp : Integrable (fun u => g u * (p u) ^ 2))
    (hg0 : ∀ u, 0 ≤ g u) (hpos : 0 < ∫ u, g u) :
    (∫ u, g u * p u) ^ 2 ≤ (∫ u, g u) * ∫ u, g u * (p u) ^ 2 := by
  let A := ∫ u, g u
  let B := ∫ u, g u * p u
  let D := ∫ u, g u * (p u) ^ 2
  let t := B / A
  have hA : 0 < A := hpos
  have htA : t * A = B := div_mul_cancel₀ B hA.ne'
  have he : (∫ u, g u * (p u - t) ^ 2) = D - 2 * t * B + t ^ 2 * A := by
    have hf : (fun u => g u * (p u - t) ^ 2) =
        (fun u => (g u * (p u) ^ 2 - (2 * t) * (g u * p u)) + t ^ 2 * g u) := by
      funext u
      ring
    rw [hf]
    have hadd := integral_add (hgpp.sub (hgp.const_mul (2 * t))) (hg.const_mul (t ^ 2))
    have hsub := integral_sub hgpp (hgp.const_mul (2 * t))
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_const_mul, integral_const_mul]
  have hn : 0 ≤ D - 2 * t * B + t ^ 2 * A := by
    rw [← he]
    exact integral_nonneg (fun u => mul_nonneg (hg0 u) (sq_nonneg _))
  have hm := mul_nonneg hA.le hn
  have hs : (t * A) ^ 2 = B ^ 2 := congrArg (fun x : ℝ => x ^ 2) htA
  change B ^ 2 ≤ A * D
  nlinarith

end Ostmann

end OAI

end
