import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourLogGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeQuadraticUniqueness
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLogDerivativeSeparated
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteSeparatedHeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPageComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem local_page_fraction (χ : PrimitiveComplexCharacter) (q : ℕ) (T c : ℝ)
    (hq : 1 ≤ q) (hqT : (q : ℝ) ≤ T) (hT : 2 ≤ T)
    (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10) :
    2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) ≤
      actualPageConstant / Real.log (4 * (q : ℝ)) := by
  let H := Real.log χ.modulus + Real.log (T + 4) + 1
  let L := Real.log (4 * (q : ℝ))
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log χ.modulus := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hlogT : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := by linarith
  have hLp : 0 < L := Real.log_pos (by linarith)
  have hlog : Real.log (q : ℝ) ≤ Real.log (T + 4) := Real.log_le_log hqp (by linarith)
  have hL : L ≤ 4 * H := by
    have he : L = Real.log 4 + Real.log (q : ℝ) := by
      dsimp [L]
      rw [Real.log_mul (by norm_num) hqp.ne']
    rw [he]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    dsimp [H] at hH ⊢
    linarith
  change 2 * c / H ≤ actualPageConstant / L
  apply (div_le_div_iff₀ hHp hLp).mpr
  have hm := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * c)
  have hc8 : 8 * c ≤ actualPageConstant := by linarith [actualPageConstant_pos]
  have hh := mul_le_mul_of_nonneg_right hc8 hHp.le
  nlinarith

theorem selected_riesz_zero_canonical (χ : PrimitiveComplexCharacter) (q i : ℕ)
    (T c : ℝ) (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q) (hqT : (q : ℝ) ≤ T)
    (hT : 2 ≤ T) (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0)
    (hbeta : 1 - 2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) <
      ((actualCharacterZeros χ).zeros i).re) :
    actualLocalZero q = some (indexedRealZero χ i hsq him) := by
  apply indexedRealZero_canonical χ i hsq him q hq hdvd
  have hh := local_page_fraction χ q T c hq hqT hT hc hcp
  linarith

noncomputable def canonicalCharacterRieszTerm (χ : PrimitiveComplexCharacter)
    (q : ℕ) (X : ℝ) : ℂ := by
  classical
  exact match actualLocalZero q with
  | none => 0
  | some e => if e.asRealCharacter.asComplex = χ then
      -rieszContourWeight X (e.beta : ℂ) else 0

theorem selected_riesz_term_eq_canonical (χ : PrimitiveComplexCharacter) (q i : ℕ)
    (T c X : ℝ) (hq : 1 ≤ q) (hdvd : χ.modulus ∣ q) (hqT : (q : ℝ) ≤ T)
    (hT : 2 ≤ T) (hc : 0 < c) (hcp : c ≤ actualPageConstant / 10)
    (hsq : χ.character ^ 2 = 1) (him : ((actualCharacterZeros χ).zeros i).im = 0)
    (hbeta : 1 - 2 * c / (Real.log χ.modulus + Real.log (T + 4) + 1) <
      ((actualCharacterZeros χ).zeros i).re) :
    characterRieszZeroTerm χ X (some i) = canonicalCharacterRieszTerm χ q X := by
  have he := selected_riesz_zero_canonical χ q i T c hq hdvd hqT hT hc hcp hsq him hbeta
  have hz : (((actualCharacterZeros χ).zeros i).re : ℂ) = (actualCharacterZeros χ).zeros i := by
    apply Complex.ext <;> simp [him]
  simp only [canonicalCharacterRieszTerm, he, indexedRealZero_character, ↓reduceIte,
    indexedRealZero_beta, hz, characterRieszZeroTerm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TailCharacterBias.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem translated_complexJacobi_mean (A : Set ℕ) (N p : ℕ) [NeZero p] (t : ZMod p) :
    translatedResidueCharacterMean A N p (complexJacobiCharacter p) t =
      (residueTestMean (tailSupport A N p) (quadraticResidueTest p (t.val : ℤ)) : ℂ) := by
  have ht : ((t.val : ℤ) : ZMod p) = t := by simp
  have he (r : ℕ) : complexJacobiCharacter p ((r : ZMod p) - t) =
      (quadraticResidueTest p (t.val : ℤ) r : ℂ) := by
    rw [quadraticResidueTest_eq_character, ht]
    simp only [complexJacobiCharacter, jacobiCharacter, MulChar.ringHomComp_apply]
    norm_cast
  simp only [translatedResidueCharacterMean, he, residueTestMean,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem translatedResidueCharacterMean_norm_le_higher (A : Set ℕ) (N p : ℕ)
    (χ : DirichletCharacter ℂ p) (hχ : χ ^ 2 ≠ 1) (t : ZMod p) :
    ‖translatedResidueCharacterMean A N p χ t‖ ≤ higherCharacterBias A N p := by
  unfold higherCharacterBias
  refine le_csSup ?_ (Or.inr ⟨χ, hχ, t, rfl⟩)
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨ψ, _, u, rfl⟩)
  · norm_num
  · exact translatedResidueCharacterMean_norm_le_one A N p ψ u

theorem translated_tail_character_mean_bound (A : Set ℕ) (N p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (t : ZMod p) :
    ‖translatedResidueCharacterMean A N p χ t‖ ≤
      maximalQuadraticBias (tailSupport A N p) p + higherCharacterBias A N p := by
  by_cases hχ2 : χ ^ 2 = 1
  · rw [prime_quadratic_character_unique hp2 χ hχ hχ2, translated_complexJacobi_mean,
      Complex.norm_real, Real.norm_eq_abs]
    exact (translated_quadratic_bias_le_maximal (tailSupport A N p) p (t.val : ℤ)).trans
      (le_add_of_nonneg_right (higherCharacterBias_nonneg A N p))
  · exact (translatedResidueCharacterMean_norm_le_higher A N p χ hχ2 t).trans
      (le_add_of_nonneg_left (maximalQuadraticBias_nonneg (tailSupport A N p) p))

theorem tailDensityMask_character_mean (A : Set ℕ) (N p : ℕ)
    (χ : DirichletCharacter ℂ p) (t : ZMod p) :
    ((tailDensityMask A N p).card : ℂ)⁻¹ *
      (∑ x ∈ tailDensityMask A N p, χ (x - t)) = translatedResidueCharacterMean A N p χ t := by
  rw [tailDensityMask_card]
  have hi : Set.InjOn (fun r : ℕ => (r : ZMod p)) (tailSupport A N p) := by
    intro r hr s hs he
    have hrp := Finset.mem_range.mp (tailSupport_subset A N p hr)
    have hsp := Finset.mem_range.mp (tailSupport_subset A N p hs)
    have hm := (ZMod.natCast_eq_natCast_iff' r s p).mp he
    simpa only [Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hsp] using hm
  rw [tailDensityMask, Finset.sum_image hi]
  exact (div_eq_inv_mul _ _).symm

theorem tailDensityMask_reverse_character_mean_bound (A : Set ℕ) (N p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (a : ZMod p) :
    ‖((tailDensityMask A N p).card : ℂ)⁻¹ *
      (∑ x ∈ tailDensityMask A N p, χ⁻¹ (-a - x))‖ ≤
      maximalQuadraticBias (tailSupport A N p) p + higherCharacterBias A N p := by
  have he (x : ZMod p) : χ⁻¹ (-a - x) = χ⁻¹ (-1) * χ⁻¹ (x - (-a)) := by
    rw [← map_mul]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (χ⁻¹ (-1)), mul_assoc,
    tailDensityMask_character_mean, norm_mul]
  have hunit : ‖χ⁻¹ (-1 : ZMod p)‖ = 1 := by
    exact norm_mulChar_unit χ⁻¹ (-1 : (ZMod p)ˣ)
  rw [hunit, one_mul]
  exact translated_tail_character_mean_bound A N p hp2 χ⁻¹ (inv_ne_one.mpr hχ) (-a)

theorem tail_transform_mixed_bound (A : Set ℕ) (N p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2)
    (hlo : (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p))
    (hhi : residueDensity (tailDensityMask A N p) ≤ 2 / 3) :
    MixedFourierBound (normalizedResidueTransform (tailDensityMask A N p))
      (max (3 / Real.sqrt (p : ℝ))
        (2 * (maximalQuadraticBias (tailSupport A N p) p + higherCharacterBias A N p))) :=
  normalizedResidueTransform_mixedBound _ hlo hhi _
    (tailDensityMask_reverse_character_mean_bound A N p hp2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLogDerivativeGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric
open scoped BigOperators

theorem character_logDeriv_growth (χ : PrimitiveComplexCharacter) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t δ : ℝ), 0 < δ → ∀ s : ℂ,
      ‖s - characterZeroCenter t‖ ≤ 5 / 2 →
      (∀ z ∈ characterContourZeros χ t, δ ≤ ‖s - z‖) →
      ‖logDeriv χ.L s‖ ≤ K * (1 + |t|) * (1 + δ⁻¹) := by
  obtain ⟨B, hB, hBgrowth⟩ := character_contour_log_growth χ
  let D := B / Real.log (22 / 21 : ℝ)
  let E := 1312 * (B + D * Real.log 21 + 1)
  have hl : 0 < Real.log (22 / 21 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < D := div_pos hB hl
  have hG : 0 < Real.log 21 := Real.log_pos (by norm_num)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E + D, by positivity, ?_⟩
  intro t δ hδ s hs hsep
  obtain ⟨M, hM, hbound, hlog⟩ := hBgrowth t
  let N := ∑ z ∈ characterContourZeros χ t, (analyticOrderNatAt χ.L z : ℝ)
  have hN : N ≤ D * (1 + |t|) := by
    apply (characterContourZeros_mass_bound χ t M hM hbound).trans
    exact (div_le_div_of_nonneg_right hlog hl.le).trans_eq (by dsimp [D]; ring)
  have hh := character_logDeriv_separated_bound χ t M δ hM hδ hbound s hs hsep
  have he : 1312 * (Real.log (3 * M) + N * Real.log 21 + 1) ≤ E * (1 + |t|) := by
    have hn := mul_le_mul_of_nonneg_right hN hG.le
    dsimp [E]
    nlinarith [abs_nonneg t]
  have hn : N / δ ≤ D * (1 + |t|) * δ⁻¹ := by
    simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_right hN hδ.le
  apply hh.trans
  change 1312 * (Real.log (3 * M) + N * Real.log 21 + 1) + N / δ ≤ _
  apply (add_le_add he hn).trans
  have h1 : 0 ≤ E * (1 + |t|) * δ⁻¹ := by positivity
  have h2 : 0 ≤ D * (1 + |t|) := by positivity
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterSeparatedHeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped BigOperators Classical

theorem exists_character_separated_height (χ : PrimitiveComplexCharacter) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 3 ≤ T → ∃ t δ : ℝ,
      T < t ∧ t < T + 1 ∧ 0 < δ ∧ δ⁻¹ ≤ D * (T + 5) ^ 2 ∧
      (∀ z ∈ complexCharacterZeros χ, |z.im| ≠ t) ∧
      ∀ y : ℝ, y = t ∨ y = -t →
        ∀ z ∈ characterContourZeros χ y, δ ≤ |y - z.im| := by
  obtain ⟨C, hC, hcount⟩ := criticalZerosUpTo_card_polynomial χ
  refine ⟨4 * (C + 1), by positivity, ?_⟩
  intro T hT
  let S := (criticalZerosUpTo χ (T + 4)).image (fun z : ℂ => |z.im|)
  let δ := (4 * ((S.card : ℝ) + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsize : 2 * δ * (S.card : ℝ) < 1 := by
    dsimp [δ]
    have hr : (2 * (S.card : ℝ)) / (4 * ((S.card : ℝ) + 1)) < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
    convert hr using 1; ring
  obtain ⟨t, ht, hsep⟩ := exists_height_separated S T δ hδ hsize
  have htpos : 0 < t := by linarith [ht.1]
  have hcard : (S.card : ℝ) ≤ C * (T + 5) ^ 2 := by
    apply le_trans (show (S.card : ℝ) ≤ ((criticalZerosUpTo χ (T + 4)).card : ℝ) from
      by exact_mod_cast Finset.card_image_le)
    exact hcount T (by linarith)
  have hδbound : δ⁻¹ ≤ 4 * (C + 1) * (T + 5) ^ 2 := by
    dsimp [δ]
    rw [inv_inv]
    have hsq : 1 ≤ (T + 5) ^ 2 := by nlinarith
    nlinarith
  refine ⟨t, δ, ht.1, ht.2, hδ, hδbound, ?_, ?_⟩
  · intro z hz he
    have hzS : |z.im| ∈ S := Finset.mem_image.mpr
      ⟨z, mem_criticalZerosUpTo.mpr ⟨hz, by rw [he]; linarith [ht.2]⟩, rfl⟩
    have hh := hsep _ hzS
    rw [he, sub_self, abs_zero] at hh
    linarith
  · intro y hy z hz
    have hyabs : |y| = t := by rcases hy with rfl | rfl <;> simp [abs_of_pos htpos]
    obtain ⟨hzcrit, hzim⟩ := characterContourZeros_critical χ y (by rw [hyabs]; linarith [ht.1]) z hz
    have hzS : |z.im| ∈ S := Finset.mem_image.mpr
      ⟨z, mem_criticalZerosUpTo.mpr ⟨hzcrit, by rw [hyabs] at hzim; linarith [ht.2]⟩, rfl⟩
    have hh := hsep _ hzS
    have hab := abs_abs_sub_abs_le_abs_sub y z.im
    rw [hyabs] at hab
    exact hh.trans hab

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterHorizontalGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set

theorem exists_character_horizontal_bound (χ : PrimitiveComplexCharacter) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 3 ≤ T → ∃ t : ℝ,
      T < t ∧ t < T + 1 ∧ (∀ z ∈ complexCharacterZeros χ, |z.im| ≠ t) ∧
      ∀ y : ℝ, y = t ∨ y = -t → ∀ σ ∈ Icc (-(1 / 2 : ℝ)) 2,
        ‖logDeriv χ.L ((σ : ℂ) + (y : ℂ) * I)‖ ≤ K * (T + 5) ^ 3 := by
  obtain ⟨K, hK, hgrowth⟩ := character_logDeriv_growth χ
  obtain ⟨D, hD, hheight⟩ := exists_character_separated_height χ
  refine ⟨K * (D + 1), by positivity, ?_⟩
  intro T hT
  obtain ⟨t, δ, ht, ht', hδ, hδbound, hzero, hsep⟩ := hheight T hT
  refine ⟨t, ht, ht', hzero, ?_⟩
  intro y hy σ hσ
  have htpos : 0 < t := by linarith
  have hyabs : |y| = t := by rcases hy with rfl | rfl <;> simp [abs_of_pos htpos]
  let s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hs : ‖s - characterZeroCenter y‖ ≤ 5 / 2 := by
    have he : s - characterZeroCenter y = ((σ - 2 : ℝ) : ℂ) := by
      dsimp [s, characterZeroCenter]
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hsd : ∀ z ∈ characterContourZeros χ y, δ ≤ ‖s - z‖ := by
    intro z hz
    apply (hsep y hy z hz).trans
    have hh := abs_im_le_norm (s - z)
    simpa [s] using hh
  have hh := hgrowth y δ hδ s hs hsd
  rw [hyabs] at hh
  have hp : 1 + δ⁻¹ ≤ (D + 1) * (T + 5) ^ 2 := by
    have hsq : 1 ≤ (T + 5) ^ 2 := by nlinarith
    nlinarith
  calc
    _ ≤ K * (1 + t) * (1 + δ⁻¹) := hh
    _ ≤ K * (T + 5) * ((D + 1) * (T + 5) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) hK.le
      · exact hp
      · positivity
      · positivity
    _ = _ := by ring

end Ostmann

end OAI

end
