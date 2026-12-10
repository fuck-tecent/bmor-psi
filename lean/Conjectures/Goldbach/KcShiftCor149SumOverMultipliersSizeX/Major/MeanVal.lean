import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Basic
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Major.SplitQ
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Fourier
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.SideConc
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Struct
import Conjectures.Goldbach.KcShiftLem113HybridMeanValue
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency
import Conjectures.Goldbach.KcShiftLem143FewCharacterFrequencyX
import Conjectures.Goldbach.KcShiftLem31DivisorProgression

/-!
# Summed Fourier and weighted mean-value bounds for size-x major arcs

Combines `KcShiftLem113HybridMeanValue`, `KcShiftLem143FewCharacterFrequencyX`,
`KcShiftLem142LargeSieveShortFrequency`, and `KcShiftLem31DivisorProgression` over all
Dirichlet characters `χ : DirichletCharacter ℂ Q₁`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex MeasureTheory

namespace KcShift148.Major

open KcShiftTII KcShiftTII.HB
open Classical

/-! ## Summed Fourier bilinear bound -/

lemma sum_half_bound {ι : Type*} (S : Finset ι) {Λ T₂ x Ks Kb : ℝ} (hΛ : 0 < Λ) (hT₂ : 0 < T₂)
    (hx : Λ ≤ x) (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb) (P : ι → ℝ → ℂ)
    (hP : ∀ i ∈ S, Continuous (P i)) (CP : ℝ) (hPb : ∀ i ∈ S, ∀ τ, ‖P i τ‖ ≤ CP)
    (hIb : ∀ s, ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2 ≤ Kb)
    (hIs : ∀ s, |s| ≤ x → ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2 ≤ Ks) :
    ∑ i ∈ S, ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  have hT : 0 < T₂ / 2 := by positivity
  have inner : ∀ i ∈ S, ∀ s,
      ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) =
        ENNReal.ofReal (wt Λ 0 s) * ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := by
    intro i hi s
    have hint := integrable_wt_mul hT (s / 2) (P i) (hP i hi) CP (hPb i hi)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity))]
    rw [← lintegral_const_mul _ (by
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      have := continuous_wt hT (s / 2)
      have := hP i hi
      fun_prop)]
    refine lintegral_congr fun τ => ?_
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _), wt_two_mul hT₂, mul_assoc]
  have hmeas_i : ∀ i ∈ S, Measurable fun s : ℝ =>
      ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) := by
    intro i hi
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => ENNReal.ofReal (wt Λ 0 p.1 * wt T₂ 0 (2 * p.2 - p.1) * ‖P i p.2‖ ^ 2)) ?_
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    have := continuous_wt hΛ 0
    have := continuous_wt hT₂ 0
    have := hP i hi
    fun_prop
  have hsum_lint : ∀ (T : Finset ι) (f : ι → ℝ → ENNReal),
      (∀ i ∈ T, Measurable (f i)) →
      (∑ i ∈ T, ∫⁻ s, f i s) = ∫⁻ s, ∑ i ∈ T, f i s := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [← lintegral_add_left (hf a (Finset.mem_insert_self _ _))]
      refine lintegral_congr fun x => ?_
      rw [Finset.sum_insert ha]
  have hsum_eq : (∑ i ∈ S, ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2)) =
      ∫⁻ s, ENNReal.ofReal (wt Λ 0 s * ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := by
    rw [hsum_lint S _ hmeas_i]
    refine lintegral_congr fun s => ?_
    calc ∑ i ∈ S, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2)
        = ∑ i ∈ S, ENNReal.ofReal (wt Λ 0 s) *
            ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) :=
          Finset.sum_congr rfl fun i hi => inner i hi s
      _ = ENNReal.ofReal (wt Λ 0 s) *
            ∑ i ∈ S, ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (wt Λ 0 s) *
            ENNReal.ofReal (∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := by
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          exact integral_nonneg fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)
      _ = ENNReal.ofReal (wt Λ 0 s * ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) :=
          (ENNReal.ofReal_mul (wt_nonneg hΛ _ _)).symm
  rw [hsum_eq]
  have hpt : ∀ s, ENNReal.ofReal (wt Λ 0 s * ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
    intro s
    apply ENNReal.ofReal_le_ofReal
    have hw0 := wt_nonneg hΛ 0 s
    have hinv : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
    by_cases hs : |s| ≤ x
    · have h1 := hIs s hs
      have h2 := wt_le_inv_sq hΛ s
      calc wt Λ 0 s * (∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) ≤ wt Λ 0 s * Ks :=
            mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ (1 + (s / Λ) ^ 2)⁻¹ * Ks := mul_le_mul_of_nonneg_right h2 hKs
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Λ / x)]) hinv
    · push Not at hs
      have h1 := hIb s
      have h2 := wt_tail hΛ hx s hs
      calc wt Λ 0 s * (∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) ≤ wt Λ 0 s * Kb :=
            mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb := mul_le_mul_of_nonneg_right h2 hKb
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            have : (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb =
                (2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) hinv
  calc ∫⁻ s, ENNReal.ofReal (wt Λ 0 s * ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2)
      ≤ ∫⁻ s, ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ s, (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((integrable_inv_one_add_sq_div hΛ).const_mul _)
          (Filter.Eventually.of_forall fun s => by
            have : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
            have : 0 ≤ Ks + 2 * (Λ / x) ^ 2 * Kb := by positivity
            positivity)]
    _ = ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
        rw [integral_const_mul, integral_inv_one_add_sq_div hΛ]

/-- Summed Fourier bilinear bound over a finite family of pairs `(P₁ i, P₂ i)`. -/
theorem sum_fourier_bound {ι : Type*} (S : Finset ι) (F : ℝ × ℝ → ℂ) (hFc : Continuous F)
    {K₀ Λ T₂ x Ks Kb : ℝ} (hK₀ : 0 ≤ K₀) (hΛ : 0 < Λ) (hT₂ : 0 < T₂) (hx : Λ ≤ x)
    (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb)
    (hF : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ K₀ * wt Λ 0 (τ₁ + τ₂) * wt T₂ 0 (τ₁ - τ₂))
    (P₁ P₂ : ι → ℝ → ℂ) (hP₁ : ∀ i ∈ S, Continuous (P₁ i)) (hP₂ : ∀ i ∈ S, Continuous (P₂ i))
    (CP : ℝ) (hb₁ : ∀ i ∈ S, ∀ τ, ‖P₁ i τ‖ ≤ CP) (hb₂ : ∀ i ∈ S, ∀ τ, ‖P₂ i τ‖ ≤ CP)
    (hI₁b : ∀ s, ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ i τ‖ ^ 2 ≤ Kb)
    (hI₁s : ∀ s, |s| ≤ x → ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ i τ‖ ^ 2 ≤ Ks)
    (hI₂b : ∀ s, ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ i τ‖ ^ 2 ≤ Kb)
    (hI₂s : ∀ s, |s| ≤ x → ∑ i ∈ S, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ i τ‖ ^ 2 ≤ Ks) :
    ∑ i ∈ S, ‖∫ p : ℝ × ℝ, F p * P₁ i p.1 * P₂ i p.2‖ ≤
      K₀ * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  set R := (Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi) with hR
  have hR0 : 0 ≤ R := by positivity
  set A : ℝ → ℝ := wt Λ 0 with hA
  set B : ℝ → ℝ := wt T₂ 0 with hB
  have hAc : Continuous A := continuous_wt hΛ 0
  have hBc : Continuous B := continuous_wt hT₂ 0
  have hA0 : ∀ s, 0 ≤ A s := wt_nonneg hΛ 0
  have hB0 : ∀ s, 0 ≤ B s := wt_nonneg hT₂ 0
  let g₁ : ι → ℝ × ℝ → ℝ := fun i p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₁ i p.1‖ ^ 2
  let g₂ : ι → ℝ × ℝ → ℝ := fun i p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₂ i p.2‖ ^ 2
  have hg₁c : ∀ i ∈ S, Continuous (g₁ i) := fun i hi => by
    have := hP₁ i hi; dsimp [g₁]; fun_prop
  have hg₂c : ∀ i ∈ S, Continuous (g₂ i) := fun i hi => by
    have := hP₂ i hi; dsimp [g₂]; fun_prop
  have hpt : ∀ i ∈ S, ∀ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖ ≤
      ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal (g₁ i p) + ENNReal.ofReal (g₂ i p)) := by
    intro i _ p
    obtain ⟨τ₁, τ₂⟩ := p
    have hg10 : 0 ≤ g₁ i (τ₁, τ₂) := by
      dsimp [g₁]; have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    have hg20 : 0 ≤ g₂ i (τ₁, τ₂) := by
      dsimp [g₂]; have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    rw [← ENNReal.ofReal_add hg10 hg20, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, norm_mul]
    have h1 := hF τ₁ τ₂
    have hamgm : ‖P₁ i τ₁‖ * ‖P₂ i τ₂‖ ≤ (‖P₁ i τ₁‖ ^ 2 + ‖P₂ i τ₂‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P₁ i τ₁‖ - ‖P₂ i τ₂‖)]
    dsimp [g₁, g₂]
    calc ‖F (τ₁, τ₂)‖ * ‖P₁ i τ₁‖ * ‖P₂ i τ₂‖ = ‖F (τ₁, τ₂)‖ * (‖P₁ i τ₁‖ * ‖P₂ i τ₂‖) := by ring
      _ ≤ (K₀ * A (τ₁ + τ₂) * B (τ₁ - τ₂)) * ((‖P₁ i τ₁‖ ^ 2 + ‖P₂ i τ₂‖ ^ 2) / 2) :=
          mul_le_mul h1 hamgm (by positivity) (by
            have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity)
      _ = K₀ / 2 * (A (τ₁ + τ₂) * B (τ₁ - τ₂) * ‖P₁ i τ₁‖ ^ 2 +
            A (τ₁ + τ₂) * B (τ₁ - τ₂) * ‖P₂ i τ₂‖ ^ 2) := by ring
  have hI1 : ∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p) ≤ ENNReal.ofReal R := by
    have heq : ∀ i ∈ S, (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p)) =
        ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (A s * B (2 * τ - s) * ‖P₁ i τ‖ ^ 2) := by
      intro i hi
      rw [Measure.volume_eq_prod, lintegral_prod _ ((hg₁c i hi).measurable.ennreal_ofReal.aemeasurable)]
      have hsub : ∀ τ₁, ∫⁻ τ₂, ENNReal.ofReal (g₁ i (τ₁, τ₂)) =
          ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ i τ₁‖ ^ 2) := by
        intro τ₁
        rw [← lintegral_add_left_eq_self
          (fun s => ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ i τ₁‖ ^ 2)) τ₁]
        refine lintegral_congr fun τ₂ => ?_
        dsimp [g₁]
        rw [show 2 * τ₁ - (τ₁ + τ₂) = τ₁ - τ₂ by ring]
      simp_rw [hsub]
      rw [lintegral_lintegral_swap (by
        apply Measurable.aemeasurable
        apply Measurable.ennreal_ofReal
        apply Continuous.measurable
        have := hP₁ i hi; fun_prop)]
    rw [Finset.sum_congr rfl heq]
    exact sum_half_bound S hΛ hT₂ hx hKs hKb P₁ hP₁ CP hb₁ hI₁b hI₁s
  have hI2 : ∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ i p) ≤ ENNReal.ofReal R := by
    have heq : ∀ i ∈ S, (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ i p)) =
        ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (A s * B (2 * τ - s) * ‖P₂ i τ‖ ^ 2) := by
      intro i hi
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((hg₂c i hi).measurable.ennreal_ofReal.aemeasurable)]
      have hsub : ∀ τ₂, ∫⁻ τ₁, ENNReal.ofReal (g₂ i (τ₁, τ₂)) =
          ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ i τ₂‖ ^ 2) := by
        intro τ₂
        rw [← lintegral_add_left_eq_self
          (fun s => ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ i τ₂‖ ^ 2)) τ₂]
        refine lintegral_congr fun τ₁ => ?_
        dsimp [g₂]; simp only [hB, wt]; congr 4
        · ring
        · rw [show τ₁ - τ₂ - 0 = -(2 * τ₂ - (τ₂ + τ₁) - 0) by ring, abs_neg]
      simp_rw [hsub]
      rw [lintegral_lintegral_swap (by
        apply Measurable.aemeasurable
        apply Measurable.ennreal_ofReal
        apply Continuous.measurable
        have := hP₂ i hi; fun_prop)]
    rw [Finset.sum_congr rfl heq]
    exact sum_half_bound S hΛ hT₂ hx hKs hKb P₂ hP₂ CP hb₂ hI₂b hI₂s
  have htot : ∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖ ≤
      ENNReal.ofReal (K₀ * R) := by
    calc ∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖
        ≤ ∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K₀ / 2) *
            (ENNReal.ofReal (g₁ i p) + ENNReal.ofReal (g₂ i p)) :=
          Finset.sum_le_sum fun i hi => lintegral_mono (hpt i hi)
      _ = ∑ i ∈ S, ENNReal.ofReal (K₀ / 2) *
            ((∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p)) +
              ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ i p)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hm1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g₁ i p) :=
            (hg₁c i hi).measurable.ennreal_ofReal
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
      _ = ENNReal.ofReal (K₀ / 2) *
            ((∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p)) +
              ∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ i p)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal R + ENNReal.ofReal R) := by gcongr
      _ = ENNReal.ofReal (K₀ * R) := by
          rw [← ENNReal.ofReal_add hR0 hR0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hfin : ∀ i ∈ S, (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖) ≠ ⊤ := by
    intro i hi
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K₀ * R)) ?_
    exact le_trans (Finset.single_le_sum (f := fun i => ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖)
      (fun _ _ => bot_le) hi) htot
  calc ∑ i ∈ S, ‖∫ p : ℝ × ℝ, F p * P₁ i p.1 * P₂ i p.2‖
      ≤ ∑ i ∈ S, ENNReal.toReal (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖) :=
        Finset.sum_le_sum fun i _ => norm_integral_le_lintegral_norm _
    _ = ENNReal.toReal (∑ i ∈ S, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ i p.2‖) :=
        (ENNReal.toReal_sum hfin).symm
    _ ≤ K₀ * R := ENNReal.toReal_le_of_le_ofReal (by positivity) htot

/-! ## Bridge to `KcShiftLem143FewCharacterFrequencyX` for `AYX` -/

private def P143 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂)))).filter (fun ℓ : ℕ =>
    Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

private def inA143 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P143 k θ₂ x lam N i)).card = 1)

private def V143 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ P143 k θ₂ x lam N i, (1 : ℝ) / (ℓ : ℝ)

private def Aset143 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) : Finset ℕ :=
  @Finset.filter ℕ (inA143 k θ₂ x lam N) (Classical.decPred (inA143 k θ₂ x lam N))
    (Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ₂))))

private def Bg143 (k : ℕ) (θ₂ x : ℝ) (lam : ℕ → ℝ) (N : ℤ) (g : ℕ → ℂ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  (1 / (V143 k θ₂ x lam N : ℂ)) * ∑ b ∈ Aset143 k θ₂ x lam N,
    g b * χ (b : ZMod q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)

private def fam143 (k : ℕ) (B θ₂ x : ℝ) (lam : ℕ → ℝ) (Y : ℝ) (g : ℕ → ℂ) : Prop :=
  B * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ (Real.log x) ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) ∧ (1 / 4) * (Real.log x) ^ B ≤ Y ∧
    Y ≤ Real.exp (3 * (Real.log x) ^ θ₂) ∧ (∀ b : ℕ, ‖g b‖ ≤ 4) ∧
    (∀ b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → g b = 0)

lemma lam_le_topX {k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (i : Fin k) :
    lam ((i : ℕ) + 1) ≤ lam k := by
  have h := KcMaj.lam_mono hpos hsep (k - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega)
    (by have := i.isLt; omega)
  rwa [show (i : ℕ) + 1 + (k - ((i : ℕ) + 1)) = k by have := i.isLt; omega] at h

lemma lam_ge_oneX {k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) (i : Fin k) :
    lam 1 ≤ lam ((i : ℕ) + 1) :=
  KcMaj.lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)

private lemma rpow_gapX {a b K L : ℝ} (hab : a < b) (hK : 0 < K) (hL1 : 1 ≤ L)
    (hL : K ^ (1 / (b - a)) ≤ L) : K * L ^ a ≤ L ^ b := by
  have hLpos : 0 < L := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : K ≤ L ^ (b - a) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hL hba.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hba.ne', Real.rpow_one] at this
  calc K * L ^ a ≤ L ^ (b - a) * L ^ a :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    _ = L ^ b := by rw [← Real.rpow_add hLpos]; congr 1; ring

theorem exc_boundX (θ₂ B D₁ : ℝ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hB : 2 ≤ B) (k : ℕ)
    (hk : 1 ≤ k) (hD₁ : 0 < D₁) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x →
      ∀ (lam : ℕ → ℝ) (Y : ℕ), Family x k lam B θ₂ → (AYX x N k lam Y).Nonempty →
      ∀ wB0 : ℕ → ℂ, (∀ b, ‖wB0 b‖ ≤ 1) → (∀ b, ¬ (Y ≤ b ∧ b ≤ 4 * Y) → wB0 b = 0) →
      ∀ (Q₁ : ℕ) [NeZero Q₁], 1 ≤ Q₁ → (Q₁ : ℝ) ≤ x ^ 2 →
      ∀ T₀ D : ℝ, 0 ≤ D → D ≤ 4 * x ^ 2 →
        (∑ χ : DirichletCharacter ℂ Q₁,
          volume.real (Set.Icc T₀ (T₀ + D) ∩
            {τ : ℝ | VmassX x N k lam * (Y : ℝ) * Real.log x ^ (-D₁) <
              ‖∑ b ∈ AYX x N k lam Y, wB0 b * χ (b : ZMod Q₁) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖})) ≤
          x ^ ((8 * D₁ + 4 * (k : ℝ) + 5) / B) := by
  set θ' := (θ₂ + 1 / 2) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'1 : θ' < 1 / 2 := by rw [hθ']; linarith
  have hθθ' : θ₂ < θ' := by rw [hθ']; linarith
  obtain ⟨_, h143⟩ := Conjectures.Goldbach.KcShiftLem143FewCharacterFrequencyX θ' B hθ'0 hθ'1 hB k hk
  obtain ⟨x₁, hx₁, hmeas⟩ := h143 D₁ hD₁
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L₀ : ℝ := max (max ((k : ℝ) ^ (1 / (θ' - θ₂))) ((2 : ℝ) ^ (1 / (1 - θ₂)))) 3 with hL₀
  refine ⟨max x₁ (Real.exp L₀), le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx N hN hNx lam Y hF hne wB0 hw hw0 Q₁ _ hQ₁1 hQ₁x T₀ D hD0 hD4
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁ hx1
  have hxpos : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hc2 : (k : ℝ) * L ^ θ₂ ≤ L ^ θ' :=
    rpow_gapX hθθ' hk0 hL1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
  have hθle : L ^ θ₂ ≤ L ^ θ' := Real.rpow_le_rpow_of_exponent_le hL1 hθθ'.le
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hF.1
  have hsep := hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  -- Show `P143 k θ' x lam N i = markSetX x N k lam i`.
  have hP : ∀ i : Fin k, P143 k θ' x lam N i = markSetX x N k lam i := by
    intro i
    ext ℓ
    simp only [P143, markSetX, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hp, h1, h2, hnd⟩
      refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2, hnd⟩
      have hli : lam ((i : ℕ) + 1) ≤ lam k := lam_le_topX hpos hsep i
      have hle : (ℓ : ℝ) ≤ Real.exp (2 * lam k) :=
        h2.trans (Real.exp_le_exp.mpr (by linarith))
      exact Nat.cast_le (α := ℝ) |>.mp (hle.trans (Nat.le_ceil _))
    · rintro ⟨_, hp, h1, h2, hnd⟩
      refine ⟨⟨hp.one_lt.le, Nat.le_floor ?_⟩, hp, h1, h2, hnd⟩
      have hli : lam ((i : ℕ) + 1) ≤ lam k := lam_le_topX hpos hsep i
      exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  have hInA : ∀ a, inA143 k θ' x lam N a ↔ InAX x N k lam a := by
    intro a; simp only [inA143, InAX, hP]
  have hV : V143 k θ' x lam N = VmassX x N k lam := by
    simp only [V143, VmassX, hP]
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF (by linarith) (by linarith) hij
  have hbig : ∀ b ∈ AYX x N k lam Y, (b : ℝ) ≤ Real.exp (2 * L ^ θ') := by
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    obtain ⟨f, hf, rfl⟩ := inAX_prod hdisj hb'
    have hprod : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ Real.exp (2 * lam k) ^ k := by
      push_cast
      calc ∏ i : Fin k, (f i : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * lam k) := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
            have hle := (mem_markSetX.mp (hf i)).2.2.2.1
            have hli := lam_le_topX hpos hsep i
            exact hle.trans (Real.exp_le_exp.mpr (by linarith))
        _ = Real.exp (2 * lam k) ^ k := by simp
    refine hprod.trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsub : AYX x N k lam Y ⊆ Aset143 k θ' x lam N := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    simp only [Aset143, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.pos_of_ne_zero hb'.2.1.ne_zero, Nat.le_floor (hbig b hb)⟩, (hInA b).mpr hb'.2⟩
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀' := Finset.mem_filter.mp hb₀
  have hb₀Icc := Finset.mem_Icc.mp hb₀'.1
  have hb₀_lo : Real.exp (lam 1) < (b₀ : ℝ) := by
    obtain ⟨f, hf, hb₀eq⟩ := inAX_prod hdisj hb₀'.2
    rw [hb₀eq]
    have hle : f ⟨0, hk⟩ ≤ ∏ i : Fin k, f i :=
      Finset.single_le_prod' (fun i _ => (mem_markSetX.mp (hf i)).2.1.one_lt.le) (Finset.mem_univ _)
    have h1 := (mem_markSetX.mp (hf ⟨0, hk⟩)).2.2.1
    have h2 : (f ⟨0, hk⟩ : ℝ) ≤ ((∏ i : Fin k, f i : ℕ) : ℝ) := by exact_mod_cast hle
    change Real.exp (lam (0 + 1)) < (f ⟨0, hk⟩ : ℝ) at h1
    rw [zero_add] at h1
    linarith
  have hY0 : 0 < Y := by
    have h2 : (1 : ℝ) < (b₀ : ℝ) := lt_of_le_of_lt (Real.one_le_exp hpos.le) hb₀_lo
    have h3 : 1 < b₀ := by exact_mod_cast h2
    omega
  have hYR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY0
  have hVpos : 0 < VmassX x N k lam := by
    obtain ⟨f, hf, _⟩ := inAX_prod hdisj hb₀'.2
    unfold VmassX
    refine Finset.prod_pos fun i _ => ?_
    refine Finset.sum_pos (fun ℓ hℓ => ?_) ⟨f i, hf i⟩
    have := (mem_markSetX.mp hℓ).2.1.pos
    positivity
  set g : ℕ → ℂ := fun b => ((b : ℂ) / (Y : ℂ)) * wB0 b with hg
  have hfam : fam143 k B θ' x lam (Y : ℝ) g := by
    refine ⟨hF.1, le_trans hlamk hθle, hsep, ?_, ?_, ?_, ?_⟩
    · have h2 : L ^ B = Real.exp (B * Real.log L) := by
        rw [Real.rpow_def_of_pos hLpos]; ring_nf
      have h3 : L ^ B ≤ Real.exp (lam 1) := by
        rw [h2]; exact Real.exp_le_exp.mpr (by rw [hLdef]; linarith [hF.1])
      have h4 : (b₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hb₀Icc.2
      linarith
    · have h1 : (Y : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀Icc.1
      refine le_trans h1 (le_trans (hbig b₀ hb₀) (Real.exp_le_exp.mpr ?_))
      have : 0 ≤ L ^ θ' := by positivity
      linarith
    · intro b
      simp only [hg]
      by_cases hb : Y ≤ b ∧ b ≤ 4 * Y
      · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have h1 : (b : ℝ) / (Y : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hYR]; exact_mod_cast hb.2
        have h2 := hw b
        have h3 : 0 ≤ (b : ℝ) / (Y : ℝ) := by positivity
        nlinarith [norm_nonneg (wB0 b)]
      · rw [hw0 b hb, mul_zero, norm_zero]; norm_num
    · intro b hb
      simp only [hg]
      rw [hw0 b (fun h => hb ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩), mul_zero]
  have h4Y : (1 : ℝ) < 4 * (Y : ℝ) := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY0
    linarith
  have hQx2_ge1 : (1 : ℝ) ≤ (Q₁ : ℝ) * x ^ 2 := by
    have : (1 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁1
    nlinarith
  obtain ⟨n₁, hn₁, hn₂⟩ := exists_nat_pow_near hQx2_ge1 h4Y
  have hm := hmeas x hx1 N hN hNx lam (Y : ℝ) g hfam Q₁ hQ₁1 hQ₁x 1 n₁ hn₁ hn₂ T₀ D hD0 hD4
  refine le_trans (le_of_eq ?_) hm
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [mul_one]
  congr 1
  congr 1
  ext τ
  simp only [Set.mem_setOf_eq]
  have hBg : Bg143 k θ' x lam N g Q₁ χ τ =
      (1 / ((VmassX x N k lam * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ b ∈ AYX x N k lam Y, wB0 b * χ (b : ZMod Q₁) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    unfold Bg143
    rw [hV]
    have hsum : ∑ b ∈ Aset143 k θ' x lam N,
        g b * χ (b : ZMod Q₁) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) =
        (1 / (Y : ℂ)) * ∑ b ∈ AYX x N k lam Y,
          wB0 b * χ (b : ZMod Q₁) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_subset hsub ?_ |>.trans (Finset.sum_congr rfl fun b hb => ?_)
      · intro b hb hbn
        have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
            inA143 k θ' x lam N b := by simpa only [Aset143, Finset.mem_filter] using hb
        have hbA : InAX x N k lam b := (hInA b).mp hb'.2
        have hnot : ¬ (Y ≤ b ∧ b ≤ 4 * Y) := fun h =>
          hbn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hbA⟩)
        rw [hw0 b hnot]; simp
      · have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
            inA143 k θ' x lam N b := by simpa only [Aset143, Finset.mem_filter] using hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb'.1).1
        have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
        simp only [hg]
        field_simp [hbC, hYC]
    rw [hsum]
    push_cast
    field_simp
  have hiff : (VmassX x N k lam * (Y : ℝ) * Real.log x ^ (-D₁) <
      ‖∑ b ∈ AYX x N k lam Y, wB0 b * χ (b : ZMod Q₁) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖) ↔
      (Real.log x ^ (-D₁) < ‖Bg143 k θ' x lam N g Q₁ χ τ‖) := by
    rw [hBg, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hLdef]
  convert hiff using 2
  congr 1
  unfold Bg143 V143 Aset143 inA143 P143
  congr 2
  ext a; simp only [Finset.mem_filter]

/-! ## Summed weighted mean value over `χ : DirichletCharacter ℂ Q₁` -/

lemma conv_mul_char {Q₁ : ℕ} [NeZero Q₁] (I₁ I₂ : Finset ℕ) (f₀ g₀ : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q₁) (u : ℕ) :
    conv I₁ I₂ (fun m => f₀ m * χ (m : ZMod Q₁)) (fun n => g₀ n * χ (n : ZMod Q₁)) u =
      conv I₁ I₂ f₀ g₀ u * χ (u : ZMod Q₁) := by
  unfold conv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs with h
  · rw [← h, Nat.cast_mul, map_mul]; ring
  · ring

theorem sum_side_boundsX {x K CB KM ρ mT KN T H : ℝ} {Q₁ M₁ M₂ a b c₂ d₂ : ℕ} [NeZero Q₁]
    (hQ₁ : 1 ≤ Q₁) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM) (hρ : 0 ≤ ρ)
    (hT : 0 < T) (hTH : T ≤ H) (hH : x / 2 + H ≤ x ^ 3)
    (C31 : ℝ) (hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y →
      ∑ u ∈ Finset.Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (Bs : DirichletCharacter ℂ Q₁ → ℝ → ℂ)
    (hBc : ∀ χ, Continuous (Bs χ)) (hB : ∀ χ τ, ‖Bs χ τ‖ ≤ CB)
    (f₀ g₀ : ℕ → ℂ) (hf₀ : ∀ m, ‖f₀ m‖ ≤ K) (hg₀ : ∀ n, ‖g₀ n‖ ≤ K)
    (P : DirichletCharacter ℂ Q₁ → ℝ → ℂ)
    (hP : ∀ χ τ, ‖P χ τ‖ = ‖Bs χ τ‖ *
      ‖(∑ m ∈ Finset.Ioc a b, f₀ m * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
        (∑ n ∈ Finset.Ioc c₂ d₂, g₀ n * χ (n : ZMod Q₁) * (n : ℂ) ^ (Complex.I * (τ : ℂ)))‖)
    (hM : ∀ χ : DirichletCharacter ℂ Q₁, ∀ τ : ℝ, |τ| ≤ x ^ 3 →
      ‖∑ m ∈ Finset.Ioc a b, f₀ m * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM)
    (hExc : ∀ s, ∑ χ : DirichletCharacter ℂ Q₁,
      volume.real (Set.Icc (s / 2 - H) (s / 2 + H) ∩ {τ | ρ < ‖Bs χ τ‖}) ≤ mT)
    (hLS : ∀ T₀ : ℝ, ∀ E : DirichletCharacter ℂ Q₁ → Set ℝ,
      (∀ χ, MeasurableSet (E χ)) → (∀ χ, E χ ⊆ Set.Icc T₀ (T₀ + 2 * H)) →
      (∑ χ : DirichletCharacter ℂ Q₁, volume.real (E χ)) ≤ mT →
      (∑ χ : DirichletCharacter ℂ Q₁, ∫ τ in E χ,
        ‖∑ n ∈ Finset.Ioc c₂ d₂, g₀ n * χ (n : ZMod Q₁) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤ KN) :
    let U : ℕ := 4 * M₁ * M₂
    let S : ℝ := K ^ 4 * (C31 * (U : ℝ) * Real.log (U : ℝ) ^ 3)
    (∀ s, ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2 ≤
      CB ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S)) ∧
    (∀ s, |s| ≤ x → ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / H) ^ 3 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
      ρ ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
      CB ^ 2 * KM ^ 2 * KN) := by
  intro U S
  let Ms : DirichletCharacter ℂ Q₁ → ℝ → ℂ := fun χ τ =>
    ∑ m ∈ Finset.Ioc a b, f₀ m * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (τ : ℂ))
  let Ns : DirichletCharacter ℂ Q₁ → ℝ → ℂ := fun χ τ =>
    ∑ n ∈ Finset.Ioc c₂ d₂, g₀ n * χ (n : ZMod Q₁) * (n : ℂ) ^ (Complex.I * (τ : ℂ))
  have hI1 : ∀ m ∈ Finset.Ioc a b, 0 < m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hI2 : ∀ n ∈ Finset.Ioc c₂ d₂, 0 < n := fun n hn => by have := (Finset.mem_Ioc.mp hn).1; omega
  have hMc : ∀ χ, Continuous (Ms χ) := fun χ => continuous_dpoly _ hI1 _
  have hNc : ∀ χ, Continuous (Ns χ) := fun χ => continuous_dpoly _ hI2 _
  have hUI : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ U := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = U := by dsimp [U]; ring
  let cU : ℕ → ℂ := conv (Finset.Ioc a b) (Finset.Ioc c₂ d₂) f₀ g₀
  have hconv : ∀ χ τ, Ms χ τ * Ns χ τ =
      ∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, cU u * χ (u : ZMod Q₁) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro χ τ
    rw [Nat.floor_natCast]
    have h1 := conv_eq (Finset.Ioc a b) (Finset.Ioc c₂ d₂)
      (fun m => f₀ m * χ (m : ZMod Q₁)) (fun n => g₀ n * χ (n : ZMod Q₁)) U hUI τ
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [conv_mul_char]
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := by
    have : 1 ≤ U := by dsimp [U]; nlinarith
    exact_mod_cast this
  have hU3 : (3 : ℝ) ≤ (U : ℝ) := by
    have : 4 ≤ U := by dsimp [U]; nlinarith
    have : (4 : ℝ) ≤ (U : ℝ) := by exact_mod_cast this
    linarith
  have hS2 : ∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, ‖cU u‖ ^ 2 ≤ S := by
    calc ∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, ‖cU u‖ ^ 2
        ≤ ∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have h1 := norm_conv_le (Finset.Ioc a b) (Finset.Ioc c₂ d₂) f₀ g₀ K hK hf₀ hg₀ u
            (Finset.mem_Icc.mp hu).1
          calc ‖cU u‖ ^ 2 ≤ (K ^ 2 * u.divisors.card) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by ring
      _ = K ^ 4 * ∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, ((u.divisors.card : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ S := mul_le_mul_of_nonneg_left (hdiv (U : ℝ) hU3) (by positivity)
  have hHpos : 0 < H := lt_of_lt_of_le hT hTH
  have hMV : ∀ s, ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 ≤
      80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S := by
    intro s
    have h113 := (Conjectures.Goldbach.KcShiftLem113HybridMeanValue Q₁ 0 0 (U : ℝ) le_rfl hU1 cU).2
      T (s / 2) hT
    have hfull := h113.1
    have heq : (∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ : ℝ, (1 + |τ - s / 2| / T) ^ (-(4 : ℝ)) *
          ‖∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, cU u * χ (u : ZMod Q₁) * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun χ _ => MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only; rw [hconv χ τ]; rfl
    rw [heq]
    exact hfull.trans (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hTail : ∀ s, ∑ χ : DirichletCharacter ℂ Q₁,
      ∫ τ in {τ : ℝ | H < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 ≤
      304 * (T / H) ^ 3 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S := by
    intro s
    have h113 := (Conjectures.Goldbach.KcShiftLem113HybridMeanValue Q₁ 0 0 (U : ℝ) le_rfl hU1 cU).2
      T (s / 2) hT
    have htl := h113.2 H hTH
    have heq : (∑ χ : DirichletCharacter ℂ Q₁,
        ∫ τ in {τ : ℝ | H < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ in {τ : ℝ | H < |τ - s / 2|},
          (1 + |τ - s / 2| / T) ^ (-(4 : ℝ)) *
            ‖∑ u ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, cU u * χ (u : ZMod Q₁) * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun χ _ => MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only; rw [hconv χ τ]; rfl
    rw [heq]
    exact htl.trans (mul_le_mul_of_nonneg_left hS2 (by positivity))
  have hMNb : ∀ χ τ, ‖Ms χ τ * Ns χ τ‖ ≤
      (∑ m ∈ Finset.Ioc a b, ‖f₀ m‖) * ∑ n ∈ Finset.Ioc c₂ d₂, ‖g₀ n‖ := by
    intro χ τ
    rw [norm_mul]
    have h1 : ‖Ms χ τ‖ ≤ ∑ m ∈ Finset.Ioc a b, ‖f₀ m‖ := by
      refine (norm_dpoly_le _ hI1 _ τ).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    have h2 : ‖Ns χ τ‖ ≤ ∑ n ∈ Finset.Ioc c₂ d₂, ‖g₀ n‖ := by
      refine (norm_dpoly_le _ hI2 _ τ).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    exact mul_le_mul h1 h2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  constructor
  · intro s
    have hper : ∀ χ : DirichletCharacter ℂ Q₁,
        ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2 ≤
          CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 := by
      intro χ
      have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms χ τ * Ns χ τ)
        ((hMc χ).mul (hNc χ)) _ (hMNb χ)
      calc ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2
          ≤ ∫ τ, CB ^ 2 * (wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ =>
              mul_nonneg (wt_nonneg hT _ _) (by positivity)) (hint.const_mul _)
              (Filter.Eventually.of_forall fun τ => ?_)
            simp only
            rw [hP χ τ, mul_pow]
            have h1 : ‖Bs χ τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB χ τ) 2
            have h2 := wt_nonneg hT (s / 2) τ
            have h3 : 0 ≤ ‖Ms χ τ * Ns χ τ‖ ^ 2 := by positivity
            nlinarith [mul_nonneg h2 h3]
        _ = CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 := integral_const_mul _ _
    calc ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ Q₁, CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 :=
          Finset.sum_le_sum fun χ _ => hper χ
      _ = CB ^ 2 * ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ CB ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) :=
          mul_le_mul_of_nonneg_left (hMV s) (by positivity)
  · intro s hs
    set Jc : Set ℝ := {τ : ℝ | H < |τ - s / 2|} with hJc
    have hJcm : MeasurableSet Jc :=
      measurableSet_lt measurable_const ((measurable_id.sub_const _).abs)
    let E : DirichletCharacter ℂ Q₁ → Set ℝ := fun χ =>
      Set.Icc (s / 2 - H) (s / 2 + H) ∩ {τ | ρ < ‖Bs χ τ‖}
    have hEm : ∀ χ, MeasurableSet (E χ) := fun χ =>
      measurableSet_Icc.inter (measurableSet_lt measurable_const (hBc χ).measurable.norm)
    have hEsub : ∀ χ, E χ ⊆ Set.Icc (s / 2 - H) (s / 2 - H + 2 * H) := fun χ => by
      have : s / 2 - H + 2 * H = s / 2 + H := by ring
      rw [this]; exact Set.inter_subset_left
    have hper : ∀ χ : DirichletCharacter ℂ Q₁,
        ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2 ≤
          CB ^ 2 * (∫ τ in Jc, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          CB ^ 2 * KM ^ 2 * (∫ τ in E χ, ‖Ns χ τ‖ ^ 2) := by
      intro χ
      have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms χ τ * Ns χ τ)
        ((hMc χ).mul (hNc χ)) _ (hMNb χ)
      let g : ℝ → ℝ := fun τ => wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2
      let f₁ : ℝ → ℝ := Jc.indicator (fun τ => CB ^ 2 * g τ)
      let f₂ : ℝ → ℝ := fun τ => ρ ^ 2 * g τ
      let f₃ : ℝ → ℝ := (E χ).indicator (fun τ => CB ^ 2 * KM ^ 2 * ‖Ns χ τ‖ ^ 2)
      have hi₁ : Integrable f₁ := (hint.const_mul _).indicator hJcm
      have hi₂ : Integrable f₂ := hint.const_mul _
      have hi₃ : Integrable f₃ := by
        dsimp [f₃]
        rw [integrable_indicator_iff (hEm χ)]
        have := hNc χ
        exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.inter_subset_left
      have hg0 : ∀ τ, 0 ≤ g τ := fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)
      have hpt : ∀ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2 ≤ f₁ τ + f₂ τ + f₃ τ := by
        intro τ
        have hw0 := wt_nonneg hT (s / 2) τ
        have hw1 := wt_le_one hT (s / 2) τ
        have hf₁0 : 0 ≤ f₁ τ := Set.indicator_nonneg (fun τ _ => mul_nonneg (by positivity) (hg0 τ)) τ
        have hf₂0 : 0 ≤ f₂ τ := mul_nonneg (by positivity) (hg0 τ)
        have hf₃0 : 0 ≤ f₃ τ := Set.indicator_nonneg (fun τ _ => by positivity) τ
        rw [hP χ τ, mul_pow]
        have hB2 : ‖Bs χ τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB χ τ) 2
        by_cases h1 : τ ∈ Jc
        · have hf1eq : f₁ τ = CB ^ 2 * g τ := Set.indicator_of_mem h1 _
          have h3 : 0 ≤ ‖Ms χ τ * Ns χ τ‖ ^ 2 := by positivity
          have : wt T (s / 2) τ * (‖Bs χ τ‖ ^ 2 * ‖Ms χ τ * Ns χ τ‖ ^ 2) ≤ f₁ τ := by
            rw [hf1eq]; dsimp [g]; nlinarith [mul_nonneg hw0 h3]
          linarith
        · have hJ : τ ∈ Set.Icc (s / 2 - H) (s / 2 + H) := by
            simp only [hJc, Set.mem_setOf_eq, not_lt] at h1
            rw [Set.mem_Icc]
            constructor <;> linarith [abs_le.mp h1]
          by_cases h2 : ‖Bs χ τ‖ ≤ ρ
          · have hρ2 : ‖Bs χ τ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
            have h3 : 0 ≤ ‖Ms χ τ * Ns χ τ‖ ^ 2 := by positivity
            have : wt T (s / 2) τ * (‖Bs χ τ‖ ^ 2 * ‖Ms χ τ * Ns χ τ‖ ^ 2) ≤ f₂ τ := by
              dsimp [f₂, g]; nlinarith [mul_nonneg hw0 h3]
            linarith
          · push Not at h2
            have hτE : τ ∈ E χ := ⟨hJ, h2⟩
            have hf3eq : f₃ τ = CB ^ 2 * KM ^ 2 * ‖Ns χ τ‖ ^ 2 := Set.indicator_of_mem hτE _
            have hτ : |τ| ≤ x ^ 3 := by
              rw [Set.mem_Icc] at hJ
              have hs' := abs_le.mp hs
              rw [abs_le]
              constructor <;> linarith
            have hM2 : ‖Ms χ τ‖ ^ 2 ≤ KM ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM χ τ hτ) 2
            have hN2 : 0 ≤ ‖Ns χ τ‖ ^ 2 := by positivity
            have : wt T (s / 2) τ * (‖Bs χ τ‖ ^ 2 * ‖Ms χ τ * Ns χ τ‖ ^ 2) ≤ f₃ τ := by
              rw [hf3eq, norm_mul, mul_pow]
              have e1 : ‖Bs χ τ‖ ^ 2 * (‖Ms χ τ‖ ^ 2 * ‖Ns χ τ‖ ^ 2) ≤
                  CB ^ 2 * (KM ^ 2 * ‖Ns χ τ‖ ^ 2) :=
                mul_le_mul hB2 (mul_le_mul_of_nonneg_right hM2 hN2) (by positivity) (by positivity)
              have e2 : 0 ≤ ‖Bs χ τ‖ ^ 2 * (‖Ms χ τ‖ ^ 2 * ‖Ns χ τ‖ ^ 2) := by positivity
              nlinarith [mul_le_mul_of_nonneg_right hw1 e2]
            linarith
      have hlhs : Integrable (fun τ => wt T (s / 2) τ * ‖P χ τ‖ ^ 2) := by
        refine Integrable.mono' ((hi₁.add hi₂).add hi₃) ?_ (Filter.Eventually.of_forall fun τ => ?_)
        · have hPm : AEStronglyMeasurable (fun τ => ‖P χ τ‖ ^ 2) volume := by
            have : (fun τ => ‖P χ τ‖ ^ 2) = fun τ => (‖Bs χ τ‖ * ‖Ms χ τ * Ns χ τ‖) ^ 2 := by
              funext τ; rw [hP χ τ]
            rw [this]
            have := hBc χ; have := hMc χ; have := hNc χ
            exact (Continuous.aestronglyMeasurable (by fun_prop))
          exact (continuous_wt hT (s / 2)).aestronglyMeasurable.mul hPm
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_nonneg hT _ _) (by positivity))]
          exact hpt τ
      calc ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2 ≤ ∫ τ, (f₁ τ + f₂ τ + f₃ τ) :=
            integral_mono hlhs ((hi₁.add hi₂).add hi₃) hpt
        _ = (∫ τ, f₁ τ) + (∫ τ, f₂ τ) + ∫ τ, f₃ τ := by
            have hi12 : Integrable (fun τ => f₁ τ + f₂ τ) := hi₁.add hi₂
            rw [integral_add hi12 hi₃, integral_add hi₁ hi₂]
        _ = CB ^ 2 * (∫ τ in Jc, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
            ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
            CB ^ 2 * KM ^ 2 * (∫ τ in E χ, ‖Ns χ τ‖ ^ 2) := by
            dsimp [f₁, f₂, f₃, g]
            rw [integral_indicator hJcm, integral_const_mul, integral_const_mul,
              integral_indicator (hEm χ), integral_const_mul]
    calc ∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖P χ τ‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ Q₁,
            (CB ^ 2 * (∫ τ in Jc, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
              ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
              CB ^ 2 * KM ^ 2 * (∫ τ in E χ, ‖Ns χ τ‖ ^ 2)) :=
          Finset.sum_le_sum fun χ _ => hper χ
      _ = CB ^ 2 * (∑ χ : DirichletCharacter ℂ Q₁, ∫ τ in Jc, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          ρ ^ 2 * (∑ χ : DirichletCharacter ℂ Q₁, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          CB ^ 2 * KM ^ 2 * (∑ χ : DirichletCharacter ℂ Q₁, ∫ τ in E χ, ‖Ns χ τ‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ CB ^ 2 * (304 * (T / H) ^ 3 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
          ρ ^ 2 * (80 * (Q₁.totient : ℝ) * (T + (U : ℝ) / (Q₁ : ℝ)) * S) +
          CB ^ 2 * KM ^ 2 * KN := by
          have h1 := mul_le_mul_of_nonneg_left (hTail s) (sq_nonneg CB)
          have h2 := mul_le_mul_of_nonneg_left (hMV s) (sq_nonneg ρ)
          have h3 := mul_le_mul_of_nonneg_left
            (hLS (s / 2 - H) E hEm hEsub (hExc s)) (by positivity : 0 ≤ CB ^ 2 * KM ^ 2)
          linarith

end KcShift148.Major
