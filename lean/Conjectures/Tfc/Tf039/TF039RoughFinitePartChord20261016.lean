import Conjectures.Tfc.Tf039.AlphaZeroCriticalFatou
import Conjectures.Tfc.Tf039.CriticalProfileFiniteForm
import Conjectures.Tfc.Tf039.TF039FullM1CaptureBridge20261016
import Conjectures.Tfc.Tf039.TF039RoughFiniteAlpha20261016
import Conjectures.Tfc.Tf039.TF039RoughReconstruction20261016

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.TF039Section5Draft20261016

open CriticalAlphaZeroFullM1FinitePart20261013

private theorem finiteNearForm_of_pairEnergy_slope_below
    {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : FullUnitDensity rho) {L : ℝ}
    (hLower : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      L ≤ (CriticalProfile.rieszDensityEnergy N alpha rho - 1) / alpha) :
    CriticalProfile.FiniteNearForm rho := by
  have hNreal : (0 : ℝ) < N := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hclass : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho)).1 hrho
  let A : ℝ → ℝ := fun alpha =>
    (AlphaZero.kernelMassFactor N alpha - 1) / alpha +
      (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho
  let C : ℝ → ℝ := fun alpha => rieszConstant N alpha / (2 * alpha)
  let A0 : ℝ := AlphaZero.firstCoefficient N +
    (1 / AlphaZero.sphereCoefficient N) * AlphaZero.farCorrelationIntegral 0 rho
  let C0 : ℝ := (1 / AlphaZero.sphereCoefficient N) / 2
  have hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 A0) := by
    simpa only [A, A0] using
      (AlphaZero.kernelMassFactor_first_order hN).add
        ((AlphaZero.rieszConstant_div_alpha_tendsto hN).mul
          (CriticalProfile.full_class_far_tendsto hN (p := (2 : ℝ))
            (by norm_num) hclass))
  have hC : Tendsto C (𝓝[>] (0 : ℝ)) (𝓝 C0) := by
    have h := (AlphaZero.rieszConstant_div_alpha_tendsto hN).div_const 2
    have heq : C = fun alpha : ℝ => (rieszConstant N alpha / alpha) / 2 := by
      funext alpha
      dsimp only [C]
      rw [mul_comm 2 alpha, div_mul_eq_div_div]
    simpa only [heq, C0] using h
  have hCpos : 0 < C0 := by
    dsimp only [C0]
    exact div_pos (div_pos one_pos (AlphaZero.sphereCoefficient_pos hN)) two_pos
  have hAupper : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), A alpha < A0 + 1 :=
    hA.eventually (Iio_mem_nhds (by linarith : A0 < A0 + 1))
  have hClower : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), C0 / 2 < C alpha :=
    hC.eventually (Ioi_mem_nhds (half_lt_self hCpos))
  have hWindow : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      alpha ≤ AlphaZero.alphaZeroWindow N (2 : ℝ) := by
    have hw := AlphaZero.alphaZeroWindow_pos hN (by norm_num : (1 : ℝ) < 2)
    exact ((gt_mem_nhds hw).filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => h.le)
  have hNearBound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      AlphaZero.nearTranslationIntegral alpha rho ≤
        (A0 + 1 - L) / (C0 / 2) := by
    filter_upwards [hLower, hAupper, hClower, hWindow,
      self_mem_nhdsWithin] with alpha hLow hAu hCl hw ha
    have haN : alpha < (N : ℝ) :=
      hw.trans_lt (AlphaZero.alphaZeroWindow_lt_N hN (by norm_num : (1 : ℝ) < 2))
    have hparams := AlphaZero.zeroParameters_isAdmissible hN
      (by norm_num : (1 : ℝ) < 2) le_rfl ha hw
    have hId :=
      (AlphaZero.pairEnergy_first_order_identity hN ha haN hrho.memLp_two
        (hclass.riesz_pair_integrable hparams)).2
    have hEq :
        (CriticalProfile.rieszDensityEnergy N alpha rho - 1) / alpha =
          A alpha - C alpha * AlphaZero.nearTranslationIntegral alpha rho := by
      dsimp only [CriticalProfile.rieszDensityEnergy, A, C]
      rw [hrho.square] at hId
      simp only [mul_one] at hId
      calc
        _ = (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
            (rieszConstant N alpha / (2 * alpha)) *
              AlphaZero.nearTranslationIntegral alpha rho +
            (rieszConstant N alpha / alpha) *
              AlphaZero.farCorrelationIntegral alpha rho := hId
        _ = _ := by ring
    have hHnonneg := AlphaZero.nearTranslationIntegral_nonneg alpha rho
    have hprod : (C0 / 2) * AlphaZero.nearTranslationIntegral alpha rho ≤
        A0 + 1 - L := by
      calc
        _ ≤ C alpha * AlphaZero.nearTranslationIntegral alpha rho :=
          mul_le_mul_of_nonneg_right hCl.le hHnonneg
        _ ≤ A alpha - L := by linarith only [hEq, hLow]
        _ ≤ A0 + 1 - L := by linarith only [hAu]
    apply (le_div_iff₀ (half_pos hCpos)).2
    nlinarith only [hprod]
  let alpha : ℕ → ℝ := fun n => ((N : ℝ) / 2) * (1 / ((n : ℝ) + 1))
  have haPos (n : ℕ) : 0 < alpha n := by
    dsimp only [alpha]
    exact mul_pos (half_pos hNreal) (one_div_pos.mpr (by positivity))
  have haN (n : ℕ) : alpha n < (N : ℝ) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one hn).mpr (by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)
    calc
      alpha n ≤ (N : ℝ) / 2 := by
        dsimp only [alpha]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hinv (half_pos hNreal).le
      _ < (N : ℝ) := half_lt_self hNreal
  have haZero : Tendsto alpha atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun n : ℕ =>
      ((N : ℝ) / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ))
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((N : ℝ) / 2)
  have haRight : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨haZero, Eventually.of_forall haPos⟩
  have hConstant : Tendsto (fun _ : ℕ => massL2 (rho - rho)) atTop
      (𝓝 (0 : ℝ)) := by
    have hzero : massL2 (rho - rho) = (0 : ℝ) := by
      simp [massL2]
    simpa only [hzero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
  have hFatou := AlphaZero.critical_near_fatou_of_unit_density_limit hN
    haZero haPos haN
    (fun _ => ⟨hrho.memLp_two, hrho.square⟩)
    hrho.memLp_two hrho.square hConstant
  have hBoundSequence : ∀ᶠ n in atTop,
      AlphaZero.extendedNearTranslationIntegral (alpha n) rho ≤
        ENNReal.ofReal ((A0 + 1 - L) / (C0 / 2)) := by
    have hNearEvent : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
        AlphaZero.nearTranslationIntegral alpha rho ≤
          (A0 + 1 - L) / (C0 / 2) := hNearBound
    have hSeqEvent : ∀ᶠ n in atTop,
        AlphaZero.nearTranslationIntegral (alpha n) rho ≤
          (A0 + 1 - L) / (C0 / 2) :=
      haRight.eventually hNearEvent
    filter_upwards [hSeqEvent] with n hn
    rw [← AlphaZero.nearTranslationIntegral_ofReal_eq hN (haPos n) (haN n)
      hrho.memLp_two]
    exact ENNReal.ofReal_le_ofReal hn
  have hLiminf :
      liminf (fun n => AlphaZero.extendedNearTranslationIntegral (alpha n) rho)
        atTop ≤ ENNReal.ofReal ((A0 + 1 - L) / (C0 / 2)) :=
    liminf_le_of_frequently_le' hBoundSequence.frequently
  have hFinite : AlphaZero.extendedNearTranslationIntegral 0 rho ≠ ⊤ :=
    ne_of_lt ((hFatou.trans hLiminf).trans_lt ENNReal.ofReal_lt_top)
  exact (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top
    hrho.memLp_two).2 hFinite


private theorem finitePart_chord_of_eventual_pairEnergy_chord
    {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 g : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (hg : FullUnitDensity g)
    (hn0 : CriticalProfile.FiniteNearForm rho0)
    (hn1 : CriticalProfile.FiniteNearForm rho1)
    (hng : CriticalProfile.FiniteNearForm g)
    {theta : ℝ}
    (hChord : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      (1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
        theta * CriticalProfile.rieszDensityEnergy N alpha rho1 ≤
          CriticalProfile.rieszDensityEnergy N alpha g) :
    (1 - theta) * AlphaZero.criticalForm rho0 +
      theta * AlphaZero.criticalForm rho1 ≤ AlphaZero.criticalForm g := by
  have hc0 : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho0 := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho0)).1 h0
  have hc1 : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho1 := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho1)).1 h1
  have hcg : CriticalProfile.DensityClass N (2 / (2 : ℝ)) g := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := g)).1 hg
  have hlim0 : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho0)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hc0 hn0
  have hlim1 : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho1)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hc1 hn1
  have hlimg : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha g - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm g)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hcg hng
  have hQuotient : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      (1 - theta) *
          ((CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha) +
        theta *
          ((CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha) ≤
        (CriticalProfile.rieszDensityEnergy N alpha g - 1) / alpha := by
    filter_upwards [hChord, self_mem_nhdsWithin] with alpha hC ha
    calc
      (1 - theta) *
          ((CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha) +
          theta *
            ((CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha) =
          ((1 - theta) *
              (CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) +
            theta * (CriticalProfile.rieszDensityEnergy N alpha rho1 - 1)) /
              alpha := by ring
      _ ≤ (CriticalProfile.rieszDensityEnergy N alpha g - 1) / alpha :=
        div_le_div_of_nonneg_right (by nlinarith only [hC]) ha.le
  have hWeighted : Tendsto (fun alpha : ℝ =>
      (1 - theta) *
          ((CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha) +
        theta *
          ((CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - theta) * AlphaZero.criticalForm rho0 +
        theta * AlphaZero.criticalForm rho1)) := by
    exact (hlim0.const_mul (1 - theta)).add (hlim1.const_mul theta)
  exact le_of_tendsto_of_tendsto hWeighted hlimg hQuotient

/- The only extra input is the literal positive-alpha chord. The final
public heads discharge it from the separately accepted finite-alpha theorem. -/
private theorem roughCurve_section5_of_finiteAlpha_chord
    {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (_hc0 : CriticalProfile.CenteredRadial rho0)
    (_hc1 : CriticalProfile.CenteredRadial rho1)
    {v0 v1 : ℝ}
    (hv0 : fullFinitePart rho0 = (v0 : WithBot ℝ))
    (hv1 : fullFinitePart rho1 = (v1 : WithBot ℝ))
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1)
    (hChord : ∀ alpha : ℝ, 0 < alpha → alpha < (N : ℝ) →
      (1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
        theta * CriticalProfile.rieszDensityEnergy N alpha rho1 ≤
          CriticalProfile.rieszDensityEnergy N alpha
            (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta)) :
    CriticalProfile.FiniteNearForm
        (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta) ∧
      (1 - theta) * v0 + theta * v1 ≤
        finitePartValue
          (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta) := by
  let g : Profile N :=
    TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta
  have hg : FullUnitDensity g :=
    (TF039RoughReconstruction20261016.roughCurve_fullM1 hN h0 h1 htheta).1
  have hn0 : CriticalProfile.FiniteNearForm rho0 :=
    (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top
      h0.memLp_two).2 (finite_near_of_real_value hv0)
  have hn1 : CriticalProfile.FiniteNearForm rho1 :=
    (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top
      h1.memLp_two).2 (finite_near_of_real_value hv1)
  have hc0 : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho0 := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho0)).1 h0
  have hc1 : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho1 := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho1)).1 h1
  have hE0 : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho0)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hc0 hn0
  have hE1 : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho1)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hc1 hn1
  let L : ℝ := (1 - theta) * AlphaZero.criticalForm rho0 +
    theta * AlphaZero.criticalForm rho1
  have hWeighted : Tendsto (fun alpha : ℝ =>
      (1 - theta) *
          ((CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha) +
        theta *
          ((CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    exact (hE0.const_mul (1 - theta)).add (hE1.const_mul theta)
  have hWeightedLow : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      L - 1 ≤
        (1 - theta) *
            ((CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha) +
          theta *
            ((CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha) :=
    (hWeighted.eventually (Ioi_mem_nhds (by linarith : L - 1 < L))).mono
      (fun _ h => h.le)
  have hNreal : (0 : ℝ) < N := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hAlphaN : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNreal).filter_mono nhdsWithin_le_nhds
  have hChordEvent : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      (1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
        theta * CriticalProfile.rieszDensityEnergy N alpha rho1 ≤
          CriticalProfile.rieszDensityEnergy N alpha g := by
    filter_upwards [self_mem_nhdsWithin, hAlphaN] with alpha ha haN
    exact hChord alpha ha haN
  have hSlopeBelow : ∀ᶠ alpha in 𝓝[>] (0 : ℝ),
      L - 1 ≤
        (CriticalProfile.rieszDensityEnergy N alpha g - 1) / alpha := by
    filter_upwards [hWeightedLow, hChordEvent, self_mem_nhdsWithin]
      with alpha hLow hC ha
    have hNum :
        (1 - theta) * (CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) +
          theta * (CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) ≤
            CriticalProfile.rieszDensityEnergy N alpha g - 1 := by
      nlinarith only [hC]
    calc
      L - 1 ≤
          (1 - theta) *
              ((CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) / alpha) +
            theta *
              ((CriticalProfile.rieszDensityEnergy N alpha rho1 - 1) / alpha) := hLow
      _ = ((1 - theta) * (CriticalProfile.rieszDensityEnergy N alpha rho0 - 1) +
            theta * (CriticalProfile.rieszDensityEnergy N alpha rho1 - 1)) /
              alpha := by ring
      _ ≤ (CriticalProfile.rieszDensityEnergy N alpha g - 1) / alpha :=
        div_le_div_of_nonneg_right hNum ha.le
  have hng : CriticalProfile.FiniteNearForm g :=
    finiteNearForm_of_pairEnergy_slope_below hN hg hSlopeBelow
  have hFormChord :
      (1 - theta) * AlphaZero.criticalForm rho0 +
        theta * AlphaZero.criticalForm rho1 ≤ AlphaZero.criticalForm g :=
    finitePart_chord_of_eventual_pairEnergy_chord hN h0 h1 hg
      hn0 hn1 hng hChordEvent
  have hV0 : AlphaZero.criticalForm rho0 = v0 := by
    apply WithBot.coe_injective
    exact (fullFinitePart_eq_criticalForm_of_integrable hN hn0).symm.trans hv0
  have hV1 : AlphaZero.criticalForm rho1 = v1 := by
    apply WithBot.coe_injective
    exact (fullFinitePart_eq_criticalForm_of_integrable hN hn1).symm.trans hv1
  have hngFinite : AlphaZero.extendedNearTranslationIntegral 0 g ≠ ⊤ :=
    (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top
      hg.memLp_two).1 hng
  have hVG : AlphaZero.criticalForm g = finitePartValue g := by
    apply WithBot.coe_injective
    calc
      (AlphaZero.criticalForm g : WithBot ℝ) = fullFinitePart g :=
        (fullFinitePart_eq_criticalForm_of_integrable hN hng).symm
      _ = (finitePartValue g : WithBot ℝ) := by
        simp only [fullFinitePart, if_neg hngFinite]
  constructor
  · exact hng
  · simpa only [hV0, hV1, hVG] using hFormChord

end TfcTf000.TF039Section5Draft20261016

namespace TfcTf000.TF039RoughEnergy20261016

open CriticalAlphaZeroFullM1FinitePart20261013

theorem roughCurve_finiteNearForm_of_finite_endpoints
    {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1)
    {v0 v1 : ℝ}
    (hv0 : fullFinitePart rho0 = (v0 : WithBot ℝ))
    (hv1 : fullFinitePart rho1 = (v1 : WithBot ℝ))
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    CriticalProfile.FiniteNearForm
      (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta) := by
  have hChord : ∀ alpha : ℝ, 0 < alpha → alpha < (N : ℝ) →
      (1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
        theta * CriticalProfile.rieszDensityEnergy N alpha rho1 ≤
          CriticalProfile.rieszDensityEnergy N alpha
            (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta) := by
    intro alpha ha haN
    exact TF039RoughFiniteAlpha20261016.roughCurve_finiteAlpha_chord
      hN ha haN h0 h1 hc0 hc1 htheta
  exact (TF039Section5Draft20261016.roughCurve_section5_of_finiteAlpha_chord
    hN h0 h1 hc0 hc1 hv0 hv1 htheta hChord).1

theorem roughCurve_finitePart_chord
    {N : ℕ} (hN : 1 ≤ N) {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1)
    {v0 v1 : ℝ}
    (hv0 : fullFinitePart rho0 = (v0 : WithBot ℝ))
    (hv1 : fullFinitePart rho1 = (v1 : WithBot ℝ))
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    (1 - theta) * v0 + theta * v1 ≤
      finitePartValue
        (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta) := by
  have hChord : ∀ alpha : ℝ, 0 < alpha → alpha < (N : ℝ) →
      (1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
        theta * CriticalProfile.rieszDensityEnergy N alpha rho1 ≤
          CriticalProfile.rieszDensityEnergy N alpha
            (TF039RoughReconstruction20261016.roughCurve rho0 rho1 theta) := by
    intro alpha ha haN
    exact TF039RoughFiniteAlpha20261016.roughCurve_finiteAlpha_chord
      hN ha haN h0 h1 hc0 hc1 htheta
  exact (TF039Section5Draft20261016.roughCurve_section5_of_finiteAlpha_chord
    hN h0 h1 hc0 hc1 hv0 hv1 htheta hChord).2

end TfcTf000.TF039RoughEnergy20261016
