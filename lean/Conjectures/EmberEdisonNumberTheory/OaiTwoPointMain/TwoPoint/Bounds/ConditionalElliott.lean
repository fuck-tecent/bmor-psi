import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Bounds.ConditionalComplexCore
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Bounds.PositiveNormalization
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Bounds.ProgressionDeduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Bounds.ConditionalElliott

-/

namespace OAI

namespace TwoPointCorrelations

theorem conditional_unshiftedCorrectedElliott (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) : UnshiftedCorrectedElliott := by
  intro f g hfm hgm hf hg hnp h hh
  have hnp' : UniformlyNonpretentious (positiveNormalization f) ∨
      UniformlyNonpretentious (positiveNormalization g) :=
    hnp.imp (fun hn => hn.positiveNormalization hf) (fun hn => hn.positiveNormalization hg)
  have hc := conditional_complex_positive_core hP hBr hM hMRT
    hfm.positiveNormalization hgm.positiveNormalization
    (positiveNormalization_norm hf) (positiveNormalization_norm hg) hnp' h hh
  simpa only [positiveNormalization_prefix, correlationSum_eq_positivePrefix] using hc

theorem conditional_binaryCorrectedElliott (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) : BinaryCorrectedElliott :=
  (conditional_unshiftedCorrectedElliott hP hBr hM hMRT).binary

theorem conditional_affineCorrectedElliott (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) : AffineCorrectedElliott :=
  (conditional_binaryCorrectedElliott hP hBr hM hMRT).affine

end TwoPointCorrelations

end OAI
