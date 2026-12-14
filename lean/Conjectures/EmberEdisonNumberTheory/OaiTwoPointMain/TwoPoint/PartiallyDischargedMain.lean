import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.ConditionalMain
import Conjectures.Erdos.EpsMrtShortExponential

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.PartiallyDischargedMain

-/

namespace OAI

namespace TwoPointCorrelations

theorem liouvilleLogSaving_of_circuit_mrt (hBr : BravermanDepth22Input)
    (hMRT : MRTLiouvilleShortInput) : LiouvilleLogSaving :=
  conditional_liouvilleLogSaving modFiveThetaInput hBr primeReciprocalInput hMRT

theorem binaryCorrectedElliott_of_circuit_mrt (hBr : BravermanDepth22Input)
    (hMRT : MRTShortExponentialInput) : BinaryCorrectedElliott :=
  conditional_binaryCorrectedElliott modFiveThetaInput hBr primeReciprocalInput hMRT

theorem affineCorrectedElliott_of_circuit_mrt (hBr : BravermanDepth22Input)
    (hMRT : MRTShortExponentialInput) : AffineCorrectedElliott :=
  conditional_affineCorrectedElliott modFiveThetaInput hBr primeReciprocalInput hMRT

end TwoPointCorrelations

end OAI
