import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.PartiallyDischargedMain
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Circuits.BravermanDepth22Theorem

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.MainWithMRTInputs

-/

namespace OAI

namespace TwoPointCorrelations

theorem liouvilleLogSaving_of_mrt (hMRT : MRTLiouvilleShortInput) : LiouvilleLogSaving :=
  liouvilleLogSaving_of_circuit_mrt bravermanDepth22Input hMRT

theorem binaryCorrectedElliott_of_mrt (hMRT : MRTShortExponentialInput) : BinaryCorrectedElliott :=
  binaryCorrectedElliott_of_circuit_mrt bravermanDepth22Input hMRT

theorem affineCorrectedElliott_of_mrt (hMRT : MRTShortExponentialInput) : AffineCorrectedElliott :=
  affineCorrectedElliott_of_circuit_mrt bravermanDepth22Input hMRT

end TwoPointCorrelations

end OAI
