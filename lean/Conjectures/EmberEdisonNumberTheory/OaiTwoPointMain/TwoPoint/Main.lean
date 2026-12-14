import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.MainWithMRTInputs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Main

-/

namespace OAI

namespace TwoPointCorrelations

theorem liouvilleLogSaving : LiouvilleLogSaving :=
  liouvilleLogSaving_of_mrt mrtLiouvilleShortInput

theorem binaryCorrectedElliott : BinaryCorrectedElliott :=
  binaryCorrectedElliott_of_mrt mrtShortExponentialInput

theorem affineCorrectedElliott : AffineCorrectedElliott :=
  affineCorrectedElliott_of_mrt mrtShortExponentialInput

end TwoPointCorrelations

end OAI
