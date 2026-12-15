import Mathlib
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B005
import Conjectures.Goldbach.BealFourBox.B014
import Conjectures.Goldbach.BealFourBox.C000
import Conjectures.Goldbach.BealFourBox.C002
import Conjectures.Goldbach.BealFourBox.C004
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.R003
import Conjectures.Goldbach.BealFourBox.R004
import Conjectures.Goldbach.BealFourBox.T005
import Conjectures.Goldbach.BealFourBox.W001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Calibration.Calibrate
section
namespace OAI.NumberTheory.Beal.Calibration
theorem calibrate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Cone.Costs] [Bose] [Profiles] [JetAPI K]
    (s : Spectral.Input K) (P : WindowPrice.GHZSystem K) : Calibrated s P.C := by
  have : Degree.SegreTheory := Degree.segreTheory
  exact Tree.calibrate s P.C
    (Width.of_saturated P (fun Z h => Segre.saturated P Z h))
    (sweepUpper K P) (movesAPI s) (polar s P) (taper P s)
end OAI.NumberTheory.Beal.Calibration
end
