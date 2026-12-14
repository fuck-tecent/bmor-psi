import Conjectures.Goldbach.RefinedChenCount17693.DuetHighMove
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHigh

/-!
SPDX-License-Identifier: Apache-2.0

Use the common factorization and spectral estimates for the ordered pair.
The only new input to the final window bound is the two-prime rectangle.
The spectral estimate is that of qswsw, Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/WeakChenLi2026S1SieveLower
-/
namespace DuetBox
open Goldbach.Dyadic2k.HighModulus

theorem high (hgrh : DirichletGRH) (J A : ℕ) : High J A :=
  high_of_good hgrh
    (WangS1.Pay565.good (WeakChenS1.Geo.complete_of_single WeakChenS1.Geo.single_input)) J A

end DuetBox
