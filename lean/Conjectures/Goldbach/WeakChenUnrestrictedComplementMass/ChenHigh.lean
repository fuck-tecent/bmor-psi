import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighMove
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Transform
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Estimate
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Error

/-!
SPDX-License-Identifier: Apache-2.0

Uniform high-modulus saving for a prime-product box. The spectral input is
the same one as in qswsw's WeakChenLi2026S1SieveLower/Assembly.lean,
Goldbach-Proofs (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/WeakChenLi2026S1SieveLower
-/
namespace ChenBox
open Goldbach.Dyadic2k.HighModulus

theorem high (hgrh : DirichletGRH) (J A : ℕ) : High J A :=
  high_of_good hgrh
    (WangS1.Pay565.good (WeakChenS1.Geo.complete_of_single WeakChenS1.Geo.single_input)) J A

end ChenBox
