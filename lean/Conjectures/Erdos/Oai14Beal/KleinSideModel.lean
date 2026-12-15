import Conjectures.Erdos.Oai14Beal.KleinExpressions
import Conjectures.Erdos.Oai14Beal.KleinPart02

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Phys
open Pack

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm := by
  exact (Form.ext (E.equal (ternary 44 80) (env (vec v)) Quartic.d246 Quartic.d59 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d264 Quartic.d133 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d265 Quartic.d266 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d270 Quartic.d271 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d272 Quartic.d57 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d273 Quartic.d274 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d284 Quartic.d285 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d286 Quartic.d288 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d289 Quartic.d290 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d295 Quartic.d296 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d301 Quartic.d302 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d318 Quartic.d319 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d320 Quartic.d322 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d327 Quartic.d328 (by decide +kernel)) (E.equal (ternary 44 80) (env (vec v)) Quartic.d333 Quartic.d335 (by decide +kernel)))

end OAI.NumberTheory.Beal.Klein.Phys
end
