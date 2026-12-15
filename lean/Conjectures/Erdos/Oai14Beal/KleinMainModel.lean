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

private def modelPlan (d : ℕ) : Plan :=
  ⟨[deg d, skip [1], deg 44, deg 44, skip [3,0,1,1]], 2^80⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s) := by
  exact (Form.ext (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d139 Quartic.d123 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d159 Quartic.d160 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d161 Quartic.d162 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d166 Quartic.d167 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d168 Quartic.d169 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d170 Quartic.d171 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d181 Quartic.d182 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d183 Quartic.d184 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d185 Quartic.d186 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d191 Quartic.d196 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d201 Quartic.d202 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d218 Quartic.d220 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d221 Quartic.d224 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d229 Quartic.d232 (by decide +kernel)) (E.equal (modelPlan 4) (env (r :: s :: vec v)) Quartic.d237 Quartic.d241 (by decide +kernel)))

end OAI.NumberTheory.Beal.Klein.Phys
end
