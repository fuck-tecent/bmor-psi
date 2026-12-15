import Conjectures.Erdos.Oai14Beal.KleinExpressions

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Form
open Pack

variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u v : Vec ℝ)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma pair_change_ax :
    (((A.pull X).scale g).pair u v).a.x =
      ((X.transpose * A.pair (X.mulVec u) (X.mulVec v) * X).scale g).a.x :=
  (E.equal sharedTensorPlan (env (form A ++ vec u ++ vec v ++ mat X ++ [g])) Quartic.d399 Quartic.d422 (by decide +kernel))

end OAI.NumberTheory.Beal.Klein.Form
end
