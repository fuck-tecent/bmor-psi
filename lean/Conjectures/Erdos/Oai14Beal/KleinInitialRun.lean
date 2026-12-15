import Conjectures.Erdos.Oai14Beal.KleinPart02

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Klein/InitialRun.lean -/
section
namespace OAI.NumberTheory.Beal.Klein.Initial

noncomputable def fast : Config → Bool :=
  Config.check

theorem same : fast = Config.check := by rfl

set_option maxHeartbeats 100000000 in
theorem checked : Checked := by
  unfold Checked
  rw [← same]
  decide +kernel

end OAI.NumberTheory.Beal.Klein.Initial

end
