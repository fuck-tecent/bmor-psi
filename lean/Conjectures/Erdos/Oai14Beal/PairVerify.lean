import Conjectures.Erdos.Oai14Beal.EdwardsPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Pair/Verify.lean -/
section
section
namespace OAI.NumberTheory.Beal.Pair.Ranges

set_option maxHeartbeats 100000000 in

theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

end OAI.NumberTheory.Beal.Pair.Ranges

end
end
