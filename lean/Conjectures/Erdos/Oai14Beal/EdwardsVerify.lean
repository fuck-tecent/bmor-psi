import Conjectures.Erdos.Oai14Beal.EdwardsPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Edwards/Verify.lean -/
section
section

namespace OAI.NumberTheory.Beal.Edwards.Search

set_option maxHeartbeats 3000000 in

theorem zero_verified : loop 300 (fun i => zeroCase (i+1)) = true := by decide +kernel

theorem nonzero_verified : loop 768 (fun i => nonzeroCase (i+1)) = true := by decide +kernel

end OAI.NumberTheory.Beal.Edwards.Search

end
end
