import Conjectures.ArxivProblems.UniqueModulus.FormalReductionSmall

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Certificates
namespace Research.Modulus.Small

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem three_labels : emptyRange 2 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem four_labels : emptyRange 3 8 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem five_labels_A : emptyRange 4 16 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem five_labels_B : emptyRange 4 22 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem five_labels_C : emptyRange 4 25 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem five_labels_29 : emptyRange 4 29 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem fifth_28 : classified 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem fifth_30 : classified 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem fifth_31 : classified 31 = true := by decide +kernel

end Research.Modulus.Small
end
