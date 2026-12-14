import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29Knots
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29LC

namespace PrimeAP.Q29Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 29 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 29 PrimeAP.Q29Knots.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 29 PrimeAP.Q29Knots.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 29 PrimeAP.Q29Knots.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 29 PrimeAP.Q29Knots.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 29 PrimeAP.Q29Knots.knots (PrimeAP.regTable3 hm) 1024 121 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 29 PrimeAP.Q29Knots.knots (PrimeAP.regTable3 hm) 0 1145 :=
  (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 (page_join3 pg3 pg4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def scalar_box : PSigma (fun _ : Unit => verifyScalarChunks3 29 PrimeAP.Q29Part.chunks = true) :=
  ⟨(), by decide +kernel⟩

theorem scalar : ScalarFits3 29 :=
  verifyScalarChunks3_sound (q := 29) hm (by decide) PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok scalar_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 0 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨scalar_box.1, by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 29 0 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 4 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 29 4 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 8 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 29 8 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 12 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 29 12 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl3_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl4_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 16 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨sl3_box.1, by decide +kernel⟩

private theorem sl4 : ClassRangeOK3 29 16 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl4_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl5_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 20 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨sl4_box.1, by decide +kernel⟩

private theorem sl5 : ClassRangeOK3 29 20 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl5_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl6_box : PSigma (fun _ : Unit => verifyPrecompSlice3 29 24 4 PrimeAP.Q29Knots.knots PrimeAP.Q29Part.chunks PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 = true) :=
  ⟨sl5_box.1, by decide +kernel⟩

private theorem sl6 : ClassRangeOK3 29 24 4 :=
  verifyPrecompSlice3_sound (q := 29) hm (by decide) scalar PrimeAP.Q29Knots.knots pg_all PrimeAP.Q29Part.chunks PrimeAP.Q29Part.chunks_ok PrimeAP.Q29LA.L2 PrimeAP.Q29LB.L3 PrimeAP.Q29LB.L4 PrimeAP.Q29LC.L5 PrimeAP.Q29LC.L6 PrimeAP.Q29LC.L7 PrimeAP.Q29LA.L2_valid PrimeAP.Q29LB.L3_valid PrimeAP.Q29LB.L4_valid PrimeAP.Q29LC.L5_valid PrimeAP.Q29LC.L6_valid PrimeAP.Q29LC.L7_valid sl6_box.2

theorem checked : ∀ a < 29, a.Coprime 29 → ∀ i < PrimeAP.cellCount 29, checked3 29 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3) sl4) sl5) sl6)

end PrimeAP.Q29Checks
