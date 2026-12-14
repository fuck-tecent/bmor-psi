import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41Knots
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q41LD
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29Checks

namespace PrimeAP.Q41Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 41 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 41 PrimeAP.Q41Knots.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 41 PrimeAP.Q41Knots.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 41 PrimeAP.Q41Knots.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 41 PrimeAP.Q41Knots.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 41 PrimeAP.Q41Knots.knots (PrimeAP.regTable3 hm) 1024 121 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 41 PrimeAP.Q41Knots.knots (PrimeAP.regTable3 hm) 0 1145 :=
  (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 (page_join3 pg3 pg4)))

private theorem scalar : ScalarFits3 41 :=
  scalarFits_transfer (q1 := 29) (q2 := 41) rfl rfl rfl (by decide) PrimeAP.Q29Checks.scalar

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 0 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨(), by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 41 0 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 4 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 41 4 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 8 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 41 8 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 12 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 41 12 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl3_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl4_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 16 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl3_box.1, by decide +kernel⟩

private theorem sl4 : ClassRangeOK3 41 16 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl4_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl5_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 20 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl4_box.1, by decide +kernel⟩

private theorem sl5 : ClassRangeOK3 41 20 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl5_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl6_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 24 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl5_box.1, by decide +kernel⟩

private theorem sl6 : ClassRangeOK3 41 24 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl6_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl7_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 28 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl6_box.1, by decide +kernel⟩

private theorem sl7 : ClassRangeOK3 41 28 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl7_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl8_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 32 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl7_box.1, by decide +kernel⟩

private theorem sl8 : ClassRangeOK3 41 32 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl8_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl9_box : PSigma (fun _ : Unit => verifyPrecompSlice3 41 36 4 PrimeAP.Q41Knots.knots PrimeAP.Q41Part.chunks PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 = true) :=
  ⟨sl8_box.1, by decide +kernel⟩

private theorem sl9 : ClassRangeOK3 41 36 4 :=
  verifyPrecompSlice3_sound (q := 41) hm (by decide) scalar PrimeAP.Q41Knots.knots pg_all PrimeAP.Q41Part.chunks PrimeAP.Q41Part.chunks_ok PrimeAP.Q41LA.L2 PrimeAP.Q41LB.L3 PrimeAP.Q41LC.L4 PrimeAP.Q41LD.L5 PrimeAP.Q41LC.L6 PrimeAP.Q41LD.L7 PrimeAP.Q41LA.L2_valid PrimeAP.Q41LB.L3_valid PrimeAP.Q41LC.L4_valid PrimeAP.Q41LD.L5_valid PrimeAP.Q41LC.L6_valid PrimeAP.Q41LD.L7_valid sl9_box.2

theorem checked : ∀ a < 41, a.Coprime 41 → ∀ i < PrimeAP.cellCount 41, checked3 41 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3) sl4) sl5) sl6) sl7) sl8) sl9)

end PrimeAP.Q41Checks
