import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43Knots
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q43LD
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q29Checks

namespace PrimeAP.Q43Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 43 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 43 PrimeAP.Q43Knots.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 43 PrimeAP.Q43Knots.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 43 PrimeAP.Q43Knots.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 43 PrimeAP.Q43Knots.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 43 PrimeAP.Q43Knots.knots (PrimeAP.regTable3 hm) 1024 121 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 43 PrimeAP.Q43Knots.knots (PrimeAP.regTable3 hm) 0 1145 :=
  (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 (page_join3 pg3 pg4)))

private theorem scalar : ScalarFits3 43 :=
  scalarFits_transfer (q1 := 29) (q2 := 43) rfl rfl rfl (by decide) PrimeAP.Q29Checks.scalar

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 0 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨(), by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 43 0 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 4 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 43 4 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 8 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 43 8 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 12 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 43 12 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl3_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl4_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 16 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl3_box.1, by decide +kernel⟩

private theorem sl4 : ClassRangeOK3 43 16 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl4_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl5_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 20 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl4_box.1, by decide +kernel⟩

private theorem sl5 : ClassRangeOK3 43 20 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl5_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl6_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 24 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl5_box.1, by decide +kernel⟩

private theorem sl6 : ClassRangeOK3 43 24 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl6_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl7_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 28 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl6_box.1, by decide +kernel⟩

private theorem sl7 : ClassRangeOK3 43 28 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl7_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl8_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 32 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl7_box.1, by decide +kernel⟩

private theorem sl8 : ClassRangeOK3 43 32 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl8_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl9_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 36 4 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl8_box.1, by decide +kernel⟩

private theorem sl9 : ClassRangeOK3 43 36 4 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl9_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl10_box : PSigma (fun _ : Unit => verifyPrecompSlice3 43 40 2 PrimeAP.Q43Knots.knots PrimeAP.Q43Part.chunks PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 = true) :=
  ⟨sl9_box.1, by decide +kernel⟩

private theorem sl10 : ClassRangeOK3 43 40 2 :=
  verifyPrecompSlice3_sound (q := 43) hm (by decide) scalar PrimeAP.Q43Knots.knots pg_all PrimeAP.Q43Part.chunks PrimeAP.Q43Part.chunks_ok PrimeAP.Q43LA.L2 PrimeAP.Q43LB.L3 PrimeAP.Q43LC.L4 PrimeAP.Q43LD.L5 PrimeAP.Q43LC.L6 PrimeAP.Q43LD.L7 PrimeAP.Q43LA.L2_valid PrimeAP.Q43LB.L3_valid PrimeAP.Q43LC.L4_valid PrimeAP.Q43LD.L5_valid PrimeAP.Q43LC.L6_valid PrimeAP.Q43LD.L7_valid sl10_box.2

theorem checked : ∀ a < 43, a.Coprime 43 → ∀ i < PrimeAP.cellCount 43, checked3 43 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3) sl4) sl5) sl6) sl7) sl8) sl9) sl10)

end PrimeAP.Q43Checks
