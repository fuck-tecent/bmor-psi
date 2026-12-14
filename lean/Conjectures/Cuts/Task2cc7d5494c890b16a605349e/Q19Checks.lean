import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19Knots
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q19LD
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23Checks

namespace PrimeAP.Q19Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 19 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 1024 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg5 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 1280 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg6 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 1536 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg7 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 1792 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg8 : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 2048 238 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 19 PrimeAP.Q19Knots.knots (PrimeAP.regTable3 hm) 0 2286 :=
  (page_join3 (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 pg3)) (page_join3 (page_join3 pg4 pg5) (page_join3 pg6 (page_join3 pg7 pg8))))

private theorem scalar : ScalarFits3 19 :=
  scalarFits_transfer (q1 := 23) (q2 := 19) rfl rfl rfl (by decide) PrimeAP.Q23Checks.scalar

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 19 0 3 PrimeAP.Q19Knots.knots PrimeAP.Q19Part.chunks PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 = true) :=
  ⟨(), by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 19 0 3 :=
  verifyPrecompSlice3_sound (q := 19) hm (by decide) scalar PrimeAP.Q19Knots.knots pg_all PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 PrimeAP.Q19LA.L2_valid PrimeAP.Q19LB.L3_valid PrimeAP.Q19LC.L4_valid PrimeAP.Q19LD.L5_valid PrimeAP.Q19LC.L6_valid PrimeAP.Q19LD.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 19 3 3 PrimeAP.Q19Knots.knots PrimeAP.Q19Part.chunks PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 19 3 3 :=
  verifyPrecompSlice3_sound (q := 19) hm (by decide) scalar PrimeAP.Q19Knots.knots pg_all PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 PrimeAP.Q19LA.L2_valid PrimeAP.Q19LB.L3_valid PrimeAP.Q19LC.L4_valid PrimeAP.Q19LD.L5_valid PrimeAP.Q19LC.L6_valid PrimeAP.Q19LD.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 19 6 3 PrimeAP.Q19Knots.knots PrimeAP.Q19Part.chunks PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 19 6 3 :=
  verifyPrecompSlice3_sound (q := 19) hm (by decide) scalar PrimeAP.Q19Knots.knots pg_all PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 PrimeAP.Q19LA.L2_valid PrimeAP.Q19LB.L3_valid PrimeAP.Q19LC.L4_valid PrimeAP.Q19LD.L5_valid PrimeAP.Q19LC.L6_valid PrimeAP.Q19LD.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 19 9 3 PrimeAP.Q19Knots.knots PrimeAP.Q19Part.chunks PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 19 9 3 :=
  verifyPrecompSlice3_sound (q := 19) hm (by decide) scalar PrimeAP.Q19Knots.knots pg_all PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 PrimeAP.Q19LA.L2_valid PrimeAP.Q19LB.L3_valid PrimeAP.Q19LC.L4_valid PrimeAP.Q19LD.L5_valid PrimeAP.Q19LC.L6_valid PrimeAP.Q19LD.L7_valid sl3_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl4_box : PSigma (fun _ : Unit => verifyPrecompSlice3 19 12 3 PrimeAP.Q19Knots.knots PrimeAP.Q19Part.chunks PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 = true) :=
  ⟨sl3_box.1, by decide +kernel⟩

private theorem sl4 : ClassRangeOK3 19 12 3 :=
  verifyPrecompSlice3_sound (q := 19) hm (by decide) scalar PrimeAP.Q19Knots.knots pg_all PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 PrimeAP.Q19LA.L2_valid PrimeAP.Q19LB.L3_valid PrimeAP.Q19LC.L4_valid PrimeAP.Q19LD.L5_valid PrimeAP.Q19LC.L6_valid PrimeAP.Q19LD.L7_valid sl4_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl5_box : PSigma (fun _ : Unit => verifyPrecompSlice3 19 15 3 PrimeAP.Q19Knots.knots PrimeAP.Q19Part.chunks PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 = true) :=
  ⟨sl4_box.1, by decide +kernel⟩

private theorem sl5 : ClassRangeOK3 19 15 3 :=
  verifyPrecompSlice3_sound (q := 19) hm (by decide) scalar PrimeAP.Q19Knots.knots pg_all PrimeAP.Q19Part.chunks PrimeAP.Q19Part.chunks_ok PrimeAP.Q19LA.L2 PrimeAP.Q19LB.L3 PrimeAP.Q19LC.L4 PrimeAP.Q19LD.L5 PrimeAP.Q19LC.L6 PrimeAP.Q19LD.L7 PrimeAP.Q19LA.L2_valid PrimeAP.Q19LB.L3_valid PrimeAP.Q19LC.L4_valid PrimeAP.Q19LD.L5_valid PrimeAP.Q19LC.L6_valid PrimeAP.Q19LD.L7_valid sl5_box.2

theorem checked : ∀ a < 19, a.Coprime 19 → ∀ i < PrimeAP.cellCount 19, checked3 19 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3) sl4) sl5)

end PrimeAP.Q19Checks
