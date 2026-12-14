import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23Knots
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23LD

namespace PrimeAP.Q23Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 23 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 1024 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg5 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 1280 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg6 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 1536 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg7 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 1792 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg8 : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 2048 240 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 23 PrimeAP.Q23Knots.knots (PrimeAP.regTable3 hm) 0 2288 :=
  (page_join3 (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 pg3)) (page_join3 (page_join3 pg4 pg5) (page_join3 pg6 (page_join3 pg7 pg8))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def scalar_box : PSigma (fun _ : Unit => verifyScalarChunks3 23 PrimeAP.Q23Part.chunks = true) :=
  ⟨(), by decide +kernel⟩

theorem scalar : ScalarFits3 23 :=
  verifyScalarChunks3_sound (q := 23) hm (by decide) PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok scalar_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 23 0 4 PrimeAP.Q23Knots.knots PrimeAP.Q23Part.chunks PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 = true) :=
  ⟨scalar_box.1, by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 23 0 4 :=
  verifyPrecompSlice3_sound (q := 23) hm (by decide) scalar PrimeAP.Q23Knots.knots pg_all PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 PrimeAP.Q23LA.L2_valid PrimeAP.Q23LB.L3_valid PrimeAP.Q23LC.L4_valid PrimeAP.Q23LD.L5_valid PrimeAP.Q23LC.L6_valid PrimeAP.Q23LD.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 23 4 4 PrimeAP.Q23Knots.knots PrimeAP.Q23Part.chunks PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 23 4 4 :=
  verifyPrecompSlice3_sound (q := 23) hm (by decide) scalar PrimeAP.Q23Knots.knots pg_all PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 PrimeAP.Q23LA.L2_valid PrimeAP.Q23LB.L3_valid PrimeAP.Q23LC.L4_valid PrimeAP.Q23LD.L5_valid PrimeAP.Q23LC.L6_valid PrimeAP.Q23LD.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 23 8 4 PrimeAP.Q23Knots.knots PrimeAP.Q23Part.chunks PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 23 8 4 :=
  verifyPrecompSlice3_sound (q := 23) hm (by decide) scalar PrimeAP.Q23Knots.knots pg_all PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 PrimeAP.Q23LA.L2_valid PrimeAP.Q23LB.L3_valid PrimeAP.Q23LC.L4_valid PrimeAP.Q23LD.L5_valid PrimeAP.Q23LC.L6_valid PrimeAP.Q23LD.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 23 12 4 PrimeAP.Q23Knots.knots PrimeAP.Q23Part.chunks PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 23 12 4 :=
  verifyPrecompSlice3_sound (q := 23) hm (by decide) scalar PrimeAP.Q23Knots.knots pg_all PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 PrimeAP.Q23LA.L2_valid PrimeAP.Q23LB.L3_valid PrimeAP.Q23LC.L4_valid PrimeAP.Q23LD.L5_valid PrimeAP.Q23LC.L6_valid PrimeAP.Q23LD.L7_valid sl3_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl4_box : PSigma (fun _ : Unit => verifyPrecompSlice3 23 16 4 PrimeAP.Q23Knots.knots PrimeAP.Q23Part.chunks PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 = true) :=
  ⟨sl3_box.1, by decide +kernel⟩

private theorem sl4 : ClassRangeOK3 23 16 4 :=
  verifyPrecompSlice3_sound (q := 23) hm (by decide) scalar PrimeAP.Q23Knots.knots pg_all PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 PrimeAP.Q23LA.L2_valid PrimeAP.Q23LB.L3_valid PrimeAP.Q23LC.L4_valid PrimeAP.Q23LD.L5_valid PrimeAP.Q23LC.L6_valid PrimeAP.Q23LD.L7_valid sl4_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl5_box : PSigma (fun _ : Unit => verifyPrecompSlice3 23 20 2 PrimeAP.Q23Knots.knots PrimeAP.Q23Part.chunks PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 = true) :=
  ⟨sl4_box.1, by decide +kernel⟩

private theorem sl5 : ClassRangeOK3 23 20 2 :=
  verifyPrecompSlice3_sound (q := 23) hm (by decide) scalar PrimeAP.Q23Knots.knots pg_all PrimeAP.Q23Part.chunks PrimeAP.Q23Part.chunks_ok PrimeAP.Q23LA.L2 PrimeAP.Q23LB.L3 PrimeAP.Q23LC.L4 PrimeAP.Q23LD.L5 PrimeAP.Q23LC.L6 PrimeAP.Q23LD.L7 PrimeAP.Q23LA.L2_valid PrimeAP.Q23LB.L3_valid PrimeAP.Q23LC.L4_valid PrimeAP.Q23LD.L5_valid PrimeAP.Q23LC.L6_valid PrimeAP.Q23LD.L7_valid sl5_box.2

theorem checked : ∀ a < 23, a.Coprime 23 → ∀ i < PrimeAP.cellCount 23, checked3 23 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3) sl4) sl5)

end PrimeAP.Q23Checks
