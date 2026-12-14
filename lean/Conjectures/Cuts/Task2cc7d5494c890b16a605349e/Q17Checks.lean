import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q17Knots
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q17Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q17LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q17LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q17LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q23Checks

namespace PrimeAP.Q17Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 17 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 1024 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg5 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 1280 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg6 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 1536 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg7 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 1792 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg8 : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 2048 237 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 17 PrimeAP.Q17Knots.knots (PrimeAP.regTable3 hm) 0 2285 :=
  (page_join3 (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 pg3)) (page_join3 (page_join3 pg4 pg5) (page_join3 pg6 (page_join3 pg7 pg8))))

private theorem scalar : ScalarFits3 17 :=
  scalarFits_transfer (q1 := 23) (q2 := 17) rfl rfl rfl (by decide) PrimeAP.Q23Checks.scalar

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 17 0 4 PrimeAP.Q17Knots.knots PrimeAP.Q17Part.chunks PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 = true) :=
  ⟨(), by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 17 0 4 :=
  verifyPrecompSlice3_sound (q := 17) hm (by decide) scalar PrimeAP.Q17Knots.knots pg_all PrimeAP.Q17Part.chunks PrimeAP.Q17Part.chunks_ok PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 PrimeAP.Q17LA.L2_valid PrimeAP.Q17LB.L3_valid PrimeAP.Q17LB.L4_valid PrimeAP.Q17LC.L5_valid PrimeAP.Q17LC.L6_valid PrimeAP.Q17LC.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 17 4 4 PrimeAP.Q17Knots.knots PrimeAP.Q17Part.chunks PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 17 4 4 :=
  verifyPrecompSlice3_sound (q := 17) hm (by decide) scalar PrimeAP.Q17Knots.knots pg_all PrimeAP.Q17Part.chunks PrimeAP.Q17Part.chunks_ok PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 PrimeAP.Q17LA.L2_valid PrimeAP.Q17LB.L3_valid PrimeAP.Q17LB.L4_valid PrimeAP.Q17LC.L5_valid PrimeAP.Q17LC.L6_valid PrimeAP.Q17LC.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 17 8 4 PrimeAP.Q17Knots.knots PrimeAP.Q17Part.chunks PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 17 8 4 :=
  verifyPrecompSlice3_sound (q := 17) hm (by decide) scalar PrimeAP.Q17Knots.knots pg_all PrimeAP.Q17Part.chunks PrimeAP.Q17Part.chunks_ok PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 PrimeAP.Q17LA.L2_valid PrimeAP.Q17LB.L3_valid PrimeAP.Q17LB.L4_valid PrimeAP.Q17LC.L5_valid PrimeAP.Q17LC.L6_valid PrimeAP.Q17LC.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 17 12 4 PrimeAP.Q17Knots.knots PrimeAP.Q17Part.chunks PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 17 12 4 :=
  verifyPrecompSlice3_sound (q := 17) hm (by decide) scalar PrimeAP.Q17Knots.knots pg_all PrimeAP.Q17Part.chunks PrimeAP.Q17Part.chunks_ok PrimeAP.Q17LA.L2 PrimeAP.Q17LB.L3 PrimeAP.Q17LB.L4 PrimeAP.Q17LC.L5 PrimeAP.Q17LC.L6 PrimeAP.Q17LC.L7 PrimeAP.Q17LA.L2_valid PrimeAP.Q17LB.L3_valid PrimeAP.Q17LB.L4_valid PrimeAP.Q17LC.L5_valid PrimeAP.Q17LC.L6_valid PrimeAP.Q17LC.L7_valid sl3_box.2

theorem checked : ∀ a < 17, a.Coprime 17 → ∀ i < PrimeAP.cellCount 17, checked3 17 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3)

end PrimeAP.Q17Checks
