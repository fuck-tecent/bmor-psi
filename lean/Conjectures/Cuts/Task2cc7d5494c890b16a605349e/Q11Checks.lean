import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11KnotsB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q11LD
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q7Checks

namespace PrimeAP.Q11Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 1024 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg5 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 1280 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg6 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 1536 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg7 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 1792 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg8 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 2048 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg9 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 2304 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg10 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 2560 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg11 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 2816 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg12 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 3072 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg13 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 3328 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg14 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 3584 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg15 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 3840 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg16 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 4096 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg17 : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 4352 211 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 11 PrimeAP.Q11KnotsB.knots (PrimeAP.regTable3 hm) 0 4563 :=
  (page_join3 (page_join3 (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 pg3)) (page_join3 (page_join3 pg4 pg5) (page_join3 pg6 (page_join3 pg7 pg8)))) (page_join3 (page_join3 (page_join3 pg9 pg10) (page_join3 pg11 pg12)) (page_join3 (page_join3 pg13 pg14) (page_join3 pg15 (page_join3 pg16 pg17)))))

private theorem scalar : ScalarFits3 11 :=
  scalarFits_transfer (q1 := 7) (q2 := 11) rfl rfl rfl (by decide) PrimeAP.Q7Checks.scalar

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 11 0 2 PrimeAP.Q11KnotsB.knots PrimeAP.Q11Part.chunks PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 = true) :=
  ⟨(), by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 11 0 2 :=
  verifyPrecompSlice3_sound (q := 11) hm (by decide) scalar PrimeAP.Q11KnotsB.knots pg_all PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 PrimeAP.Q11LA.L2_valid PrimeAP.Q11LB.L3_valid PrimeAP.Q11LC.L4_valid PrimeAP.Q11LD.L5_valid PrimeAP.Q11LC.L6_valid PrimeAP.Q11LD.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 11 2 2 PrimeAP.Q11KnotsB.knots PrimeAP.Q11Part.chunks PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 11 2 2 :=
  verifyPrecompSlice3_sound (q := 11) hm (by decide) scalar PrimeAP.Q11KnotsB.knots pg_all PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 PrimeAP.Q11LA.L2_valid PrimeAP.Q11LB.L3_valid PrimeAP.Q11LC.L4_valid PrimeAP.Q11LD.L5_valid PrimeAP.Q11LC.L6_valid PrimeAP.Q11LD.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 11 4 2 PrimeAP.Q11KnotsB.knots PrimeAP.Q11Part.chunks PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 11 4 2 :=
  verifyPrecompSlice3_sound (q := 11) hm (by decide) scalar PrimeAP.Q11KnotsB.knots pg_all PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 PrimeAP.Q11LA.L2_valid PrimeAP.Q11LB.L3_valid PrimeAP.Q11LC.L4_valid PrimeAP.Q11LD.L5_valid PrimeAP.Q11LC.L6_valid PrimeAP.Q11LD.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 11 6 2 PrimeAP.Q11KnotsB.knots PrimeAP.Q11Part.chunks PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 11 6 2 :=
  verifyPrecompSlice3_sound (q := 11) hm (by decide) scalar PrimeAP.Q11KnotsB.knots pg_all PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 PrimeAP.Q11LA.L2_valid PrimeAP.Q11LB.L3_valid PrimeAP.Q11LC.L4_valid PrimeAP.Q11LD.L5_valid PrimeAP.Q11LC.L6_valid PrimeAP.Q11LD.L7_valid sl3_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl4_box : PSigma (fun _ : Unit => verifyPrecompSlice3 11 8 2 PrimeAP.Q11KnotsB.knots PrimeAP.Q11Part.chunks PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 = true) :=
  ⟨sl3_box.1, by decide +kernel⟩

private theorem sl4 : ClassRangeOK3 11 8 2 :=
  verifyPrecompSlice3_sound (q := 11) hm (by decide) scalar PrimeAP.Q11KnotsB.knots pg_all PrimeAP.Q11Part.chunks PrimeAP.Q11Part.chunks_ok PrimeAP.Q11LA.L2 PrimeAP.Q11LB.L3 PrimeAP.Q11LC.L4 PrimeAP.Q11LD.L5 PrimeAP.Q11LC.L6 PrimeAP.Q11LD.L7 PrimeAP.Q11LA.L2_valid PrimeAP.Q11LB.L3_valid PrimeAP.Q11LC.L4_valid PrimeAP.Q11LD.L5_valid PrimeAP.Q11LC.L6_valid PrimeAP.Q11LD.L7_valid sl4_box.2

theorem checked : ∀ a < 11, a.Coprime 11 → ∀ i < PrimeAP.cellCount 11, checked3 11 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3) sl4)

end PrimeAP.Q11Checks
