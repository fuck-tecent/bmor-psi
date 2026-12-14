import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5KnotsD
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q5LC

namespace PrimeAP.Q5Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg0 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 0 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg1 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 256 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg2 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 512 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg3 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 768 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg4 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 1024 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg5 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 1280 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg6 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 1536 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg7 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 1792 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg8 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 2048 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg9 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 2304 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg10 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 2560 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg11 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 2816 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg12 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 3072 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg13 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 3328 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg14 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 3584 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg15 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 3840 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg16 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 4096 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg17 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 4352 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg18 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 4608 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg19 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 4864 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg20 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 5120 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg21 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 5376 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg22 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 5632 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg23 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 5888 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg24 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 6144 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg25 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 6400 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg26 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 6656 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg27 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 6912 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg28 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 7168 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg29 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 7424 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg30 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 7680 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg31 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 7936 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg32 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 8192 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg33 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 8448 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg34 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 8704 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg35 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 8960 256 :=
  page_ok3 hm (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem pg36 : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 9216 19 :=
  page_ok3 hm (by decide +kernel)

private theorem pg_all : PageOK3 5 PrimeAP.Q5KnotsD.knots (PrimeAP.regTable3 hm) 0 9235 :=
  (page_join3 (page_join3 (page_join3 (page_join3 (page_join3 pg0 pg1) (page_join3 pg2 pg3)) (page_join3 (page_join3 pg4 pg5) (page_join3 pg6 (page_join3 pg7 pg8)))) (page_join3 (page_join3 (page_join3 pg9 pg10) (page_join3 pg11 pg12)) (page_join3 (page_join3 pg13 pg14) (page_join3 pg15 (page_join3 pg16 pg17))))) (page_join3 (page_join3 (page_join3 (page_join3 pg18 pg19) (page_join3 pg20 pg21)) (page_join3 (page_join3 pg22 pg23) (page_join3 pg24 (page_join3 pg25 pg26)))) (page_join3 (page_join3 (page_join3 pg27 pg28) (page_join3 pg29 (page_join3 pg30 pg31))) (page_join3 (page_join3 pg32 pg33) (page_join3 pg34 (page_join3 pg35 pg36))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def scalar_box : PSigma (fun _ : Unit => verifyScalarChunks3 5 PrimeAP.Q5Part.chunks = true) :=
  ⟨(), by decide +kernel⟩

theorem scalar : ScalarFits3 5 :=
  verifyScalarChunks3_sound (q := 5) hm (by decide) PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok scalar_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl0_box : PSigma (fun _ : Unit => verifyPrecompSlice3 5 0 1 PrimeAP.Q5KnotsD.knots PrimeAP.Q5Part.chunks PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 = true) :=
  ⟨scalar_box.1, by decide +kernel⟩

private theorem sl0 : ClassRangeOK3 5 0 1 :=
  verifyPrecompSlice3_sound (q := 5) hm (by decide) scalar PrimeAP.Q5KnotsD.knots pg_all PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 PrimeAP.Q5LA.L2_valid PrimeAP.Q5LB.L3_valid PrimeAP.Q5LB.L4_valid PrimeAP.Q5LC.L5_valid PrimeAP.Q5LC.L6_valid PrimeAP.Q5LC.L7_valid sl0_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl1_box : PSigma (fun _ : Unit => verifyPrecompSlice3 5 1 1 PrimeAP.Q5KnotsD.knots PrimeAP.Q5Part.chunks PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 = true) :=
  ⟨sl0_box.1, by decide +kernel⟩

private theorem sl1 : ClassRangeOK3 5 1 1 :=
  verifyPrecompSlice3_sound (q := 5) hm (by decide) scalar PrimeAP.Q5KnotsD.knots pg_all PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 PrimeAP.Q5LA.L2_valid PrimeAP.Q5LB.L3_valid PrimeAP.Q5LB.L4_valid PrimeAP.Q5LC.L5_valid PrimeAP.Q5LC.L6_valid PrimeAP.Q5LC.L7_valid sl1_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl2_box : PSigma (fun _ : Unit => verifyPrecompSlice3 5 2 1 PrimeAP.Q5KnotsD.knots PrimeAP.Q5Part.chunks PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 = true) :=
  ⟨sl1_box.1, by decide +kernel⟩

private theorem sl2 : ClassRangeOK3 5 2 1 :=
  verifyPrecompSlice3_sound (q := 5) hm (by decide) scalar PrimeAP.Q5KnotsD.knots pg_all PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 PrimeAP.Q5LA.L2_valid PrimeAP.Q5LB.L3_valid PrimeAP.Q5LB.L4_valid PrimeAP.Q5LC.L5_valid PrimeAP.Q5LC.L6_valid PrimeAP.Q5LC.L7_valid sl2_box.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private noncomputable def sl3_box : PSigma (fun _ : Unit => verifyPrecompSlice3 5 3 1 PrimeAP.Q5KnotsD.knots PrimeAP.Q5Part.chunks PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 = true) :=
  ⟨sl2_box.1, by decide +kernel⟩

private theorem sl3 : ClassRangeOK3 5 3 1 :=
  verifyPrecompSlice3_sound (q := 5) hm (by decide) scalar PrimeAP.Q5KnotsD.knots pg_all PrimeAP.Q5Part.chunks PrimeAP.Q5Part.chunks_ok PrimeAP.Q5LA.L2 PrimeAP.Q5LB.L3 PrimeAP.Q5LB.L4 PrimeAP.Q5LC.L5 PrimeAP.Q5LC.L6 PrimeAP.Q5LC.L7 PrimeAP.Q5LA.L2_valid PrimeAP.Q5LB.L3_valid PrimeAP.Q5LB.L4_valid PrimeAP.Q5LC.L5_valid PrimeAP.Q5LC.L6_valid PrimeAP.Q5LC.L7_valid sl3_box.2

theorem checked : ∀ a < 5, a.Coprime 5 → ∀ i < PrimeAP.cellCount 5, checked3 5 a i :=
  allChecked_of_range3 hm (classRange_join3 (classRange_join3 (classRange_join3 sl0 sl1) sl2) sl3)

end PrimeAP.Q5Checks
