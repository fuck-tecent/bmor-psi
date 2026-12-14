import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Assemble3
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3KnotsG
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Part
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3LA
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3LB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3LC
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3Pages
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Q3ChecksA

namespace PrimeAP.Q3Checks
open PrimeAP.ScalarLayers3 PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.Assemble3

private theorem hm : PrimeAP.Good 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem sl1_dec : checkPrecompSlice3 3 PrimeAP.Q3Pages.gLo PrimeAP.Q3Pages.gHi 1 1 (Streaming3.readAt PrimeAP.Q3Part.merged) PrimeAP.Q3LA.L2 PrimeAP.Q3LB.L3 PrimeAP.Q3LB.L4 PrimeAP.Q3LC.L5 PrimeAP.Q3LC.L6 PrimeAP.Q3LC.L7 = true := by decide +kernel

private theorem sl1 : ClassRangeOK3 3 1 1 :=
  verifyPrecompDirect3_sound (q := 3) hm (by decide) PrimeAP.Q3ChecksA.scalar PrimeAP.Q3KnotsG.knots PrimeAP.Q3Pages.ok PrimeAP.Q3Pages.gLo PrimeAP.Q3Pages.gHi PrimeAP.Q3Pages.gLo_eq PrimeAP.Q3Pages.gHi_eq PrimeAP.Q3Part.merged PrimeAP.Q3Part.merged_ok.2 PrimeAP.Q3LA.L2 PrimeAP.Q3LB.L3 PrimeAP.Q3LB.L4 PrimeAP.Q3LC.L5 PrimeAP.Q3LC.L6 PrimeAP.Q3LC.L7 PrimeAP.Q3LA.L2_valid PrimeAP.Q3LB.L3_valid PrimeAP.Q3LB.L4_valid PrimeAP.Q3LC.L5_valid PrimeAP.Q3LC.L6_valid PrimeAP.Q3LC.L7_valid sl1_dec

theorem checked : ∀ a < 3, a.Coprime 3 → ∀ i < PrimeAP.cellCount 3, checked3 3 a i :=
  allChecked_of_range3 hm (classRange_join3 PrimeAP.Q3ChecksA.sl0 sl1)

end PrimeAP.Q3Checks
