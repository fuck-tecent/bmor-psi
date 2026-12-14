import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms5P3

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route5R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1451668,20,229024377163,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R6 := held (operate false 4 2842624 20 6 load2 load3 route5R6)
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,4294292,20,36805410677,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 4 2842624 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2308039,3377209,20,5501597808,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 4 2842624 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5150663,534585,20,740489075,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 4 2842624 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,83777437,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 4 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,6862030,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 4 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,283584,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 4 0 book2 book3 + 1)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P5
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | 6 => ⟨route5R6,z5R6.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 4 2842624 raw5
noncomputable def fee5 := amount raw5
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,2091732,20,9241731602,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 4 2842624 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,105478,4828878,20,842858965,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 4 2842624 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2948102,2737146,20,52622556,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 4 2842624 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,1602756,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (Collapse.priceWord 4 0 book3 book3 + 1)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P5
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 4 2842624 raw6
noncomputable def fee6 := amount raw6
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route4R9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,811604,20,1412536512362,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R9 := held (operate true 4 2842624 20 9 load2 load2 route4R9)
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,3654228,20,280635695550,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 4 2842624 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1667976,4017272,20,54323030622,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 4 2842624 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,4510600,1174648,20,10181906749,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 4 2842624 20 6 load2 load2 route4R6)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,5685248,0,0,50176,5418,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 4 2842624 20 0 load2 load2 route4R0)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,1831670752,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (Collapse.priceWord 4 5 book2 book2 + 1)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,312431438,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 4 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,49579236,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 4 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,7001057,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 4 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,780864,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 4 1 book2 book2 + 1)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P5
noncomputable def raw4 : Nat → SliceKey
  | 0 => ⟨route4R0,z4R0.val-1⟩
  | 1 => ⟨route4R1,z4R1.val-1⟩
  | 2 => ⟨route4R2,z4R2.val-1⟩
  | 3 => ⟨route4R3,z4R3.val-1⟩
  | 4 => ⟨route4R4,z4R4.val-1⟩
  | 5 => ⟨route4R5,z4R5.val-1⟩
  | 6 => ⟨route4R6,z4R6.val-1⟩
  | 7 => ⟨route4R7,z4R7.val-1⟩
  | 8 => ⟨route4R8,z4R8.val-1⟩
  | 9 => ⟨route4R9,z4R9.val-1⟩
  | _ => nilKey
noncomputable def load4 := reload 4 2842624 raw4
noncomputable def fee4 := amount raw4
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,2731796,11,6859188,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 2820928)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 719675)) 4103792)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 411103)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 719675)) 601832)) 6322888)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 719675)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 163427)) 1275923)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 411103)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 28699)) 573133)) 2219096)) 8207584)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 411103)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 461120)) 601832)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 28699)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 563189)) 185185)) 1136322)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 630 163427)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 147180)) 572495)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 17171)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 28699)) 48543)) 865931)) 2440944)) 11146355)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 88660)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 67287)) 162030)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 113839)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 162030)) 411103)) 308572)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 117843)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 67826)) 461120)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 185185)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 35 255200)) 260381)) 534490)) 910404)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 840 73370)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 399762)) 258555)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 137302)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 78672)) 330396)) 821744)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 121429)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 17171)) 146256)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 260381)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 33407)) 39963)) 337733)) 194799)) 1377992)) 2091199)) 14941575)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 105 85074)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 73370)) 88660)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 2013)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 31372)) 19184)) 229317)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 630 113839)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 229394)) 181709)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 840 85316)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 210 67287)) 158686)) 414447)) 308572)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 77539)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 216557)) 113839)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 35959)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 23155)) 44671)) 343277)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 156486)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 42647)) 260381)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 187330)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 840 5544)) 67826)) 318054)) 328251)) 416647)) 1028247)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 140 24090)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 23463)) 99286)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 42 5940)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 40667)) 38643)) 315843)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 4213)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 48642)) 61358)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 166001)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 16819)) 168366)) 134728)) 423852)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 44)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 147180)) 78716)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 3872)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 48543)) 28699)) 343453)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1 (Nat.shiftLeft 21 4103792)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 35 3384117)) 4823467)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 719675)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 28699)) 73370)) 3282048)) 8927259)) 463617)) 917631)) 2325664)) 19045367)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 719675)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 7 700491)) 1439350)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 949113)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 260381)) 1022483)) 2332935)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 73370)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 719675)) 102069)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 389279)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 408738)) 681032)) 1152140)) 4001723)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 420 173910)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 156794)) 700491)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 229438)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 28699)) 274109)) 893585)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 67870)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 73370)) 385924)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 216557)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 73370)) 385924)) 719675)) 1456774)) 6262817)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 190685)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 35 389279)) 190729)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 38643)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 296516)) 112222)) 871761)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 16819)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 117843)) 190729)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 21 19184)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 36300)) 156794)) 717310)) 1282864)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 210 73370)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 44671)) 102069)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 7909)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 6941)) 29667)) 399212)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 52316)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 177914)) 88616)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 44671)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 25828)) 260381)) 73370)) 318054)) 503690)) 2320637)) 9066926)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 148687)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 73370)) 318054)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 71412)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 105 70015)) 163427)) 488378)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 21 44)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 140 169367)) 117887)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 168366)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 38676)) 243210)) 360624)) 750475)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 38599)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 73579)) 38643)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 73370)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 2365)) 102069)) 306669)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 840 73370)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 630 38643)) 219912)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 296516)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 128326)) 16819)) 298881)) 332134)) 499763)) 1431551)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 36300)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 9526)) 154143)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 73370)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 72732)) 187649)) 237039)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 630 7909)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 10483)) 19184)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 28699)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1260 36300)) 81015)) 75779)) 562881)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 105 52173)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 840 22825)) 102718)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 42 134959)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 7909)) 252472)) 198913)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 32769)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 52316)) 74811)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 17171)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 117843)) 28699)) 48543)) 146256)) 481052)) 831171)) 2716758)) 12610928)) 35783330)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 1282864)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 601832)) 3501960)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 563189)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 1499421)) 1282864)) 4823467)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 190729)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 601832)) 308572)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 28699)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 563189)) 185185)) 1444894)) 8016855)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 163427)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 77242)) 865931)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 42 88660)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 28699)) 162030)) 1354276)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 411103)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 117843)) 601832)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 73370)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 35 75196)) 258555)) 1062952)) 1662848)) 10766371)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 28699)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 140 399762)) 185185)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 137302)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 78672)) 330396)) 748374)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 121429)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 17171)) 146256)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 28699)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 28699)) 411103)) 194799)) 1304622)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 73370)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 2013)) 140657)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 113839)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 88660)) 411103)) 219912)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 630 146542)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 35959)) 489819)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 5544)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 42647)) 75196)) 190729)) 557645)) 793045)) 2027883)) 14285216)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 187330)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 1260 73370)) 318054)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 75196)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 193094)) 98659)) 576609)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 28699)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 166001)) 163427)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 630 173910)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 147180)) 252582)) 348612)) 947672)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 24827)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 31372)) 41998)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 154451)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 36300)) 156794)) 179300)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 34870)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 33407)) 39963)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 3586)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 44473)) 28699)) 48257)) 187143)) 411103)) 1817475)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 2013)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 16819)) 2365)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 420 142538)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 91069)) 210408)) 50556)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 28699)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 85316)) 32043)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 840 67287)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 77242)) 69300)) 190729)) 461659)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 36300)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 15818)) 237039)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 35959)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 23155)) 44671)) 265738)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 73370)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 35 4103792)) 2178902)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 3355418)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 719675)) 719675)) 3384117)) 7002369)) 422224)) 876469)) 2559964)) 17997584)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 73370)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 21 231682)) 102069)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 28699)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 21 330396)) 748374)) 793045)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 700491)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 949113)) 893585)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 260381)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 318054)) 328251)) 1916068)) 2261094)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 260381)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 242737)) 476938)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 210 330396)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 291753)) 719675)) 748374)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 73579)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 2365)) 370095)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 173910)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 156794)) 700491)) 389279)) 1798445)) 4896837)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 200739)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 44671)) 229438)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 260381)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 266530)) 328251)) 302808)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 73370)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 67870)) 333751)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 169367)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 96954)) 242737)) 550308)) 949113)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 92015)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 44)) 190685)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 242737)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 38566)) 524623)) 308572)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 105 73579)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 28699)) 341396)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 35 16819)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 117843)) 28699)) 162030)) 372460)) 910404)) 1910524)) 7978146)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 73579)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 2365)) 370095)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 137610)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 127369)) 173910)) 389279)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 73370)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 72732)) 187649)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 7909)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 74811)) 29667)) 325842)) 763928)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 36300)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 22825)) 214214)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 44671)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 25828)) 333751)) 265738)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 71445)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 117843)) 148687)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 21 51007)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 71412)) 96954)) 73370)) 318054)) 667359)) 1246564)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 630 3355)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 2145)) 71225)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 1260 117887)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 23144)) 287254)) 102025)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 96954)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 74844)) 168366)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 21505)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 28699)) 31372)) 260381)) 462649)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 44)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 44264)) 73623)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 73370)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 11880)) 92554)) 268070)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 1260 73370)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 40689)) 140657)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 7 29887)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 1617)) 73579)) 38643)) 219912)) 461164)) 821700)) 2562373)) 11518749)) 36244450)) 60868544)) 7297477) 640)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P5
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 4 2842624 raw7
noncomputable def fee7 := amount raw7
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P5
noncomputable def steps : Nat → Pulse
  | 1 => initial 2842624 13 7887808 initialValues
  | 2 => sample 4 2842624 15 15775616 raw2
  | 3 => Pulse.add (sample 4 2842624 13 23663424 Half3B0.raw) (sample 4 2842624 13 23663424 Half3B1.raw)
  | 4 => sample 4 2842624 10 31551232 raw4
  | 5 => sample 4 2842624 7 39439040 raw5
  | 6 => sample 4 2842624 4 47326848 raw6
  | 7 => sample 4 2842624 1 55214656 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P5
end
