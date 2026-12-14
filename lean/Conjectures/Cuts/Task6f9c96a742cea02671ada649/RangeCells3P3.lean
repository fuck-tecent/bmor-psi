import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P6

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,3857703,20,290192085673,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 2 6631424 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,831379,9657748,20,34359166513,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 2 6631424 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,7462803,5800045,20,3672765682,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 2 6631424 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,333850424,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 2 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,22335542,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 2 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,756987,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 2 0 book2 book3 + 1)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P3
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 2 6631424 raw5
noncomputable def fee5 := amount raw5
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1344935,20,52696368544,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 2 6631424 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,7976359,20,3896826264,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 2 6631424 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,4950034,8312814,20,199406900,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 2 6631424 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,11581458,1681390,20,4986289,0,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 2 6631424 20 0 load3 load3 route6R0)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P3
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 2 6631424 raw6
noncomputable def fee6 := amount raw6
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,6370471,20,601959327494,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 2 6631424 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3344148,9657747,20,89540218034,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 2 6631424 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,9975572,3287276,20,12773327922,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 2 6631424 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,2,2⟩,⟨0,1,0⟩,13262848,0,0,114921,11023,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 2 6631424 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,1724291840,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 2 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,215920668,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 2 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,24188764,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 2 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,2185872,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 2 1 book2 book2 + 1)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P3
noncomputable def raw4 : Nat → SliceKey
  | 0 => ⟨route4R0,z4R0.val-1⟩
  | 1 => ⟨route4R1,z4R1.val-1⟩
  | 2 => ⟨route4R2,z4R2.val-1⟩
  | 3 => ⟨route4R3,z4R3.val-1⟩
  | 4 => ⟨route4R4,z4R4.val-1⟩
  | 5 => ⟨route4R5,z4R5.val-1⟩
  | 6 => ⟨route4R6,z4R6.val-1⟩
  | 7 => ⟨route4R7,z4R7.val-1⟩
  | _ => nilKey
noncomputable def load4 := reload 2 6631424 raw4
noncomputable def fee4 := amount raw4
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,5463591,11,24614359,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.shiftLeft 21 8207606)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 2382270)) 13750748)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 42 2283556)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 7 1167683)) 2878678)) 16415212)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 2283556)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 78001)) 2382270)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 140 2283556)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 260744)) 2617934)) 2664464)) 21958354)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 105 606243)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 693836)) 1126994)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 21 2100076)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 98714)) 2283556)) 2103024)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 157663)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 1167683)) 418407)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 386199)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 312928)) 668393)) 1819356)) 4563295)) 28062936)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 260744)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 324049)) 822184)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 520751)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 132550)) 656447)) 1428427)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 260744)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 78001)) 359458)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 210 572561)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 233266)) 1167683)) 855866)) 2283556)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 210 72622)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 78001)) 171336)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 98714)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 89309)) 176715)) 354816)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 260744)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 606243)) 822184)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 7 261360)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 78001)) 98714)) 287485)) 1661693)) 689194)) 4853948)) 35448358)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 164846)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 34375)) 292501)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 42 21450)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 483439)) 78001)) 425590)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 225335)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 78001)) 324049)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 147642)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 282194)) 386199)) 458601)) 1269224)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 132550)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 77264)) 198682)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 36333)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 25080)) 109967)) 423093)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 157663)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 33682)) 384725)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 11121)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 630 74371)) 186373)) 345499)) 979847)) 636141)) 2531914)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 39391)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 210 84766)) 242110)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 14597)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 210 78001)) 72622)) 352968)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 110)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 78001)) 78111)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 124531)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 86185)) 127655)) 235774)) 524194)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 21450)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 314644)) 473847)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 840 324049)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 48928)) 557315)) 843634)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 104005)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 26125)) 261360)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 36982)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 66132)) 91531)) 78001)) 386199)) 1683143)) 1020712)) 4948020)) 43208924)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 21450)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 47696)) 99451)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 34375)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 78001)) 133089)) 149105)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 227062)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 65032)) 260744)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 204193)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 183480)) 246048)) 403777)) 517858)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 78001)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 101112)) 134552)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 42 46893)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 24343)) 74371)) 422037)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 57695)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 59323)) 130922)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 83512)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 60467)) 127655)) 256377)) 598752)) 1449877)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 44682)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 15389)) 50743)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 110)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 140 69146)) 78111)) 143286)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 103081)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 46904)) 192390)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 164912)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 324049)) 227062)) 260744)) 400510)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 196988)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 11121)) 260744)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 21450)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 25443)) 207823)) 584793)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 105 44803)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 132550)) 106128)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 26741)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 98714)) 72622)) 31383)) 278069)) 822184)) 1222694)) 2521068)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 10208)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 6765)) 29568)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 18590)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 58025)) 33187)) 43835)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 41019)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 70928)) 61622)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 58949)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 11308)) 78001)) 139733)) 172029)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 210 78001)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 693)) 127655)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 51810)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 78001)) 98714)) 162030)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 630 292237)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 840 65032)) 314798)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 42625)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 19734)) 46398)) 175175)) 385308)) 442354)) 469425)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 35 150964)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 840 98714)) 225335)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 840 56551)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 78001)) 155265)) 402050)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 46497)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 24343)) 48279)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 110)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 140 32208)) 78111)) 171226)) 772178)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 12177)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 15202)) 161821)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 63591)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 2222)) 89309)) 202840)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 34375)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 7 59708)) 55825)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 42 21450)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 47696)) 21450)) 78001)) 133089)) 304678)) 1100869)) 1573803)) 5095167)) 51559926)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 108009)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 7 5543142)) 4286667)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 7 2283556)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 2382270)) 5543142)) 12494273)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 105 2283556)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 260744)) 2617934)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 1214587)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 2283556)) 1496781)) 4046361)) 20701879)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 78001)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 35 214214)) 282194)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 233266)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 282194)) 619465)) 1664091)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 260744)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 606243)) 822184)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 7 268246)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 98714)) 595122)) 1949178)) 2900128)) 28627291)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 204193)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 1313301)) 990968)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 98714)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 157663)) 176715)) 2487749)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 561440)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 233266)) 1167683)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 98714)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 204193)) 176715)) 1688434)) 3082871)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 127655)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 21450)) 260744)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 140 561440)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 282194)) 885489)) 542938)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 135696)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 66132)) 268246)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 7 147147)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 78001)) 98714)) 183480)) 411642)) 2231372)) 5204397)) 34248434)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 227062)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 572561)) 260744)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 35 186373)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 233266)) 260744)) 1167683)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 840 72622)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 110)) 171226)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 105479)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 89309)) 282194)) 249337)) 1975270)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 21450)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 420 561440)) 282194)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 233266)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 233266)) 282194)) 1167683)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 157355)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 98714)) 183480)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 41019)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 98714)) 66132)) 132550)) 319176)) 1787148)) 2643014)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 49654)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 98714)) 84029)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 56551)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 65032)) 474958)) 204193)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 840 225335)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 78001)) 324049)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 361856)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 208923)) 386199)) 458601)) 1026377)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 21 13948)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 104610)) 149644)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 44682)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 77264)) 66132)) 282194)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 69146)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 73634)) 105479)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 89309)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 62150)) 164912)) 157663)) 282194)) 503591)) 2139423)) 5124735)) 42613703)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 210 290367)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 196988)) 300696)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 11121)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 186373)) 345499)) 561440)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 61325)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 39391)) 193875)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 175978)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 26125)) 234619)) 260007)) 1167683)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 14597)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 840 78001)) 72622)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 110)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 7183)) 70928)) 171226)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 840 79662)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 34375)) 207317)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 46904)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 56551)) 68354)) 293502)) 327338)) 1714526)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 292237)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 180653)) 379830)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 55143)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1260 98714)) 280478)) 606881)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 56551)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 78001)) 155265)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 67331)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 98714)) 72622)) 370128)) 1064074)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 79354)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 135696)) 105479)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 25817)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 2222)) 115126)) 256377)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 55825)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 21450)) 133089)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 47696)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 73634)) 34375)) 49654)) 232540)) 384032)) 1683539)) 2563880)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 157663)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 21 33682)) 384725)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 78001)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 172359)) 324049)) 483439)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 98714)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 56551)) 176715)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 840 12254)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 26125)) 172502)) 322124)) 990968)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 27478)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 78001)) 51821)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 33836)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 59323)) 73227)) 187517)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 11869)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 6248)) 77264)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 34375)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 13343)) 14597)) 60467)) 127655)) 386199)) 1558612)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 36333)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 15389)) 42394)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 20603)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 76527)) 20713)) 114334)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 69146)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 79662)) 78001)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 106205)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 13222)) 192390)) 179113)) 213048)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 21450)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 62150)) 186362)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 98714)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 67672)) 109043)) 473847)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 72765)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 55143)) 81378)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 127655)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 210 21450)) 74371)) 186373)) 199826)) 707113)) 631455)) 2169222)) 5124735)) 51082053)) 59916637)) 0) 320)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P3
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 2 6631424 raw7
noncomputable def fee7 := amount raw7
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P3
noncomputable def steps : Nat → Pulse
  | 1 => initial 6631424 11 15775616 initialValues
  | 2 => sample 2 6631424 13 31551232 raw2
  | 3 => Pulse.add (sample 2 6631424 11 47326848 Half3B0.raw) (sample 2 6631424 11 47326848 Half3B1.raw)
  | 4 => sample 2 6631424 8 63102464 raw4
  | 5 => sample 2 6631424 6 78878080 raw5
  | 6 => sample 2 6631424 4 94653696 raw6
  | 7 => sample 2 6631424 1 110429312 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P3
end
