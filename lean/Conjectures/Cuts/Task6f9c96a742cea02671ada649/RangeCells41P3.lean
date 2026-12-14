import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P5
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms41P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P41
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,121640,20,371508999486,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 40 249856 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13796,357700,20,42785307432,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 40 249856 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,263652,236060,20,4449807833,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 40 249856 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,394137288,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 40 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,25763456,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 40 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,853702,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 40 0 book2 book3 + 1)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P41
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 40 249856 raw5
noncomputable def fee5 := amount raw5
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P41
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,37070,20,64585688996,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 40 249856 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,286926,20,4651406228,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 40 249856 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,179081,320631,20,232026216,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 40 249856 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,428937,70775,20,5654884,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 40 249856 20 0 load3 load3 route6R0)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P41
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 40 249856 raw6
noncomputable def fee6 := amount raw6
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P41
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,206210,20,803645822192,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 40 249856 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,98367,357699,20,116288903576,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 40 249856 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,348223,151489,20,16138914054,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 40 249856 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,499712,0,0,128881,11845,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 40 249856 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,2119629629,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 40 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,258224526,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 40 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,28172447,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 40 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,2490742,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 40 1 book2 book2 + 1)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P41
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
noncomputable def load4 := reload 40 249856 raw4
noncomputable def fee4 := amount raw4
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P41
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,202356,11,28167410,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 7 285582)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 141218)) 333916)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 50633)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 87461)) 76142)) 522159)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 16841)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 11583)) 63866)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 25509)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 76571)) 45507)) 114499)) 694870)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 58817)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 140 1586464)) 58883)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 7 8272)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 151976)) 83171)) 1646777)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 14168)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 12012)) 50391)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 68651)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 34166)) 115676)) 86735)) 1966525)) 936430)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 1089)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 8415)) 26598)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 35 633985)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 236577)) 870562)) 47025)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 330583)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 8272)) 332013)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 11968)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 55407)) 96569)) 415184)) 1679491)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 96569)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 96569)) 236577)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 212608)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 79244)) 322916)) 473154)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 76142)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 1500169)) 160699)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 21 96569)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 65604)) 96569)) 140008)) 1757437)) 922339)) 3264217)) 3154910)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 10197)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 34166)) 212608)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 12012)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 38808)) 25751)) 297165)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 777579)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 35 220649)) 1487244)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 105 96569)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 44363)) 140008)) 1804462)) 402160)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 770)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 74404)) 65604)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 8173)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 7 967131)) 8217)) 141988)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 84557)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 42 23903)) 685762)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 17864)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1 1156144)) 88297)) 27566)) 911020)) 1319747)) 2443199)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 38808)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 72974)) 202411)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 224994)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 83985)) 513744)) 286968)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 23903)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 24332)) 1593834)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 38808)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 67034)) 135377)) 1695034)) 888173)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 43758)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 84986)) 55341)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 1738)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 61974)) 24365)) 280335)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 236577)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 24332)) 714164)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 4631)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 65604)) 56067)) 83941)) 810733)) 1536216)) 2814834)) 6143742)) 9475488)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 8272)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 319)) 29216)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 189552)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 50633)) 236577)) 1252713)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 96569)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 76142)) 160435)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 236577)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 1297714)) 288816)) 396946)) 1565432)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 202411)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 50391)) 236577)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 92983)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 42 50633)) 140008)) 298980)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 420 8415)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 76142)) 20427)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 76142)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 409420)) 84557)) 160435)) 515130)) 3633509)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 210 1092487)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 96569)) 1177088)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 840 34166)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 1260 12012)) 84557)) 1379499)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 8426)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 43439)) 12012)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 679921)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 140008)) 776490)) 106084)) 1560625)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 643302)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 58630)) 651035)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 48664)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 1072973)) 96569)) 727903)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 140008)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 114950)) 386782)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 84557)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 135025)) 101552)) 149116)) 589193)) 1994014)) 3032392)) 5039628)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 1410200)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 140008)) 1506769)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 141218)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 38808)) 149435)) 1744116)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 4884)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 87461)) 30393)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 16841)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 11583)) 63866)) 126962)) 1978108)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 840 25509)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 21 1726802)) 27742)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 1430)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 74899)) 9702)) 1772408)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 138578)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 83171)) 140008)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 48235)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 3410)) 65241)) 72567)) 237347)) 1870407)) 2219569)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 21 769362)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 236577)) 1005939)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 236577)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 17864)) 312719)) 1767843)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 210 8272)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 1430)) 95139)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 96569)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 96569)) 236577)) 1252713)) 2099856)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 212608)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 79244)) 322916)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 42 50633)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 84557)) 76142)) 449185)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 870562)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 96569)) 1488157)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 43439)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 74404)) 65604)) 140008)) 1681295)) 621896)) 3825723)) 4476758)) 11142472)) 20988055)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 189552)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 840 34166)) 202411)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 236577)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 396946)) 312719)) 1169542)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 76494)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 3201)) 96569)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 44363)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 105 770)) 96569)) 140008)) 2196425)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 202411)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 12012)) 286968)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 76142)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 364628)) 84557)) 438988)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 11660)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 27566)) 201355)) (Nat.shiftLeft (Nat.add (Nat.add 1 (Nat.shiftLeft 210 1413665)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 630 163603)) 1452473)) 257466)) 912076)) 3550338)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 11583)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 84557)) 23595)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 72974)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 8415)) 76142)) 163603)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 35 62777)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 368830)) 114950)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 24332)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 135377)) 101200)) 1796245)) 410377)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 42702)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 43758)) 71918)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 12012)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 11583)) 84986)) 127259)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 21 730554)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 236577)) 1328855)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 400367)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 19701)) 4631)) 472604)) 1666984)) 279279)) 2467531)) 6408930)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 35 1090232)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 189552)) 1375814)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 50633)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 96569)) 76142)) 1612391)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 47025)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 101552)) 123167)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 1586530)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 105 83171)) 1587960)) 283536)) 1801943)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 50435)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 50391)) 84601)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 92983)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 34166)) 140008)) 147004)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 1089)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 8415)) 26598)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 840 76142)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 35 493977)) 47025)) 92983)) 47025)) 336556)) 3908586)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 761904)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 1430)) 1092487)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 11968)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 55407)) 96569)) 1177088)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 42 50391)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 34166)) 62403)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 42 96569)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 449185)) 236577)) 932965)) 1413665)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 76142)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 246026)) 160699)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 6303)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 1187780)) 64933)) 408155)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 140008)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 114950)) 386782)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 84557)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 87461)) 52547)) 96569)) 589193)) 1757437)) 3268969)) 5162729)) 11379269)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 62051)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 645997)) 70466)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 96569)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 44363)) 236577)) 1646777)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 141218)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 84557)) 149435)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 2299)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 9108)) 115269)) 236577)) 1980693)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 84557)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 17864)) 911020)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 105 8272)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 138578)) 96569)) 930314)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 8272)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 38808)) 44363)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 918797)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 163603)) 1155374)) 97339)) 1166891)) 3299670)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 11583)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 420 288750)) 236577)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 47025)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 1272007)) 123167)) 714879)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 24332)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 96569)) 140008)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 630 72974)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 84986)) 84557)) 303611)) 2206622)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 140 23969)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 84601)) 25707)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 47025)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 714164)) 1090298)) 189552)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 72237)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 40502)) 115676)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 65604)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 43439)) 29535)) 67034)) 212245)) 2018346)) 2795815)) 5955851)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 1386)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 1083170)) 86372)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 47025)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 396946)) 123167)) 1359094)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 52239)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 24332)) 80641)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 630 20075)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 1169542)) 23276)) 157135)) 2115784)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 202411)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 50391)) 236577)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 92983)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 76142)) 140008)) 298980)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 364628)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 11660)) 388531)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 160897)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 96569)) 84601)) 1489961)) 485100)) 523545)) 3550338)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 34166)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 11583)) 72974)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 210 84557)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 47025)) 92983)) 96569)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 3168)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 645997)) 11583)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 105 643302)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 630 76868)) 651035)) 1343342)) 309551)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 38808)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 42702)) 63140)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 4950)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1260 12012)) 55341)) 135058)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 598301)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 84557)) 685762)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 101552)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 7733)) 257609)) 236577)) 834878)) 1072973)) 2477365)) 6335956)) 11132462)) 22408265)) 43026412)) 1223860) 6400)
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P41
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 40 249856 raw7
noncomputable def fee7 := amount raw7
end Astra.P41
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P41
noncomputable def steps : Nat → Pulse
  | 1 => initial 249856 11 584282 initialValues
  | 2 => sample 40 249856 13 1168564 raw2
  | 3 => Pulse.add (sample 40 249856 11 1752846 Half3B0.raw) (sample 40 249856 11 1752846 Half3B1.raw)
  | 4 => sample 40 249856 8 2337128 raw4
  | 5 => sample 40 249856 6 2921410 raw5
  | 6 => sample 40 249856 4 3505692 raw6
  | 7 => sample 40 249856 1 4089974 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P41
end
