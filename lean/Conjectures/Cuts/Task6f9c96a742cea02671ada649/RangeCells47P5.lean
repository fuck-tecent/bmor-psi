import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P4
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms47P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P47
def route5R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,162879,20,85333053765,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R7 := held (operate false 46 217088 20 7 load2 load3 route5R7)
def route5R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,379967,20,17808236405,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R6 := held (operate false 46 217088 20 6 load2 load3 route5R6)
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,158060,276116,20,3499189625,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 46 217088 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,375148,59028,20,630669355,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 46 217088 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,99244727,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (Collapse.priceWord 46 3 book2 book3 + 1)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,12453104,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 46 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,1048963,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 46 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,39269,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 46 0 book2 book3 + 1)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P47
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | 6 => ⟨route5R6,z5R6.val-1⟩
  | 7 => ⟨route5R7,z5R7.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 46 217088 raw5
noncomputable def fee5 := amount raw5
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P47
def route6R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,97070,20,6936386597,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R4 := held (operate true 46 217088 20 4 load3 load3 route6R4)
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,314158,20,885562872,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 46 217088 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,92250,341926,20,85161418,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 46 217088 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,309338,124838,20,5108640,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 46 217088 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,134689,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (Collapse.priceWord 46 0 book3 book3 + 1)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P47
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | 4 => ⟨route6R4,z6R4.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 46 217088 raw6
noncomputable def fee6 := amount raw6
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P47
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,248349,9,344246,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 691470)) (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 326223)) 1754658)) 742095)) (Nat.shiftLeft (Nat.add (Nat.add 24 (Nat.shiftLeft 42 1182798)) (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 1221120)) 949437)) 2066301)) 3146895)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 180 (Nat.shiftLeft 408 50625)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 42 1556802)) 160929)) 2162097)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 90 103329)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 50625)) 112248)) 1773396)) 4276989)) 7496001)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 107955)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 132399)) 160929)) 1832940)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 2248812)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft 42 1557882)) 133650)) 2390220)) 2188836)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 90 (Nat.shiftLeft 408 50625)) (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft 408 50625)) 62172)) 71478)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 90 96795)) 768429)) (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft 408 11655)) 38970)) 926847)) 1489608)) 6861861)) 13987791)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 500490)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 50625)) 1533456)) 749349)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 187047)) (Nat.shiftLeft (Nat.add 136 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 500490)) 975636)) 448767)) 4738230)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 90 (Nat.shiftLeft 7 1177560)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 136 (Nat.shiftLeft 24 20853)) 1028385)) 1228185)) (Nat.shiftLeft (Nat.add (Nat.add 12 (Nat.shiftLeft 408 33453)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 408 (Nat.shiftLeft 420 50625)) 1040040)) 1276218)) 2356767)) 7267878)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 180 133650)) (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 20853)) 1580661)) 252279)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 35 221958)) (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft (Nat.add 408 (Nat.shiftLeft 180 107955)) 50625)) 449865)) 1966590)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 50625)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 1290753)) 542187)) 1913238)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 238896)) 2514474)) (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 24 1280664)) 813375)) 2774223)) 4488273)) 4249395)) 13854141)) 24729480)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 105 1383993)) (Nat.shiftLeft (Nat.add 408 (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft 140 1724985)) 107955)) 1662525)) (Nat.shiftLeft (Nat.add (Nat.add 24 (Nat.shiftLeft 7 1625346)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 180 50625)) 275598)) 2007207)) 3985011)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 105 278532)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 136 (Nat.shiftLeft 35 1083087)) 641898)) 386487)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 24 289170)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft 7 1057392)) 500490)) 2044611)) 2946627)) 7546626)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 83025)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 90 59544)) 337617)) 133650)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 96795)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 50625)) 50625)) 158418)) 2207412)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 24 (Nat.shiftLeft 105 207162)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 24 81774)) 160929)) 2040102)) (Nat.shiftLeft (Nat.add (Nat.add 180 (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft 42 1228185)) 62568)) (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft (Nat.add 34 (Nat.shiftLeft 105 1825182)) 7758)) 2311380)) 2333430)) 2538450)) 14737644)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 24 (Nat.shiftLeft 24 155061)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft 7 670905)) 557280)) 1832940)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 210 133650)) (Nat.shiftLeft (Nat.add 180 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 50625)) 1832940)) 583515)) 4089510)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 180 408537)) (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 21 1103706)) 95094)) 500490)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 50625)) 449865)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 571860)) 50625)) 2282805)) 1832940)) 8552853)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 24 (Nat.shiftLeft 42 1615311)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 90 (Nat.shiftLeft 408 144882)) 1517643)) 2906064)) (Nat.shiftLeft (Nat.add (Nat.add 24 (Nat.shiftLeft 7 1573191)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 112797)) 20853)) 1812087)) 4589442)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 24 (Nat.shiftLeft 90 112248)) (Nat.shiftLeft (Nat.add 136 (Nat.shiftLeft (Nat.add 136 (Nat.shiftLeft 105 50625)) 2060847)) 162873)) (Nat.shiftLeft (Nat.add (Nat.add 90 (Nat.shiftLeft (Nat.add 24 (Nat.shiftLeft 1 39159)) 131256)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 136 300582)) 241605)) 1832940)) 2304018)) 6594264)) 13508712)) 24001785)) 52741827)) 1260324) 7360)
def route7R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,31261,5,20824231,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R1 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 30 (Nat.shiftLeft 18 250560)) (Nat.shiftLeft (Nat.add 30 (Nat.shiftLeft 30 182785)) 313065)) (Nat.shiftLeft (Nat.add (Nat.add 12 (Nat.shiftLeft 18 177005)) (Nat.shiftLeft (Nat.add 15 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 15 426940)) 107950)) 234505)) 523975)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 15 (Nat.shiftLeft 12 28125)) (Nat.shiftLeft (Nat.add 18 (Nat.shiftLeft 30 34540)) 39710)) (Nat.shiftLeft (Nat.add (Nat.add 12 (Nat.shiftLeft 18 66650)) (Nat.shiftLeft (Nat.add 15 (Nat.shiftLeft (Nat.add 15 (Nat.shiftLeft 15 21650)) 34235)) 120425)) 102375)) 1401905)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 12 (Nat.shiftLeft 7 310645)) (Nat.shiftLeft (Nat.add 4 (Nat.shiftLeft 15 70605)) 410205)) (Nat.shiftLeft (Nat.add (Nat.add 4 (Nat.shiftLeft 18 11585)) (Nat.shiftLeft (Nat.add 9 (Nat.shiftLeft (Nat.add 12 (Nat.shiftLeft 12 182785)) 18585)) 55665)) 649020)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 30 (Nat.shiftLeft 18 65905)) (Nat.shiftLeft (Nat.add 30 (Nat.shiftLeft 12 28125)) 182785)) (Nat.shiftLeft (Nat.add (Nat.add 30 (Nat.shiftLeft 15 623160)) (Nat.shiftLeft (Nat.add 18 (Nat.shiftLeft (Nat.add 12 (Nat.shiftLeft 15 59975)) 145005)) 701075)) 270885)) 957775)) 1687065)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 18 (Nat.shiftLeft 18 182785)) (Nat.shiftLeft (Nat.add 30 (Nat.shiftLeft 7 48660)) 210910)) (Nat.shiftLeft (Nat.add (Nat.add 4 (Nat.shiftLeft 18 140900)) (Nat.shiftLeft (Nat.add 30 (Nat.shiftLeft (Nat.add 18 (Nat.shiftLeft 15 33080)) 120425)) 308755)) 379120)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 18 (Nat.shiftLeft 18 137355)) (Nat.shiftLeft (Nat.add 18 (Nat.shiftLeft 30 28125)) 182785)) (Nat.shiftLeft (Nat.add (Nat.add 30 (Nat.shiftLeft 30 163900)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft (Nat.add 18 (Nat.shiftLeft 18 86145)) 66295)) 168210)) 245670)) 871295)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 30 (Nat.shiftLeft 30 182785)) (Nat.shiftLeft (Nat.add 30 (Nat.shiftLeft 15 51085)) 394330)) (Nat.shiftLeft (Nat.add (Nat.add 18 (Nat.shiftLeft 18 251495)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 15 (Nat.shiftLeft 12 80490)) 272645)) 265585)) 498245)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 18 (Nat.shiftLeft 18 28350)) (Nat.shiftLeft (Nat.add 15 (Nat.shiftLeft 4 28125)) 90710)) (Nat.shiftLeft (Nat.add (Nat.add 4 (Nat.shiftLeft 15 44610)) (Nat.shiftLeft (Nat.add 18 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 4 120230)) 40925)) 117530)) 178310)) 1128550)) 1593930)) 3966635)) 27015) 7360)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P47
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | 1 => ⟨route7R1,value7R1-1⟩
  | _ => nilKey
noncomputable def load7 := reload 46 217088 raw7
noncomputable def fee7 := amount raw7
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P47
noncomputable def steps : Nat → Pulse
  | 1 => initial 217088 15 717073 initialValues
  | 2 => sample 46 217088 18 1434146 raw2
  | 3 => Pulse.add (sample 46 217088 15 2151219 Half3B0.raw) (sample 46 217088 15 2151219 Half3B1.raw)
  | 4 => sample 46 217088 12 2868292 raw4
  | 5 => sample 46 217088 8 3585365 raw5
  | 6 => sample 46 217088 5 4302438 raw6
  | 7 => sample 46 217088 2 5019511 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P47
end
