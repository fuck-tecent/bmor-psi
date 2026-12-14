import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms11P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P11
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,946739,20,132494976906,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 10 1044480 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,381590,1609629,20,17168929858,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 10 1044480 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1426070,662890,20,2008138888,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 10 1044480 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,199094740,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 10 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,14447905,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 10 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,530916,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 10 0 book2 book3 + 1)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P11
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 10 1044480 raw5
noncomputable def fee5 := amount raw5
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P11
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,406430,20,27324310462,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 10 1044480 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1450910,20,2193662185,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 10 1044480 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,885760,1203200,20,121393128,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 10 1044480 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1930240,158720,20,3283344,0,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 10 1044480 20 0 load3 load3 route6R0)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P11
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 10 1044480 raw6
noncomputable def fee6 := amount raw6
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P11
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,442568,20,1431632151134,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 10 1044480 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1487048,20,240539745922,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 10 1044480 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,921900,1167060,20,39120977342,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 10 1044480 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1966380,122580,20,6104313480,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 10 1044480 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,2088960,0,0,85849,8453,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 10 1044480 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,902028192,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 10 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,123840100,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 10 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,15206361,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 10 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,1498402,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 10 1 book2 book2 + 1)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P11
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
  | _ => nilKey
noncomputable def load4 := reload 10 1044480 raw4
noncomputable def fee4 := amount raw4
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P11
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,910601,11,15316836,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 21 9581)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 397045)) 489357)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 470360)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 879153)) 839927)) 1343474)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 9581)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 64273)) 138061)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 53911)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 53911)) 397045)) 489357)) 3116465)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 105 250822)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 86196)) 310849)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 420 301433)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 60027)) 314314)) 479776)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 14014)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 91949)) 84865)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 60027)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 9581)) 123761)) 217173)) 973962)) 4149090)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 51128)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 27478)) 360151)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 78914)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 53911)) 225676)) 470360)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 55484)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 13288)) 96921)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 420 53911)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 89991)) 64273)) 130812)) 757196)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 539)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 140 3116465)) 1398760)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 340934)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 397045)) 350515)) 4707978)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 397045)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 72908)) 781209)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 192335)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 27478)) 369567)) 265650)) 1058827)) 5538269)) 1092542)) 5482983)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 191972)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 287023)) 192753)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 21032)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 84150)) 74943)) 512655)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 183469)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 9581)) 194711)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 53911)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 35024)) 110022)) 287023)) 736021)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 86196)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 42 51865)) 140107)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 12881)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1260 6116)) 66792)) 470360)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 32285)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 49863)) 65153)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 9581)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 59004)) 192335)) 16940)) 133859)) 597179)) 1333893)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 630 12881)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 2446807)) 53911)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 397045)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 191972)) 2573197)) 3043986)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 53911)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 204292)) 192753)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 9581)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 315491)) 91135)) 533687)) 6160451)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 314314)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 9581)) 364760)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 111155)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 53911)) 384164)) 397045)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 9416)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 155441)) 214126)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 630 73315)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 14190)) 143891)) 298991)) 406461)) 844701)) 7183495)) 2347521)) 14207215)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 420 20603)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 50270)) 174867)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 25146)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 9581)) 44330)) 371899)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 106799)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 53911)) 107580)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 20823)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 25036)) 78518)) 291049)) 457072)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 21032)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 32065)) 42878)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 781)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 46926)) 35805)) 76362)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 4112218)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 9581)) 4166129)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 397045)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 105 60027)) 794090)) 4655486)) 223366)) 884554)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 369567)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 146762)) 1101958)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 138061)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 140800)) 202334)) 1302631)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 21 12265)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 8162)) 45749)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 204292)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 82731)) 258203)) 192753)) 1791988)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 169268)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 86196)) 229295)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 35068)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 277607)) 58894)) 363154)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 50446)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 22704)) 60027)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 14014)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 40359)) 91949)) 84865)) 179872)) 712536)) 2416810)) 7087883)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 9823)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 18997)) 63734)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 30349)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 105 51942)) 101640)) 133859)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 15411)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 9581)) 33308)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 35 2094257)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 1312212)) 3898510)) 52305)) 427471)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 287023)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 9581)) 340934)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 9581)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 310849)) 92312)) 737979)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 384164)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 60027)) 397045)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 192335)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 27478)) 369567)) 265650)) 661782)) 1227336)) 5883251)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 7249)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 182391)) 9581)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 781)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 146762)) 141042)) 201553)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 21032)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 38071)) 74943)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 64273)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 42669)) 205073)) 159093)) 522236)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 140 92312)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 33484)) 104577)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 56111)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 47707)) 91135)) 146223)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 86196)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 51865)) 140107)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 91135)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 543268)) 3116465)) 175043)) 222838)) 403161)) 940313)) 8797382)) 10674301)) 25459753)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 1407208)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 191972)) 2176152)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 21 44330)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 138842)) 53911)) 2719420)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 20823)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 53911)) 103554)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 35024)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 9581)) 340934)) 213576)) 3095642)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 310849)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 50446)) 314314)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 22704)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 258698)) 133859)) 374341)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 210 12881)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 18997)) 53911)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 119427)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 9581)) 145860)) 277618)) 781209)) 3742464)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 420 73315)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 94281)) 204710)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 45837)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 1260 13288)) 60027)) 397045)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 781)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 38489)) 154264)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 116149)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 7249)) 137181)) 204534)) 490963)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 19184)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 1646601)) 60027)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 53911)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 42 333553)) 63492)) 4823093)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 397045)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 60027)) 794090)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 336501)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 35 225676)) 110209)) 706068)) 987976)) 5366361)) 867405)) 4993626)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 204534)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 53911)) 351296)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 106799)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 9581)) 161491)) 436469)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 146223)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 32065)) 158488)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 8162)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 183469)) 147004)) 191972)) 748341)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 210 53911)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 53911)) 82731)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 35024)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 60027)) 204292)) 192753)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 57244)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 1177)) 91135)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 268026)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 3465)) 9416)) 277607)) 116138)) 533687)) 1291609)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 210 32285)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 14014)) 129426)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 9581)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 21 479776)) 2775949)) 204710)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 470360)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 9581)) 1772991)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 287023)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 343134)) 340934)) 1975325)) 4314552)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 9581)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 310849)) 92312)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 384164)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 60027)) 397045)) 489357)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 70851)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 35 40359)) 162800)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 73315)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 82731)) 27478)) 442882)) 263186)) 1080288)) 7027856)) 2282368)) 13449293)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 53911)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 55484)) 61160)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 53911)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 781)) 63492)) 191972)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 21 52492)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 140 32879)) 146762)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 210 31262)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 38071)) 53911)) 200673)) 396506)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 54692)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 5962)) 58311)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 42669)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 104577)) 53911)) 205073)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 105 3116465)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 397045)) 3659733)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 42 854117)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 397045)) 1324477)) 4139509)) 1060026)) 735240)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 191972)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 319902)) 192753)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 9581)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 9581)) 53911)) 533687)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 183469)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 82731)) 204292)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 210 56111)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 251999)) 91135)) 340934)) 736021)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 35 92312)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 66792)) 330253)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 21 3465)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 32285)) 53911)) 403161)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 78287)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 192335)) 85646)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 14311)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 18997)) 41030)) 27192)) 336985)) 522225)) 1474000)) 8028196)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 70851)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 840 27478)) 162800)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 13552)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 1260 36894)) 23133)) 203159)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 131395)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 2350073)) 150645)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 21 2176152)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 351296)) 2368124)) 2897763)) 336501)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 343134)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 397045)) 489357)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 210 314314)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 133859)) 374341)) 969133)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 9581)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 360151)) 18997)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 225676)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 20603)) 13288)) 383757)) 489357)) 1804253)) 6007595)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 105 50270)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 53911)) 197032)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 106799)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 53911)) 107580)) 282205)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 630 140800)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 21032)) 256410)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 32065)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 35805)) 33484)) 299288)) 453277)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 183469)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 15213)) 189079)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 9581)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 8404)) 38401)) 248622)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 56111)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 148445)) 91135)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 50446)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1260 53911)) 22704)) 60027)) 260403)) 340934)) 933053)) 8873117)) 10582484)) 24881758)) 50729569)) 3410264) 1600)
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P11
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 10 1044480 raw7
noncomputable def fee7 := amount raw7
end Astra.P11
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P11
noncomputable def steps : Nat → Pulse
  | 1 => initial 1044480 12 2629269 initialValues
  | 2 => sample 10 1044480 14 5258538 raw2
  | 3 => Pulse.add (sample 10 1044480 11 7887807 Half3B0.raw) (sample 10 1044480 11 7887807 Half3B1.raw)
  | 4 => sample 10 1044480 9 10517076 raw4
  | 5 => sample 10 1044480 6 13146345 raw5
  | 6 => sample 10 1044480 4 15775614 raw6
  | 7 => sample 10 1044480 1 18404883 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P11
end
