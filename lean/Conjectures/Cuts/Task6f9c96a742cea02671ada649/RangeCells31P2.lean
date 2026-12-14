import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms31P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P31
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,268792,20,169745315208,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 30 335872 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,96356,508308,20,21378928390,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 30 335872 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,432228,239516,20,2430643402,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 30 335872 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,234471534,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 30 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,16577163,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 30 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,592510,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 30 0 book2 book3 + 1)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P31
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 30 335872 raw5
noncomputable def fee5 := amount raw5
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P31
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,110241,20,33624664776,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 30 335872 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,446113,20,2629117001,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 30 335872 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,273676,398068,20,141696740,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 30 335872 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,609548,62196,20,3724900,0,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 30 335872 20 0 load3 load3 route6R0)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P31
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 30 335872 raw6
noncomputable def fee6 := amount raw6
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P31
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,91471,20,1966778733528,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 30 335872 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,427343,20,321333003030,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 30 335872 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,254908,416836,20,50812884340,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 30 335872 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,590780,80964,20,7708004068,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 30 335872 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,671744,0,0,94249,9171,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 30 335872 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,1107007336,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 30 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,147641708,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 30 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,17613680,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 30 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,671744,0,0,1688500,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 30 1 book2 book2 + 1)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P31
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
noncomputable def load4 := reload 30 335872 raw4
noncomputable def fee4 := amount raw4
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P31
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,287562,11,17700030,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 140 1281104)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 13739)) 1433729)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 91641)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 13739)) 244266)) 2042667)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 42 75713)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 53251)) 99374)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 840 26686)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 21791)) 87549)) 195910)) 2562208)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 43285)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 1302532)) 56375)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 7 60863)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 70928)) 782276)) 1482129)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 35 86416)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 123222)) 113102)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 12947)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 17721)) 26686)) 252780)) 2526909)) 2881197)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 30195)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 17578)) 43285)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 210 12958)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 5192)) 121957)) 74602)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 35 13090)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 22374)) 71643)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 853204)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 23661)) 1190453)) 1259390)) 209649)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 29546)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 60863)) 56232)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 21 26829)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 44407)) 43285)) 152625)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 13090)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 142373)) 123563)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 2280113)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 16456)) 123222)) 2306799)) 289927)) 362274)) 2750143)) 5797055)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 31317)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 108999)) 44275)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 71643)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 244145)) 289927)) 166364)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 35 673024)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 427900)) 1526228)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 13739)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 166364)) 43285)) 2106753)) 752730)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 42 276837)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 91641)) 386199)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 47454)) 35365)) 630465)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 21 1724756)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 123222)) 1751442)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 44407)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 534072)) 13090)) 166364)) 1891120)) 832194)) 3082222)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 70928)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 51645)) 131791)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 3586)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 26686)) 90002)) 258918)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 420 43131)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 12947)) 56870)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 29546)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 289927)) 195910)) 1662078)) 458414)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 187990)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 113102)) 221122)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 23661)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 13739)) 36498)) 337249)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 42 26686)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 44407)) 43142)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 1260 13739)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 11825)) 1265)) 56881)) 152625)) 457446)) 2973696)) 6571356)) 11658966)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 35 166364)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 1044780)) 179454)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 42 26686)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 840 96393)) 56232)) 1281104)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 630 13090)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 11825)) 44407)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 81521)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 13090)) 95260)) 57365)) 1447468)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 630 13090)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 95062)) 84733)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 42 195910)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 187990)) 853204)) 1272480)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 113102)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 1260 43285)) 193039)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 13090)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 13739)) 109483)) 279466)) 2513170)) 1613832)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 49940)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 166364)) 88099)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 109362)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 21 166364)) 999009)) 276837)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 26686)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 13739)) 152625)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 11825)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 13739)) 94479)) 210771)) 2556950)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 630 13090)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 177507)) 280643)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 26686)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 70928)) 78980)) 520476)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 781550)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 113102)) 1826330)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 43142)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 267553)) 13739)) 152625)) 2062654)) 686840)) 2889678)) 4542780)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 325985)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 29546)) 367367)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 7920)) 76747)) 478610)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 576884)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 56232)) 1857988)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 13739)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 673750)) 26829)) 2010613)) 588489)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 57838)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 68354)) 70928)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 10120)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 3993)) 66990)) 252384)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 1 1548976)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 123222)) 1621664)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 389741)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 7920)) 63008)) 514723)) 2012439)) 375606)) 3408207)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 93137)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 105 56232)) 113102)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 840 29403)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 13090)) 43142)) 236324)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 12958)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 1 21571)) 91762)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 152625)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 686840)) 166364)) 1394437)) 297187)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 261536)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 53251)) 360910)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 7 44407)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 210 82654)) 56232)) 427900)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 26829)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 12958)) 87692)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 1187747)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 70928)) 782276)) 1310969)) 171160)) 580525)) 2711192)) 6573479)) 10638243)) 23283128)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 113102)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 29403)) 236324)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 210 17721)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 13739)) 109483)) 279466)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 193732)) 26697)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 160589)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 853204)) 1165373)) 242803)) 449812)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 210 66990)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 96393)) 123222)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 105 13090)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 387893)) 73953)) 233354)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 76945)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 210 56232)) 91641)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 123222)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 12958)) 184085)) 2197437)) 828553)) 3072102)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 462429)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 63008)) 514723)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 21 602096)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 427900)) 1455300)) 585651)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 13739)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 91641)) 608938)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 630 13739)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 116127)) 234861)) 853204)) 2621476)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 140 26576)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 13585)) 39666)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 123222)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 669119)) 184085)) 1578522)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 70928)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 86416)) 262504)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 82808)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 12947)) 13739)) 125939)) 375606)) 2484020)) 3849329)) 6488867)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 17721)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 16456)) 109483)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 13090)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 13739)) 30668)) 139678)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 8690)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 853204)) 1390169)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 116127)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 26576)) 139788)) 2464495)) 188353)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 26686)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 35530)) 87549)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 13739)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 60863)) 58146)) 152625)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 13739)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 49940)) 26829)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 2389607)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 125939)) 26686)) 2446477)) 137302)) 318989)) 2889172)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 13090)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 12958)) 44407)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 13090)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 13090)) 13739)) 152625)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 218284)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 105 853204)) 1187747)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 40414)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 43285)) 193039)) 2428437)) 251097)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 21 49940)) 26829)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 109362)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 124982)) 201003)) 303666)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 1926485)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 123222)) 1953171)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 13739)) 108218)) 58146)) 2079110)) 657294)) 3068483)) 5958304)) 13364186)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 445060)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 52294)) 534072)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 60863)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 12474)) 112508)) 657294)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 1654796)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 29546)) 1861574)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 325985)) 303666)) 2043745)) 845284)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 124982)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 33132)) 187990)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 3025)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 12837)) 26686)) 334224)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 420 69960)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 6226)) 93137)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 210 1578522)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 13739)) 1731147)) 113102)) 387486)) 3560062)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 782276)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 123222)) 921558)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 840 56232)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 140 13739)) 152625)) 1101650)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 29403)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 11825)) 31317)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 16588)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 1299958)) 81521)) 44275)) 1281104)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 657294)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 63008)) 782276)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 93137)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 840 123222)) 113102)) 1044780)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 4631)) 26829)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 140 13739)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 2167)) 47773)) 26829)) 123222)) 1310507)) 2902768)) 5818626)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 27236)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 152625)) 1214983)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 1114740)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 125939)) 1141426)) 1381347)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 44407)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 82654)) 56232)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 35 13739)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 60863)) 26829)) 152625)) 2662451)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 148192)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 1010240)) 177507)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 262504)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 123222)) 375606)) 1970023)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 13739)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 91762)) 31460)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 60863)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 160589)) 22374)) 267553)) 136961)) 2498254)) 3109458)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 20713)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 840 68343)) 23298)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 1281104)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 96393)) 1337336)) 860101)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 13090)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 521246)) 73953)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 14696)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 44099)) 123222)) 672144)) 2307569)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 13090)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 1857988)) 81444)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 60863)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 389741)) 267553)) 2062654)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 63008)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 191576)) 70928)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 6721)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 23661)) 32571)) 26686)) 348920)) 2844930)) 3160773)) 6339872)) 10242815)) 25320570)) 46313476)) 215996) 4800)
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P31
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 30 335872 raw7
noncomputable def fee7 := amount raw7
end Astra.P31
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P31
noncomputable def steps : Nat → Pulse
  | 1 => initial 335872 12 830295 initialValues
  | 2 => sample 30 335872 14 1660590 raw2
  | 3 => Pulse.add (sample 30 335872 11 2490885 Half3B0.raw) (sample 30 335872 11 2490885 Half3B1.raw)
  | 4 => sample 30 335872 9 3321180 raw4
  | 5 => sample 30 335872 6 4151475 raw5
  | 6 => sample 30 335872 4 4981770 raw6
  | 7 => sample 30 335872 1 5812065 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P31
end
