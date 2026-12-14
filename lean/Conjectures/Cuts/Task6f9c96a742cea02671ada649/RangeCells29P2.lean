import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms29P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P29
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,145912,20,462257953883,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 28 360448 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,506360,20,51924874551,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 28 360448 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,358500,362396,20,5268152371,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 28 360448 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,718948,1948,20,455689323,0,6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (operate false 28 360448 20 2 load2 load3 route5R2)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,720896,0,0,29171334,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 28 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,720896,0,0,951082,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 28 0 book2 book3 + 1)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P29
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 28 360448 raw5
noncomputable def fee5 := amount raw5
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P29
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,36513,20,77639637636,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 28 360448 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,396961,20,5475755147,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 28 360448 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,249100,471796,20,268606918,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 28 360448 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,609548,111348,20,6466849,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 28 360448 20 0 load3 load3 route6R0)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P29
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 28 360448 raw6
noncomputable def fee6 := amount raw6
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P29
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,255311,20,1038187029060,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 28 360448 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,107452,508307,20,146535240288,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 28 360448 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,467900,252996,20,19835574724,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 28 360448 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,720896,0,0,139876,12809,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 28 360448 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,720896,0,0,2540703169,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 28 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,720896,0,0,301795352,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 28 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,720896,0,0,32107700,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 28 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,720896,0,0,2770592,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 28 1 book2 book2 + 1)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P29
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
noncomputable def load4 := reload 28 360448 raw4
noncomputable def fee4 := amount raw4
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P29
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,287562,11,32573287,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 785180)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 26829)) 1725471)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 14872)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 20317)) 113575)) 1775103)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 14872)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 105171)) 135245)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 66825)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 35013)) 97768)) 255288)) 1938310)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 42 49599)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 35 696806)) 49632)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 420 219615)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 14872)) 231572)) 2252294)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 44187)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 14872)) 49632)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 840 55539)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 34760)) 217811)) 229064)) 2590929)) 2340998)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 131978)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 968)) 154781)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 512281)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 940291)) 1297461)) 169653)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 22803)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 119020)) 37675)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 120043)) 135245)) 186010)) 2434234)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 49632)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 61215)) 99264)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 630 26829)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 517044)) 59741)) 219285)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 26829)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 5445)) 163207)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 164560)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 49632)) 162272)) 220099)) 183524)) 2521541)) 2973300)) 5428434)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 59741)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 44187)) 119020)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 1090320)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 22803)) 2057440)) 207141)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 119020)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 240416)) 163207)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 14872)) 49632)) 551023)) 2302256)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 58806)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 156695)) 85635)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 49632)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 228701)) 126071)) 280819)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 26829)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 20317)) 163207)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 217811)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 59741)) 169653)) 267443)) 348084)) 2361062)) 2964126)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 58806)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 1573)) 91993)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 44022)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 49632)) 48136)) 108438)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 630 15422)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 119020)) 1898633)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 240416)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 34760)) 402688)) 2061840)) 240416)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 131978)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 38489)) 288673)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 42 14872)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 4114)) 108526)) 376794)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 140 34760)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 33)) 49599)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1 32021)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 156695)) 26829)) 1757492)) 110847)) 539066)) 2754576)) 6273575)) 11708455)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 140 217811)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 14872)) 267443)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 21 59741)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 58806)) 163207)) 437096)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 97768)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 49632)) 147400)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 3256)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 13728)) 35904)) 208615)) 708741)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 21131)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 105 1686729)) 70763)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 240416)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 49632)) 402688)) 1920699)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 88121)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 93654)) 102993)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 49632)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 33)) 99231)) 200761)) 2661692)) 981860)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 85635)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 156695)) 1784321)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 14872)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 222013)) 169653)) 2373019)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 14872)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 210 34760)) 112640)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 34760)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 33)) 49599)) 162272)) 2814317)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 49632)) 36003)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 104786)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 101805)) 126566)) 100507)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 163207)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 49632)) 565895)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 376794)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 49632)) 4114)) 470448)) 630399)) 1772364)) 3072564)) 4004792)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 61215)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 42 278003)) 146850)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 45595)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 21054)) 60467)) 439725)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 446875)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 49632)) 823669)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 97768)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 35 34760)) 147400)) 888173)) 2002231)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 33)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 70763)) 61248)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 104786)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 60467)) 228371)) 146883)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 14872)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 210 10846)) 25080)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 210 19470)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 49632)) 565895)) 1295063)) 38324)) 485353)) 3087403)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 376794)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 35 14872)) 524194)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 14872)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 85635)) 61215)) 573826)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 60467)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 26829)) 81521)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 54934)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 99)) 97669)) 148423)) 1013551)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 4081)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 24266)) 10593)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 426426)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 97768)) 441298)) 1748417)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 7 49599)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 61215)) 49632)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 228371)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 14872)) 49632)) 288838)) 196482)) 2337115)) 1274515)) 5536542)) 10053945)) 23492095)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 2398)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 93071)) 21868)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 17358)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 49632)) 18821)) 145849)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 162272)) 391666)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 14872)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 292875)) 146850)) 588698)) 1912988)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 47883)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 54934)) 87956)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 4081)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 14872)) 34859)) 200497)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 14872)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 21582)) 61215)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 451)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 441298)) 1517527)) 146399)) 284988)) 3001878)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 420 49632)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 34760)) 64504)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 46343)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 338470)) 131978)) 114136)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 21054)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 48268)) 135993)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 49632)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 105 107789)) 137874)) 185724)) 599456)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 376794)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 49632)) 539066)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 60467)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 112541)) 148423)) 1013551)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 45650)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 14872)) 80410)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 214654)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 1285504)) 11957)) 219615)) 227260)) 1278596)) 2548370)) 5489858)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 147400)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 34760)) 162272)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 46343)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 353342)) 131978)) 211904)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 140 164670)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 14872)) 214302)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 155562)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 22803)) 182391)) 410333)) 718278)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 4961)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 1226236)) 76186)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 49632)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 7 409981)) 64504)) 1841488)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 87956)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 49731)) 200497)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 351593)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 14872)) 17842)) 378422)) 299860)) 2376440)) 1343716)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 840 29480)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 14872)) 34925)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 162272)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 105 14872)) 197032)) 1605032)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 353342)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 14872)) 588698)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 140 182391)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 9911)) 205194)) 784729)) 1948914)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 71225)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 44187)) 119020)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 35 539066)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 14872)) 588698)) 1297461)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 49731)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 14872)) 99363)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 210 26829)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 29480)) 74184)) 59543)) 450956)) 2571976)) 2953709)) 4505336)) 11502458)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 164560)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 57343)) 200431)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 162272)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 1 14872)) 211904)) 1555235)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 250228)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 4961)) 646492)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 47795)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 205876)) 91982)) 722678)) 2252459)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 7161)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 893838)) 26829)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 49632)) 735548)) 1509365)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 336721)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 32714)) 363550)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 164560)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 57343)) 200431)) 520245)) 2309417)) 3280706)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 22803)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 935)) 37675)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 22803)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 1247829)) 37675)) 49632)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 14872)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 250228)) 485320)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 163207)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 19668)) 383955)) 1136773)) 1384768)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 21252)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 1260 22803)) 26829)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 86746)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 1178441)) 107063)) 76461)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 42 32714)) 378422)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 200431)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 935)) 162272)) 257774)) 535117)) 2132273)) 3060607)) 6492739)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 14872)) 22803)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 7 17523)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 840 5445)) 44187)) 107063)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 1914)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 1084622)) 31229)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 21 14872)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 401225)) 735548)) 1165483)) 169653)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 220748)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 21252)) 375859)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 840 22803)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 11957)) 37675)) 402688)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 29315)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 5445)) 44187)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 49632)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 785180)) 949377)) 64504)) 164560)) 559383)) 2635116)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 123981)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 162272)) 381755)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 22803)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 5445)) 136378)) 570856)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 29315)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 120373)) 44187)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 840 49632)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 878966)) 64504)) 220099)) 727551)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 42 720676)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 383955)) 1121901)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 22803)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 11957)) 37675)) 1687796)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 420 92191)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 5445)) 136378)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 149688)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 147400)) 55539)) 164560)) 156695)) 1752300)) 1905992)) 5554384)) 12652739)) 22167959)) 43265090)) 723734) 4480)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P29
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 28 360448 raw7
noncomputable def fee7 := amount raw7
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P29
noncomputable def steps : Nat → Pulse
  | 1 => initial 360448 11 830295 initialValues
  | 2 => sample 28 360448 13 1660590 raw2
  | 3 => Pulse.add (sample 28 360448 11 2490885 Half3B0.raw) (sample 28 360448 11 2490885 Half3B1.raw)
  | 4 => sample 28 360448 8 3321180 raw4
  | 5 => sample 28 360448 6 4151475 raw5
  | 6 => sample 28 360448 4 4981770 raw6
  | 7 => sample 28 360448 1 5812065 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P29
end
