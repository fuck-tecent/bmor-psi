import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells17P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells17P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms17P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P17
def route5R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,278904,20,268662406137,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R6 := held (operate false 16 638976 20 6 load2 load3 route5R6)
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,917880,20,42460302753,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 16 638976 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,483767,794185,20,6240226495,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 16 638976 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1122743,155209,20,825686758,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 16 638976 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,91804812,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 16 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,7373112,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 16 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,296172,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 16 0 book2 book3 + 1)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P17
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | 6 => ⟨route5R6,z5R6.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 16 638976 raw5
noncomputable def fee5 := amount raw5
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P17
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,442986,20,10424148726,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 16 638976 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,8872,1073090,20,934226517,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 16 638976 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,647848,630104,20,57075462,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 16 638976 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,1687401,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (Collapse.priceWord 16 0 book3 book3 + 1)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P17
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 16 638976 raw6
noncomputable def fee6 := amount raw6
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P17
def route4R9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,114822,20,1724102079232,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R9 := held (operate true 16 638976 20 9 load2 load2 route4R9)
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,753798,20,337026851601,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 16 638976 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,319686,958266,20,64181912028,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 16 638976 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,958662,319290,20,11833127564,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 16 638976 20 6 load2 load2 route4R6)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,1277952,0,0,51984,5630,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 16 638976 20 0 load2 load2 route4R0)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,2093392952,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (Collapse.priceWord 16 5 book2 book2 + 1)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,351003400,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 16 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,54731568,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 16 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,7591504,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 16 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,829920,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 16 1 book2 book2 + 1)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P17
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
noncomputable def load4 := reload 16 638976 raw4
noncomputable def fee4 := amount raw4
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P17
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,607068,11,7313370,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 140 1983828)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 239734)) 2889414)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 202224)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 202224)) 522104)) 3243328)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 63602)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 79860)) 75790)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 274615)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 21560)) 319880)) 265826)) 4287536)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 59422)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 15950)) 163020)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 189750)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 67628)) 231792)) 293150)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 210 19877)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 155650)) 171633)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 87802)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 90464)) 127468)) 337183)) 643621)) 4934006)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 464651)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 749650)) 1234178)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 27390)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 440935)) 51051)) 2397428)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 35 113366)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 25322)) 202224)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 92334)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 150051)) 97933)) 429770)) 3015782)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 37730)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 93720)) 57453)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 155386)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 106491)) 213389)) 202224)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 55176)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 12188)) 118778)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 27390)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 202224)) 1781604)) 959904)) 148896)) 524381)) 3707979)) 8470308)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 7 155650)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 239734)) 585706)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 202224)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 171633)) 350471)) 939620)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 63602)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 79860)) 75790)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 51051)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 21560)) 96316)) 489390)) 1983828)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 59422)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 72094)) 90926)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 114180)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 160182)) 143748)) 178970)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 840 67628)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 19855)) 68233)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 23661)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 9042)) 105182)) 43538)) 95018)) 524942)) 2630298)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 413600)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 769527)) 464651)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 202224)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 108768)) 358160)) 1781604)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 93720)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 23661)) 121110)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 430056)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 140 113366)) 556424)) 155650)) 2303708)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 82346)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 110737)) 107668)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 5599)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 63129)) 55913)) 402226)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 14443)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 19723)) 52173)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 51051)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 876018)) 905586)) 1482008)) 165616)) 557876)) 3135660)) 6166600)) 16115176)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 319880)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 430056)) 475530)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 119548)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 189750)) 233728)) 1025772)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 51051)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 293018)) 222684)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 35 138622)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 12188)) 202224)) 606166)) 1558920)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 227832)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 45144)) 288596)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 45265)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 15950)) 66825)) 384791)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 59422)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 72094)) 90926)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 80146)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 2838)) 140910)) 178970)) 490820)) 2459358)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 3201396)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 51051)) 3614996)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 126368)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 319880)) 328592)) 4106982)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 202224)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 58003)) 300157)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 2277)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 93720)) 57453)) 464651)) 4983000)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 23661)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 309001)) 34540)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 42 34595)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 6182)) 120186)) 464596)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 6512)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 59686)) 114180)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 210 79013)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 21 319880)) 202224)) 1784871)) 224917)) 704330)) 5626214)) 3285084)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 876018)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 319880)) 1078242)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 430056)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 35 31504)) 550242)) 1553772)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 114180)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 109670)) 303930)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 30591)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 37532)) 164692)) 434060)) 2223562)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 212399)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 23716)) 239734)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 63602)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 79860)) 75790)) 290312)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 12188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 164230)) 92048)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 12188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 13860)) 31284)) 60764)) 319880)) 556138)) 2889414)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 3440107)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 319880)) 3642331)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 51051)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 126368)) 491986)) 4055931)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 82346)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 183821)) 218405)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 210 300157)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 55440)) 358160)) 629772)) 4794163)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 105 2277)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 93720)) 57453)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 42 23661)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 224070)) 34540)) 178563)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 51051)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 16456)) 155650)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 85591)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 2097832)) 25322)) 91773)) 206701)) 471053)) 5888586)) 3922391)) 12733226)) 29606764)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 105 319880)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 543664)) 905586)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 522104)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 227832)) 677754)) 1781604)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 37510)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 31504)) 120186)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 80146)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 26730)) 114180)) 239734)) 2889414)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 68134)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 93720)) 84084)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 30591)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 67100)) 164692)) 198264)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 21 22792)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 27335)) 73843)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 26862)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 840 12188)) 90464)) 124894)) 568612)) 3364944)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 40018)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 4301)) 118063)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 227546)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 97933)) 429770)) 3799576)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 57453)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 51051)) 151173)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 121055)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 119878)) 247423)) 522104)) 4491773)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 85008)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 79013)) 136059)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 7 84282)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 300157)) 227546)) 319880)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 55440)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 23661)) 82830)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 140 55176)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 34540)) 27390)) 148896)) 108768)) 905586)) 5463524)) 4240962)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 105 1461724)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 319880)) 1663948)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 42 543664)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 202224)) 673794)) 2569534)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 140 290312)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 35 46574)) 445962)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 164230)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 12188)) 227832)) 648186)) 3475120)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 110176)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 82676)) 147686)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 21 88044)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 17787)) 168190)) 261866)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 94886)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 41503)) 121517)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 93720)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 134101)) 30591)) 114180)) 178970)) 490820)) 4443186)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 420 118679)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 18370)) 120186)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 1234178)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 202224)) 1461724)) 3011360)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 113443)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 57453)) 164494)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 51051)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 51051)) 319880)) 315667)) 4773241)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 126368)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 167354)) 246246)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 79013)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 25322)) 183821)) 464651)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 143264)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 102729)) 172832)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 108768)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 38280)) 19723)) 144221)) 299200)) 732754)) 5580894)) 5458948)) 12147520)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 1461724)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 210 319880)) 1663948)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 202224)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 60764)) 522104)) 2367310)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 15950)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 202224)) 130130)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 138556)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 155650)) 290312)) 361922)) 3113198)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 164230)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 840 12188)) 227832)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 30701)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 119548)) 58839)) 289179)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 31504)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 45265)) 154429)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 3773)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 59422)) 42977)) 217481)) 550242)) 4123306)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 24420)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 41503)) 51051)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 7 2607682)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 464651)) 3357332)) 108504)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 227546)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 113443)) 527703)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 57453)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 51051)) 151173)) 692197)) 4700014)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 30118)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 23661)) 57508)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 75856)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 1683)) 200541)) 126368)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 73634)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 32956)) 134398)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 18403)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 88858)) 15950)) 97416)) 200002)) 448470)) 5833146)) 5004472)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 58960)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 105 1983828)) 114004)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 105 202224)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 202224)) 522104)) 3357332)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 210 63602)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 79860)) 75790)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 319880)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 163020)) 380644)) 265826)) 4401540)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 630 114180)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 118679)) 345972)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 151756)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 97702)) 307406)) 484528)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 21 164230)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 1260 12188)) 227832)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 630 30701)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 420 88044)) 31504)) 58839)) 289179)) 994158)) 5226980)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 1812932)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 749650)) 3047110)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 51051)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 25322)) 820578)) 4210360)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 300157)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 93720)) 319880)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 57453)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 62216)) 151173)) 464651)) 5258484)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 55176)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 12188)) 118778)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 210 27390)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 10879)) 51051)) 148896)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 75856)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 53911)) 119878)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 1683)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 1260 57453)) 16181)) 121561)) 200541)) 245146)) 6045292)) 6771380)) 11713636)) 25958988)) 55245872)) 455972) 2560)
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P17
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 16 638976 raw7
noncomputable def fee7 := amount raw7
end Astra.P17
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P17
noncomputable def steps : Nat → Pulse
  | 1 => initial 638976 13 1752846 initialValues
  | 2 => sample 16 638976 15 3505692 raw2
  | 3 => Pulse.add (sample 16 638976 12 5258538 Half3B0.raw) (sample 16 638976 12 5258538 Half3B1.raw)
  | 4 => sample 16 638976 10 7011384 raw4
  | 5 => sample 16 638976 7 8764230 raw5
  | 6 => sample 16 638976 4 10517076 raw6
  | 7 => sample 16 638976 1 12269922 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P17
end
