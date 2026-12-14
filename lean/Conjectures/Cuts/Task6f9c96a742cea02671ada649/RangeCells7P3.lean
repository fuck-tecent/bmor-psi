import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,222026,20,1023239050977,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 6 1806336 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,2028362,20,104756068149,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 6 1806336 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1420257,2192415,20,9683578909,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 6 1806336 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3226593,386079,20,764657289,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (operate false 6 1806336 20 2 load2 load3 route5R2)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,44952313,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 6 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,1348935,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 6 0 book2 book3 + 1)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P7
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 6 1806336 raw5
noncomputable def fee5 := amount raw5
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1697130,20,9654565515,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 6 1806336 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1089024,2414442,20,434964866,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 6 1806336 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2895360,717312,20,9616201,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 6 1806336 20 0 load3 load3 route6R0)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P7
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 6 1806336 raw6
noncomputable def fee6 := amount raw6
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,553258,20,2645730999574,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 6 1806336 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,2359594,20,340673194141,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 6 1806336 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1751490,1861182,20,42054622414,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 6 1806336 20 5 load2 load2 route4R5)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3557826,54846,20,4910317950,0,8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (operate true 6 1806336 20 4 load2 load2 route4R4)
def route4R0 : Route := ⟨⟨5,3,0⟩,⟨0,1,0⟩,3612672,0,0,189225,16599,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 6 1806336 20 0 load2 load2 route4R0)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,531051070,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 6 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,51381364,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 6 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,4052460,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 6 1 book2 book2 + 1)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P7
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
noncomputable def load4 := reload 6 1806336 raw4
noncomputable def fee4 := amount raw4
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1365898,11,51473499,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.shiftLeft 42 4674681)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 7 371459)) 5784229)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 359832)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 35 104588)) 615076)) 6515520)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 1385648)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 56188)) 1481007)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 78100)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 56188)) 173459)) 1667380)) 7681982)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 173459)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 199056)) 229647)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 204380)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 147774)) 416438)) 749716)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 45870)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 18425)) 405702)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 104588)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 99308)) 134640)) 660946)) 1435137)) 9709194)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 56188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 5181)) 90178)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 56188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 56914)) 73271)) 151547)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 48301)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 630 38588)) 78683)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 840 19382)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 17083)) 75570)) 154077)) 337920)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 68970)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 11935)) 93841)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 446798)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 125884)) 500819)) 198429)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 53713)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 15532)) 56188)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 2585)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 18095)) 112090)) 13794)) 209473)) 849607)) 746053)) 12074931)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 840 71720)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 86966)) 80113)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 840 13794)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 104588)) 21296)) 209473)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 86493)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 62194)) 111265)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 7502)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 19844)) 199056)) 229647)) 353452)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 16907)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 30052)) 65307)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 3670205)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 140 359832)) 5151212)) 151547)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 255244)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 95359)) 2192278)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 105 130185)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 303644)) 56188)) 303644)) 2343825)) 6022423)) 821436)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 204380)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 7 44979)) 371459)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 167079)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 255244)) 526911)) 564212)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 30052)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 95359)) 165066)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 56188)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 56914)) 73271)) 316613)) 1450955)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 68970)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 19382)) 105776)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 161403)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 371459)) 255244)) 198429)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 125884)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 56188)) 150359)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 35 8393)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 13794)) 42394)) 95359)) 222079)) 1059080)) 2002242)) 10427417)) 14030423)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 18095)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 8393)) 96195)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 105 42394)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 105 7502)) 56188)) 191554)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 140 18095)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 56188)) 191554)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 19844)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 95359)) 39281)) 446798)) 359832)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 130185)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 14663)) 174185)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 28468)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 17083)) 84656)) 201905)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 25267)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 56188)) 130482)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 12606)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 9086)) 27720)) 199452)) 334565)) 997458)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 83732)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 121209)) 114653)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 18007)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 35 4191176)) 38467)) 341825)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 21 359832)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 95359)) 2552110)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 130185)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 56188)) 303644)) 2703657)) 4931300)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 167079)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 359832)) 526911)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 134640)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 56188)) 365013)) 1141987)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 420 17083)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 68970)) 178486)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 92653)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 140 129360)) 104588)) 719356)) 284262)) 1619376)) 9079070)) 1577202)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 24475)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 8393)) 96195)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 42394)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 112090)) 56188)) 191554)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 21 86493)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 840 56188)) 173459)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 420 296142)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 19437)) 571230)) 237149)) 377927)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 56188)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 44000)) 186373)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 13057)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 10461)) 31064)) 245036)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 420 30921)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 105215)) 56188)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 15114)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 167079)) 114653)) 33121)) 242979)) 359832)) 1301102)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 105 151547)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 26488)) 255244)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 9229)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 36377)) 56188)) 350603)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 49346)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 25597)) 56188)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 56188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 26224)) 57013)) 129360)) 455191)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 38819)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 40007)) 95007)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 56188)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 42394)) 86966)) 143407)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 56188)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 38819)) 73271)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 308)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 2647469)) 359832)) 3123582)) 129877)) 286561)) 671616)) 2296866)) 13639098)) 28004878)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 303644)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 167079)) 1444113)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 359832)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 230373)) 749716)) 1971024)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 73271)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 21 569888)) 234674)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 104588)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 125884)) 233948)) 1059806)) 3007301)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 8393)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 42394)) 95359)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 112090)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 840 173459)) 130185)) 151547)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 578732)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 56188)) 693528)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 105 27720)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 83732)) 45727)) 923901)) 511379)) 4523134)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 21 167079)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 18007)) 227172)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 130185)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 95359)) 208285)) 396726)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 103697)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 68871)) 130185)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 48400)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 6842)) 97746)) 255244)) 756558)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 47575)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 27049)) 103763)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 840 38819)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 48400)) 95007)) 134640)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 630 25993)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 56188)) 82181)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 56606)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 25993)) 42977)) 161403)) 155452)) 339020)) 1141987)) 6118794)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 58410)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 56606)) 92653)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 630 69091)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 64295)) 190300)) 227942)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 43186)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 58751)) 89023)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 6446)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 31757)) 24431)) 203819)) 509091)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 21 2070640)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 2647469)) 2430472)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 140 1611192)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 749716)) 1971024)) 5134129)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 42 129459)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 359832)) 500918)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 104588)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 35 104588)) 125884)) 233948)) 1115994)) 8085242)) 842369)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 56188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 634920)) 359832)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 56188)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 18007)) 258093)) 1109548)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 36894)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 78100)) 167079)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 56188)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 105 78100)) 186373)) 340538)) 1500301)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 630 56188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 68871)) 186373)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 48400)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 73172)) 104588)) 311432)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 38819)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 25993)) 204380)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 840 73271)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 42977)) 104797)) 129877)) 286561)) 576257)) 2200671)) 10594991)) 8022432)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 90849)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 69091)) 169532)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 64295)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 160633)) 134035)) 359832)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 17985)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 18425)) 104588)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 420 59653)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 18007)) 77352)) 174295)) 660946)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 33990)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 34826)) 95359)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 12969)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 42394)) 86966)) 138578)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 840 21912)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 25003)) 23298)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 583)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 5181)) 33990)) 78100)) 281732)) 986788)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 105 23892)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 630 56188)) 43274)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 56914)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 48301)) 113102)) 116545)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 630 38588)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 11935)) 63459)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 7 1052788)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 1667380)) 4060089)) 94776)) 308330)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 749716)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 42 359832)) 1121175)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 255244)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 129360)) 359832)) 1840839)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 191554)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 1053360)) 247742)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 140 18007)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 130185)) 56188)) 113366)) 1559195)) 2455915)) 6490407)) 1398705)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 95359)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 130185)) 151547)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 56188)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 56188)) 255244)) 455191)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 216425)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 25993)) 420805)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 56606)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 121209)) 204380)) 576257)) 815023)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 147774)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 18425)) 314853)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 17985)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 129360)) 104588)) 570097)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 56188)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 21 5181)) 90178)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 43219)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 56914)) 17083)) 56188)) 151547)) 839751)) 1807718)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 21912)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 30382)) 48301)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 36806)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 56188)) 56188)) 117271)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 56914)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 68970)) 161403)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 11935)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 73271)) 31317)) 255244)) 246730)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 3575)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 93841)) 35618)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 114796)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 2167)) 168817)) 206217)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 95359)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 2475)) 149072)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 114653)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 56188)) 2585)) 137753)) 167079)) 430034)) 732347)) 2985389)) 12282061)) 22079772)) 51215967)) 0) 960)
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P7
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 6 1806336 raw7
noncomputable def fee7 := amount raw7
end Astra.P7
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P7
noncomputable def steps : Nat → Pulse
  | 1 => initial 1806336 10 3943904 initialValues
  | 2 => sample 6 1806336 12 7887808 raw2
  | 3 => Pulse.add (sample 6 1806336 10 11831712 Half3B0.raw) (sample 6 1806336 10 11831712 Half3B1.raw)
  | 4 => sample 6 1806336 8 15775616 raw4
  | 5 => sample 6 1806336 6 19719520 raw5
  | 6 => sample 6 1806336 3 23663424 raw6
  | 7 => sample 6 1806336 1 27607328 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P7
end
