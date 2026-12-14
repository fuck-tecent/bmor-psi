import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P5
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms19P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P19
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,538749,20,119197574734,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 18 565248 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,226014,877983,20,15639608678,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 18 565248 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,791262,339234,20,1852596777,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 18 565248 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,186070833,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 18 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,13685951,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 18 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,509796,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 18 0 book2 book3 + 1)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P19
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 18 565248 raw5
noncomputable def fee5 := amount raw5
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P19
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,235099,20,25000672170,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 18 565248 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,800347,20,2030907433,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 18 565248 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,487611,642885,20,113710968,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 18 565248 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1052859,77637,20,3111696,0,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 18 565248 20 0 load3 load3 route6R0)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P19
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 18 565248 raw6
noncomputable def fee6 := amount raw6
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P19
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,277151,20,1249545304893,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 18 565248 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,842399,20,212498344154,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 18 565248 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,529665,600831,20,34983527745,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 18 565248 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1094913,35583,20,5526198382,0,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 18 565248 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,1130496,0,0,83521,8139,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 18 565248 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,826830186,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 18 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,114972662,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 18 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,14311092,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 18 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,1432284,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 18 1 book2 book2 + 1)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P19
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
noncomputable def load4 := reload 18 565248 raw4
noncomputable def fee4 := amount raw4
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P19
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,496697,11,14357196,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 21 25663)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 616297)) 897424)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 630 406747)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 202466)) 413831)) 1720323)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 840 382052)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 42746)) 389136)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 30613)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 50655)) 56276)) 456577)) 2567917)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 18579)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 98758)) 69091)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 1760)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 7084)) 27423)) 173173)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 2827)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 32681)) 148775)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 11550)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 9009)) 28204)) 188067)) 252307)) 3138509)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 822899)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 1148675)) 928037)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 24695)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 279235)) 311399)) 2102375)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 18579)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 16115)) 208098)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 24167)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 76318)) 105138)) 249876)) 2700093)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 48081)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 7084)) 172502)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 251328)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 49830)) 408100)) 205249)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 382052)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1 18579)) 389136)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 456577)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 517979)) 73623)) 481272)) 822899)) 2910479)) 3133856)) 5247099)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 17083)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 80443)) 41778)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 174933)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 7084)) 200596)) 223234)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 24244)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 105138)) 25663)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 630 41778)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 148104)) 42449)) 215182)) 607717)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 2472063)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 797236)) 2497726)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 105138)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 399487)) 231968)) 3320625)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 206602)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 7084)) 588654)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 840 209550)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 25146)) 78639)) 312367)) 613349)) 3985784)) 1046133)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 121187)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 7084)) 146850)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 25663)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 7084)) 41778)) 336369)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 105 24695)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 17347)) 80971)) (Nat.shiftLeft (Nat.add (Nat.add 1 (Nat.shiftLeft 105 2127070)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 181456)) 2949969)) 120230)) 427977)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 25663)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 433763)) 32747)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 325776)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 22715)) 328724)) 571648)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 73623)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 279235)) 286704)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 180939)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 24695)) 17083)) 189519)) 591602)) 947782)) 3854565)) 6090018)) 13376726)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 24695)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 25817)) 101013)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 7 68079)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 7084)) 69685)) 206261)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 616297)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 7084)) 1229646)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 415184)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 7084)) 797236)) 1255309)) 2166329)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 30613)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 126830)) 56276)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 79134)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 33704)) 295405)) 287188)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 24695)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 83138)) 98318)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 25663)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 17611)) 32747)) 356389)) 822899)) 4293399)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 202466)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 2127070)) 985875)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 25663)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 80971)) 49830)) 3910181)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 50512)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 7084)) 174933)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 251328)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 25663)) 408100)) 207680)) 4117300)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 126830)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 210 2948)) 325776)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 17611)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 25663)) 91234)) 332860)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 33704)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 103785)) 136521)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 1371106)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 140 591602)) 24695)) 2650582)) 268906)) 526317)) 4863881)) 5530129)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 420 41778)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 174933)) 223234)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 7084)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 148775)) 440847)) 423830)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 174933)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 7084)) 200596)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 24695)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 7084)) 30613)) 275121)) 1046133)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 210 42042)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 25663)) 101167)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 140 79134)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 85470)) 184272)) 230912)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 8041)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 1580645)) 33704)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 42 1488058)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 25663)) 406747)) 1694660)) 1640012)) 526317)) 1377530)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 613349)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 42746)) 620433)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 56276)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 25663)) 106931)) 687874)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 98758)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 20339)) 104082)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 7084)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 2827)) 51711)) 131505)) 870980)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 28204)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 24695)) 37213)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 7084)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 41778)) 32747)) 193985)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 25663)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 822899)) 1369093)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 25663)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 279235)) 286704)) 50358)) 3445805)) 299123)) 1242263)) 5854816)) 14645631)) 25172433)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 189519)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 105138)) 231297)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 630 174933)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 25663)) 182017)) 412753)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 156772)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 24167)) 182435)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 140 43637)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 50512)) 76318)) 287573)) 871761)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 69795)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 25663)) 76879)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 2948)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 7084)) 2222605)) 144320)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 21 415184)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 616297)) 871761)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 24695)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 7084)) 406747)) 1694660)) 2392588)) 1340790)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 105138)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 41778)) 189519)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 32681)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 25663)) 207614)) 380072)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 17083)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 132)) 42614)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 24695)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 25663)) 30613)) 67441)) 620433)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 8613)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 43428)) 15697)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 2039499)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 25663)) 2836735)) 84788)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 126830)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 7084)) 1148675)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 7 968)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 102817)) 183887)) 25663)) 1173370)) 3052324)) 786192)) 6044335)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 28600)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 7084)) 175450)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 25663)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 49830)) 41778)) 364969)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 50655)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 2431)) 76318)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 98758)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 1260 7084)) 124421)) 126830)) 537548)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 21 1900910)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 181456)) 2723809)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 105 25663)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 433763)) 32747)) 3080198)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 24695)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 492316)) 98318)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 180939)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 24695)) 17083)) 189519)) 616297)) 4003285)) 802967)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 101013)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 79431)) 126830)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 420 32747)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 24244)) 209550)) 275946)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 105138)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 613349)) 2271467)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 797236)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 18579)) 804320)) 2910479)) 511159)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 56276)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 104082)) 183106)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 42 216271)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 206602)) 249975)) 366322)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 174933)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 7084)) 200596)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 7084)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 25663)) 77154)) 209550)) 225291)) 1004355)) 4293399)) 5734289)) 11472373)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 630 25146)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 3905)) 49841)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 25663)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 394273)) 32747)) 174933)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 822899)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 76318)) 928037)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 7084)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 7084)) 25663)) 1179288)) 2729023)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 156772)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 105138)) 182435)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 198946)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 22715)) 201894)) 414403)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 140 73623)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 1260 279235)) 286704)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 199518)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 1496)) 206602)) 573023)) 663707)) 4192386)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 2272435)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 231297)) 2888732)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 7084)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 148775)) 440847)) 3502081)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 174933)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 7084)) 200596)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 21 24695)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 25663)) 30613)) 275121)) 4124384)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 59125)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 104082)) 84788)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 216271)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 189519)) 249975)) 268004)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 210 24695)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 13123)) 85195)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 76318)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 105 2101407)) 1193555)) 101013)) 105138)) 724581)) 4497823)) 5653329)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 183887)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 25663)) 797236)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 80971)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 25663)) 131626)) 847066)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 35 98758)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 7084)) 124421)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 7 18579)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 28204)) 232694)) 138589)) 1054867)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 24695)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 105 7084)) 156772)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 56276)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 21692)) 161414)) 231297)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 35 79134)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 2948)) 94864)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 210 17611)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 893673)) 25663)) 91234)) 101948)) 518485)) 1463363)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 1279476)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 565939)) 1304171)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 42 189519)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 181456)) 231297)) 1895773)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 25663)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 433763)) 32747)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 43637)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 174933)) 76318)) 571648)) 2483459)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 25663)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 2948)) 67441)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 24695)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 7084)) 30613)) 93104)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 59125)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 18579)) 66209)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 77638)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 29260)) 24211)) 103301)) 85569)) 191422)) 3313442)) 3917265)) 14402509)) 23120713)) 51302031)) 1839717) 2880)
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P19
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 18 565248 raw7
noncomputable def fee7 := amount raw7
end Astra.P19
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P19
noncomputable def steps : Nat → Pulse
  | 1 => initial 565248 12 1434146 initialValues
  | 2 => sample 18 565248 14 2868292 raw2
  | 3 => Pulse.add (sample 18 565248 12 4302438 Half3B0.raw) (sample 18 565248 12 4302438 Half3B1.raw)
  | 4 => sample 18 565248 9 5736584 raw4
  | 5 => sample 18 565248 6 7170730 raw5
  | 6 => sample 18 565248 4 8604876 raw6
  | 7 => sample 18 565248 1 10039022 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P19
end
