import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms13P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P13
def route5R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,102298,20,560552954587,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R6 := held (operate false 12 864256 20 6 load2 load3 route5R6)
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,966554,20,82351978236,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 12 864256 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,451127,1277385,20,11251256427,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 12 864256 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1315383,413129,20,1386317663,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 12 864256 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,144326734,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 12 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,10942796,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 12 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,418152,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 12 0 book2 book3 + 1)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P13
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | 6 => ⟨route5R6,z5R6.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 12 864256 raw5
noncomputable def fee5 := amount raw5
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P13
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,441407,20,18246952592,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 12 864256 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,1305663,20,1532381560,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 12 864256 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,790235,938277,20,88220640,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 12 864256 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1654491,74021,20,2471184,0,8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 12 864256 20 0 load3 load3 route6R0)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P13
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 12 864256 raw6
noncomputable def fee6 := amount raw6
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P13
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,627445,20,781271358992,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 12 864256 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,112019,1379682,20,138367738348,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 12 864256 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,976275,752237,20,23723358366,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 12 864256 20 6 load2 load2 route4R6)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,1728512,0,0,70756,7107,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 12 864256 20 0 load2 load2 route4R0)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,3902600216,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (Collapse.priceWord 12 5 book2 book2 + 1)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,608156768,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 12 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,88087672,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 12 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,11394153,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 12 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,1177316,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 12 1 book2 book2 + 1)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P13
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
noncomputable def load4 := reload 12 864256 raw4
noncomputable def fee4 := amount raw4
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P13
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,780516,11,11172204,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 1293116)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 80212)) 2550647)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 237732)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 351472)) 572154)) 3271609)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 105 141405)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 87285)) 247137)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 35 283173)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 44627)) 318758)) 350086)) 4468035)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 32329)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 449790)) 62491)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 95711)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 33528)) 175923)) 574002)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 86031)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 27665)) 149776)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 88)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 136521)) 36663)) 212938)) 871409)) 5390275)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 671)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 42 35068)) 62491)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 29029)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 86284)) 86691)) 162316)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 630 2508)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 958694)) 2014353)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 1257531)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 271260)) 1337743)) 3307469)) 474188)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 237732)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 253396)) 572154)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 272800)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 105732)) 414205)) 923626)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 15664)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 1980)) 332442)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 88)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 630 30162)) 32329)) 208769)) 379049)) 1530848)) 5760150)) 6683391)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 35156)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 61721)) 369578)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 6985)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 11011)) 76186)) 520025)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 19954)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 86031)) 107910)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 840 62491)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 35497)) 90156)) 195195)) 620796)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 105 36575)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 105 2550647)) 146575)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 334422)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 105 491854)) 1100099)) 3655916)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 208769)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 369490)) 271260)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 334422)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 35585)) 27665)) 351472)) 878482)) 5328081)) 941732)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 98076)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 141405)) 370876)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 87285)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 17952)) 102949)) 618013)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 159610)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 46607)) 238656)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 1260 208681)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 30162)) 241010)) 285351)) 799084)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 35156)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 11110)) 174075)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 35 35585)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 98318)) 50490)) 220770)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 1177)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 2550647)) 658185)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 607222)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 512281)) 253396)) 941644)) 3560304)) 430122)) 1435819)) 7736113)) 14704910)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 140 80212)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 208681)) 80300)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 600237)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 93786)) 607222)) 351472)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 27665)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 173096)) 63250)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 17864)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 46695)) 236566)) 316558)) 1310166)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 28182)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 96129)) 141405)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 87285)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 17952)) 102949)) 247137)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 49071)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 840 94941)) 113740)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 7 7084)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 1260 88)) 46607)) 287727)) 379137)) 1917388)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 36663)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 35585)) 70235)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 42 32329)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 105 2550647)) 1231010)) 128469)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 607222)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 44715)) 941644)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 512281)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 219780)) 738914)) 1195040)) 4261598)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 840 88)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 62491)) 208769)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 21 11110)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 21 50490)) 46695)) 525547)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 89903)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 80300)) 96888)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 257686)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 210 44627)) 35585)) 285351)) 190674)) 781594)) 6540985)) 2711159)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 22649)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 17864)) 102861)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 204149)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 12001)) 238843)) 135278)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 28182)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 47619)) 93786)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 112552)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 1260 11099)) 130504)) 237534)) 393525)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 7 1546512)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 80300)) 2550647)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 607222)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 7 240636)) 701008)) 2902119)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 208681)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 46695)) 525459)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 210 113223)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 208681)) 11099)) 339856)) 607739)) 3888478)) 2546775)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 88)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 58234)) 150535)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 254287)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 35585)) 265397)) 271260)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 210 158862)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 87285)) 248765)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 2178)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 20779)) 257686)) 349536)) 622732)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 35585)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 840 105820)) 80212)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 29051)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 18029)) 46607)) 208681)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 17864)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 30162)) 32417)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 42 1337831)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 80300)) 1004135)) 1546512)) 2443914)) 288893)) 1257619)) 7728281)) 10695795)) 30066443)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 35 265397)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 209352)) 300982)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 93786)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 80212)) 379137)) 607222)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 22649)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 34694)) 339427)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 35585)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 226633)) 148808)) 386122)) 1172391)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 420 208681)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 840 88)) 334334)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 40590)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 11022)) 58234)) 484869)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 33440)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 110605)) 113740)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 21 11110)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 140 44627)) 46695)) 287727)) 572154)) 1945053)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 1628)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 36663)) 29722)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 15829)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 13530)) 92202)) 143033)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 13486)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 3015980)) 15664)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 208681)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 46695)) 525459)) 4369475)) 336050)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 334422)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 120725)) 484869)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 35585)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 96888)) 244937)) 870991)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 285351)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 105820)) 365563)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 29051)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 173987)) 78155)) 64636)) 494032)) 1306602)) 5664219)) 2902119)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 12001)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 44627)) 47586)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 21 31933)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 54131)) 204435)) 128876)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 208681)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 150447)) 334422)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 17644)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 10956)) 28666)) 525459)) 398541)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 420 15664)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 110605)) 113740)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 7 1212816)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 21 35585)) 1829685)) 2539790)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 208681)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 46695)) 525459)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 334422)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 18029)) 69256)) 484869)) 958694)) 5090437)) 970695)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 21 190905)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 35585)) 265397)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 35 148896)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 76373)) 164725)) 345609)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 136961)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 80212)) 285351)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 22649)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 35585)) 51700)) 471383)) 701008)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 38115)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 173987)) 62491)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 140 12001)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 840 44627)) 47586)) 271172)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 187902)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 30162)) 204435)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 840 11099)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 2903263)) 57233)) 162547)) 258566)) 400048)) 1275340)) 7625420)) 10718444)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 1 640662)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 386122)) 871409)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 685377)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 29051)) 894058)) 1293116)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 173987)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 80212)) 220682)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 269665)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 150447)) 604087)) 337557)) 2329965)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 840 18029)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 17776)) 33693)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 35 74492)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 44627)) 110077)) 242374)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 140 15829)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 30162)) 92202)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 48554)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 87285)) 185515)) 157949)) 545974)) 3491312)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 88)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 51700)) 105820)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 840 15664)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 9152)) 44627)) 193105)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 210 173987)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 1111)) 207570)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 105 720962)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 871409)) 1293116)) 2998204)) 271260)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 298837)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 44627)) 334422)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 399652)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 29051)) 608333)) 620147)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 173987)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 80212)) 220682)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 234597)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 86284)) 151448)) 269665)) 337557)) 1371271)) 5521274)) 4609352)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 44715)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 69256)) 150447)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 840 15664)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 39842)) 224345)) 237732)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 630 44627)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 68684)) 124839)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 2651)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 32329)) 46695)) 206701)) 572154)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 35585)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 20130)) 84139)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 87285)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 2137586)) 102949)) 221100)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 140 720962)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 334422)) 958694)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 87285)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 35585)) 283173)) 102949)) 2164525)) 3719166)) 888041)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 241098)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 369490)) 271260)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 7 128381)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 42 80212)) 157432)) 721050)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 173987)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 80212)) 220682)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 136521)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 840 62491)) 172106)) 337557)) 992222)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 64757)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 57662)) 93786)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 630 141405)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 69256)) 247137)) 237732)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 1260 15664)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 39842)) 224345)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 19030)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 35585)) 88)) 46607)) 332442)) 572154)) 1599444)) 7238066)) 12443541)) 23973015)) 55383064)) 1378135) 1920)
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P13
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 12 864256 raw7
noncomputable def fee7 := amount raw7
end Astra.P13
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P13
noncomputable def steps : Nat → Pulse
  | 1 => initial 864256 12 2253659 initialValues
  | 2 => sample 12 864256 14 4507318 raw2
  | 3 => Pulse.add (sample 12 864256 12 6760977 Half3B0.raw) (sample 12 864256 12 6760977 Half3B1.raw)
  | 4 => sample 12 864256 9 9014636 raw4
  | 5 => sample 12 864256 7 11268295 raw5
  | 6 => sample 12 864256 4 13521954 raw6
  | 7 => sample 12 864256 1 15775613 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P13
end
