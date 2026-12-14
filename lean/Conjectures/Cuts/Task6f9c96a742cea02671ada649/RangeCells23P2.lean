import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells23P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells23P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms23P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P23
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,19667,20,1303278294470,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 22 458752 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,478419,20,129799485603,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 22 458752 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,333556,583948,20,11675682478,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 22 458752 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,792308,125196,20,898388409,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (operate false 22 458752 20 2 load2 load3 route5R2)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,51673944,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 22 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,1525820,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 22 0 book2 book3 + 1)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P23
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 22 458752 raw5
noncomputable def fee5 := amount raw5
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P23
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,409947,20,11486975546,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 22 458752 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,265083,603616,20,506426292,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 22 458752 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,723835,193669,20,11002489,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 22 458752 20 0 load3 load3 route6R0)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P23
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 22 458752 raw6
noncomputable def fee6 := amount raw6
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P23
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,88139,20,3516191253608,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 22 458752 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,546891,20,440432471136,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 22 458752 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,402029,515475,20,52890714184,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 22 458752 20 5 load2 load2 route4R5)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,860781,56723,20,6008212961,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (operate true 22 458752 20 4 load2 load2 route4R4)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,917504,0,0,211600,17843,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 22 458752 20 0 load2 load2 route4R0)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,632254816,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 22 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,59557144,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 22 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,917504,0,0,4592640,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 22 1 book2 book2 + 1)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P23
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
noncomputable def load4 := reload 22 458752 raw4
noncomputable def fee4 := amount raw4
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P23
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,341475,11,59185231,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 52756)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 105 163614)) 935990)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 163614)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 44880)) 450450)) 1431320)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 163097)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 271601)) 215853)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 126643)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 9009)) 170390)) 657668)) 1934526)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 52756)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 37884)) 2383832)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 52756)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 334950)) 105512)) 2438700)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 140 16984)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 346687)) 148643)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 32164)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 42911)) 42009)) 579249)) 2917046)) 2779876)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 210 51106)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 38412)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 2849)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 45749)) 103862)) 101013)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 1907224)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 101013)) 1959980)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 103862)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 52756)) 331716)) 2070838)) 260238)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 279697)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 52756)) 341561)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 163614)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 191950)) 303380)) 450505)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 52756)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 61039)) 126643)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 7 495330)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 35 16984)) 37884)) 1843886)) 727628)) 1007105)) 2816561)) 6370936)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 105 163097)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 261316)) 181258)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 125884)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 160380)) 186923)) 658427)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 37884)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 140 4499)) 45023)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 42911)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 42911)) 52756)) 54868)) 1008964)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 42 24519)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 840 12694)) 40062)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 6435)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 52756)) 2010844)) 105512)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 48257)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 52756)) 389818)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 462770)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 51106)) 52756)) 472615)) 521477)) 2221868)) 1167694)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 113707)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 52756)) 149611)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 9845)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 420 51106)) 62601)) 331716)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 617969)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 163614)) 1553959)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 450450)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 170973)) 495330)) 2049289)) 512490)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 105 170214)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 52756)) 296857)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 52756)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 16984)) 90640)) 357896)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 630 6611)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 9845)) 37884)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 4499)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 7139)) 517)) 45100)) 54868)) 511665)) 3552439)) 4537423)) 12856756)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 42 1584)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 33462)) 6006)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 14696)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 37884)) 2076184)) 41756)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 52756)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 21 563156)) 478346)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 210 32164)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 42911)) 42009)) 1057595)) 2172808)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 420 51106)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 38412)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 101013)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 6182)) 227854)) 103862)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 26147)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 420 9845)) 48257)) (Nat.shiftLeft (Nat.add (Nat.add 840 (Nat.shiftLeft 105 22143)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 52756)) 1681977)) 101013)) 384472)) 3325168)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 113707)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 52756)) 341561)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 105 61864)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 163614)) 170808)) 775027)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 191950)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 630 187682)) 253220)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 840 14872)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 440)) 16544)) 478786)) 1249215)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 105 14872)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 35772)) 16984)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 840 31273)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 1969)) 84029)) 69740)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 18161)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 1881770)) 286209)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 163097)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 107624)) 61039)) 784311)) 2220735)) 163097)) 1780757)) 5646399)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 3234)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 7139)) 41118)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 140 5346)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 105 52756)) 48257)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 24519)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 59191)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 37884)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 1260 52756)) 54868)) 172986)) 161964)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 46574)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 19965)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 7139)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 1730234)) 11638)) 87692)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 21 52756)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 7 131659)) 442574)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 9845)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 49907)) 51106)) 62601)) 1037003)) 1882320)) 448756)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 81092)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 9845)) 182105)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 51106)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 37884)) 141328)) 244706)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 20900)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 16984)) 37884)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 7876)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 7876)) 52756)) 82764)) 440902)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 7 163614)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 495330)) 495330)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 42 126643)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 37884)) 187682)) 1656204)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 35 2112)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 16984)) 37884)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 630 6611)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 7139)) 9845)) 37884)) 101013)) 1896642)) 1916838)) 3681304)) 10816718)) 21570406)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 40601)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 33462)) 58762)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 840 77979)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 14872)) 115863)) 204215)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 35772)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 1780878)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 35 16984)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 510400)) 495330)) 1871518)) 337062)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 48257)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 42911)) 58102)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 51106)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 12694)) 91168)) 110858)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 840 52756)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 46574)) 58938)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 840 22110)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 22143)) 74866)) 131659)) 389818)) 3267066)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 128106)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 105 16984)) 165990)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 630 9108)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 52756)) 1402280)) 218746)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 210 341561)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 551518)) 394317)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 191950)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 37884)) 440902)) 1249215)) 1774795)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 2112)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 1260 7876)) 30008)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 35772)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 54725)) 84029)) 54868)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 18161)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 18161)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 1260 125708)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 215853)) 1881770)) 132440)) 153769)) 200981)) 3517668)) 3924360)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 61039)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 35 16984)) 98923)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 630 52756)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 7139)) 93874)) 168663)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 48257)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 172986)) 109208)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 16984)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 42 6182)) 69740)) 320078)) 274175)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 26147)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 1704087)) 78903)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 935990)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 9845)) 1037003)) 1835746)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 51106)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 52756)) 278960)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 9845)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 37884)) 128106)) 113707)) 432729)) 2935350)) 716749)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 44880)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 630 44880)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 17204)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 14806)) 55154)) 198649)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 35 1120614)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 495330)) 1615944)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 420 187682)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 14872)) 225566)) 2776818)) 317438)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 35772)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 52756)) 52756)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 62084)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 33462)) 80245)) 136785)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 37884)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 840 35772)) 54868)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 67210)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 1546765)) 107723)) 85371)) 186527)) 440462)) 3336806)) 4381509)) 10648055)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 21 (Nat.shiftLeft 210 52756)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 48257)) 105512)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 42911)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 52756)) 103862)) 163614)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 52756)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 46574)) 58938)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 22110)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 420 204798)) 97009)) 131659)) 495330)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 630 9108)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 78903)) 61864)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 7711)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 9845)) 108724)) 163097)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 52756)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 604274)) 495330)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 7 28336)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 248952)) 191950)) 1402984)) 1402280)) 981552)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 21 16984)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 840 7876)) 44880)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 110341)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 34595)) 128502)) 105512)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 44880)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 41107)) 90552)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 759)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 61039)) 2510475)) 215094)) 495330)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 140 16984)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 52756)) 69740)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 7139)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 210 282194)) 11638)) 163614)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 16984)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 78903)) 69740)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 293931)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 42911)) 42009)) 377850)) 201399)) 495330)) 3319822)) 4265602)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 21 1231472)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 52756)) 2167462)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 210 9845)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 51106)) 62601)) 2321231)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 52756)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 113707)) 153769)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 37884)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 630 44880)) 54868)) 395582)) 2662792)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 118217)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 63635)) 156167)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 21142)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 108944)) 83006)) 359568)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 42 495330)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 37884)) 1843886)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 2112)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 84029)) 16984)) 37884)) 1896642)) 1340416)) 3210878)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 18161)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 210 52756)) 279477)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 125884)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 12859)) 350537)) 495330)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 1284228)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 52756)) 2237202)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 48257)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 60951)) 101013)) 2342714)) 883751)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 840 52756)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 46574)) 58938)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 301807)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 108944)) 363671)) 131659)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 22330)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 51106)) 30041)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 9845)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 52756)) 35904)) 113707)) 131054)) 626989)) 3616283)) 6648917)) 8754768)) 21686192)) 40042288)) 859419) 3520)
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P23
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 22 458752 raw7
noncomputable def fee7 := amount raw7
end Astra.P23
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P23
noncomputable def steps : Nat → Pulse
  | 1 => initial 458752 10 985976 initialValues
  | 2 => sample 22 458752 12 1971952 raw2
  | 3 => Pulse.add (sample 22 458752 10 2957928 Half3B0.raw) (sample 22 458752 10 2957928 Half3B1.raw)
  | 4 => sample 22 458752 8 3943904 raw4
  | 5 => sample 22 458752 6 4929880 raw5
  | 6 => sample 22 458752 3 5915856 raw6
  | 7 => sample 22 458752 1 6901832 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P23
end
