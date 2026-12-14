import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeTests41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms37P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P37
def route5R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,149646,20,326049513968,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R5 := held (operate false 36 278528 20 5 load2 load3 route5R5)
def route5R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,25763,402411,20,38128722346,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R4 := held (operate false 36 278528 20 4 load2 load3 route5R4)
def route5R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,304291,252765,20,4026896824,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R3 := held (operate false 36 278528 20 3 load2 load3 route5R3)
def route5R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,362056569,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R2 := held (Collapse.priceWord 36 2 book2 book3 + 1)
def route5R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,24019381,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R1 := held (Collapse.priceWord 36 1 book2 book3 + 1)
def route5R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,809406,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z5R0 := held (Collapse.priceWord 36 0 book2 book3 + 1)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P37
noncomputable def raw5 : Nat → SliceKey
  | 0 => ⟨route5R0,z5R0.val-1⟩
  | 1 => ⟨route5R1,z5R1.val-1⟩
  | 2 => ⟨route5R2,z5R2.val-1⟩
  | 3 => ⟨route5R3,z5R3.val-1⟩
  | 4 => ⟨route5R4,z5R4.val-1⟩
  | 5 => ⟨route5R5,z5R5.val-1⟩
  | _ => nilKey
noncomputable def load5 := reload 36 278528 raw5
noncomputable def fee5 := amount raw5
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P37
def route6R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,49385,20,57972638500,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R3 := held (operate true 36 278528 20 3 load3 load3 route6R3)
def route6R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,327913,20,4236790121,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R2 := held (operate true 36 278528 20 2 load3 load3 route6R2)
def route6R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,204029,353027,20,214554852,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R1 := held (operate true 36 278528 20 1 load3 load3 route6R1)
def route6R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,482557,74499,20,5317636,0,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z6R0 := held (operate true 36 278528 20 0 load3 load3 route6R0)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P37
noncomputable def raw6 : Nat → SliceKey
  | 0 => ⟨route6R0,z6R0.val-1⟩
  | 1 => ⟨route6R1,z6R1.val-1⟩
  | 2 => ⟨route6R2,z6R2.val-1⟩
  | 3 => ⟨route6R3,z6R3.val-1⟩
  | _ => nilKey
noncomputable def load6 := reload 36 278528 raw6
noncomputable def fee6 := amount raw6
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P37
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,249907,20,689373403816,0,16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 36 278528 20 7 load2 load2 route4R7)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,126025,402410,20,101267452126,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (operate true 36 278528 20 6 load2 load2 route4R6)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,404553,152503,20,14268522592,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (operate true 36 278528 20 5 load2 load2 route4R5)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,557056,0,0,123201,11429,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 36 278528 20 0 load2 load2 route4R0)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,1902833106,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 36 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,235463700,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 36 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,26091673,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 36 2 book2 book2 + 1)
def route4R1 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,557056,0,0,2341170,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (Collapse.priceWord 36 1 book2 book2 + 1)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P37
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
noncomputable def load4 := reload 36 278528 raw4
noncomputable def fee4 := amount raw4
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P37
def route7R0 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,227652,11,26355274,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def value7R0 : Nat :=
  Nat.add 1 (Nat.shiftLeft (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 35 (Nat.shiftLeft 7 504460)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 76296)) 947705)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 184481)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 35 39578)) 267234)) 1070036)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 198858)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 74976)) 260535)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 630 28919)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 1401983)) 103895)) 353947)) 1423466)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 7 311993)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 231836)) 320452)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 59862)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 11484)) 128491)) 567402)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 30261)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 21 22473)) 76296)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 140 107954)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 4708)) 116677)) 122331)) 763697)) 3467299)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 1188781)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 349371)) 1343870)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 119856)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 21 61468)) 257246)) 1756095)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 9460)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 30019)) 46277)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 840 184481)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 42 1024001)) 590931)) 122331)) 2136486)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 420 184481)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 39578)) 267234)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 155089)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 140 74976)) 184008)) 552288)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 42 34100)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 140 1156507)) 42559)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 42 197648)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 80113)) 74976)) 429484)) 1505878)) 1014189)) 3919784)) 4491773)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 30261)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 630 46035)) 76296)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 4708)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 32274)) 21769)) 239008)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 42 49093)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 15081)) 61215)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 1059993)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 730939)) 1215082)) 82753)) 306812)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 36817)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 46035)) 66836)) (Nat.shiftLeft (Nat.add (Nat.add 1260 (Nat.shiftLeft 42 82753)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 5181)) 122331)) 297352)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 19118)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 210 1254517)) 270479)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 245476)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 42559)) 306812)) 400565)) 1647327)) 433323)) 2406723)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 119856)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 306812)) 1093653)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 74976)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 21 86581)) 155089)) 1829949)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 46035)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 4708)) 162712)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 1260 46035)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 6457)) 122331)) 184481)) 2117654)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 105 62150)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 886028)) 1020415)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 36817)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 840 107712)) 189640)) 1977580)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 13640)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 39534)) 155089)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 28941)) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 140 122331)) 1254517)) 38643)) 245476)) 2397263)) 2470501)) 5300163)) 11572517)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 155089)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 155089)) 306812)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 74976)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 88)) 137830)) 736296)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 306812)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 210 74976)) 736296)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 21769)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 630 76296)) 67804)) 1186713)) 1660967)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 62150)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 29920)) 184481)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 21758)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 7 703802)) 71137)) 245476)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 107954)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 42 46035)) 260777)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 122331)) (Nat.shiftLeft (Nat.add 630 (Nat.shiftLeft 420 28941)) 367807)) 368489)) 1906443)) 3037815)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 8459)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 44506)) 88572)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 210 245476)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 155089)) 552288)) 1348974)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 840 74976)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 88)) 137830)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 42 25102)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 210 9218)) 61919)) 149732)) 2330746)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 840 (Nat.shiftLeft 105 15059)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 140 306812)) 666985)) (Nat.shiftLeft (Nat.add (Nat.add 21 (Nat.shiftLeft 42 74976)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 46035)) 472186)) 1403281)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 420 46035)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 122331)) 108185)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 630 31075)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 47135)) 86196)) 52833)) 260436)) 1997798)) 2588432)) 5747071)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 2090)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 1400190)) 66836)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 210 46035)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 473)) 230043)) 1727803)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 28941)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 8459)) 66517)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 47355)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 1339041)) 62469)) 259457)) 2203322)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 210 155089)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 210 74976)) 429484)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 140 88)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 61919)) 11902)) 567314)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 7 137390)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 5159)) 147664)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 30019)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 46035)) 1024001)) 789316)) 184481)) 687170)) 4171101)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 630 122331)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 31075)) 152251)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 35 39578)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 2090)) 172183)) 205084)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 210 30019)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 57651)) 76054)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 21 1245101)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 46035)) 1505878)) 185108)) 414084)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 105 245003)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 46035)) 273944)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 47355)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 840 80113)) 122331)) 504460)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 46035)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 1419297)) 76296)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 105 412313)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 42 207570)) 48048)) 424127)) 1650682)) 717189)) 2335586)) 6964254)) 10818753)) 23646887)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 210 31658)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 71137)) 46035)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 630 21087)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 21296)) 29810)) 132902)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 590931)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 420 122331)) 1723117)) (Nat.shiftLeft (Nat.add (Nat.add 7 (Nat.shiftLeft 105 31075)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 132605)) 92411)) 1875368)) 230043)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 420 30019)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 42 57651)) 76054)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 840 46035)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 1430451)) 75427)) 185108)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 184481)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft 210 382129)) 306812)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 630 74976)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 86581)) 155089)) 736296)) 1737021)) 2367244)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 40381)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 62150)) 46035)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 567402)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 42 48048)) 579216)) 1373262)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 42 31658)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 105 71137)) 46035)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 105 8723)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 61215)) 76527)) 153989)) 2213255)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 1260 122331)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 1254517)) 528781)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 140 132605)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 30019)) 169422)) 1905629)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 1260 (Nat.shiftLeft 7 57651)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 46035)) 109054)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 155089)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 33495)) 36817)) 207108)) 184481)) 2151105)) 2505448)) 5128266)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 210 46035)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 105 122331)) 230516)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 47355)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 7 202917)) 122331)) 734976)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 54527)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft 1260 46035)) 76296)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 19261)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 42 1081751)) 31075)) 152251)) 1178221)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.shiftLeft 7 444598)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 212729)) 504460)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 105 107954)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 210 67804)) 116677)) 763224)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 15081)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 210 122331)) 122793)) (Nat.shiftLeft (Nat.add (Nat.add 35 (Nat.shiftLeft 105 132605)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 840 46035)) 30019)) 169422)) 1906091)) 1008920)) 2566102)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 105 122331)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 42 88836)) 155089)) (Nat.shiftLeft (Nat.add (Nat.add 630 (Nat.shiftLeft 210 105501)) (Nat.shiftLeft (Nat.add 35 (Nat.shiftLeft 105 39589)) 117315)) 277420)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 987668)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 105 184481)) 1033703)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 105 429484)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 202917)) 504460)) 1340515)) 442783)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 46035)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 27115)) 95216)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 210 13288)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 630 12584)) 62854)) 155078)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 140 504460)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 46035)) 717189)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 420 67804)) (Nat.shiftLeft (Nat.add 21 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 105 46035)) 15081)) 129019)) 879901)) 1311585)) 2684968)) 5911070)) 11399751)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 105 83226)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 14003)) 118602)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 28699)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 1594131)) 30019)) 169422)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 30019)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 184481)) 76054)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 32758)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 42 105501)) 155089)) 382866)) 1830389)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 210 8459)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 420 74976)) 117491)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 210 122331)) (Nat.shiftLeft (Nat.add 7 (Nat.shiftLeft 105 155089)) 674619)) 1226643)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 420 32747)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 140 49566)) 46035)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 420 70455)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 27621)) 79651)) 108185)) 2372975)) 2525248)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 840 14960)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 1260 31075)) 29920)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 21 875985)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 212729)) 1380445)) 82753)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 105 (Nat.shiftLeft 42 116677)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 76296)) 184481)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 42 184481)) (Nat.shiftLeft (Nat.add 140 (Nat.shiftLeft 7 35376)) 267234)) 306812)) 1721962)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 420 36817)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 420 46035)) 66836)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 46035)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 7 1469061)) 50094)) 141812)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 42 (Nat.shiftLeft 7 198858)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 122331)) 260535)) (Nat.shiftLeft (Nat.add (Nat.add 105 (Nat.shiftLeft 105 156904)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 34221)) 212729)) 165363)) 537955)) 1697784)) 2345387)) 5128739)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 420 (Nat.shiftLeft 7 959420)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 552288)) 1081751)) (Nat.shiftLeft (Nat.add (Nat.add 140 (Nat.shiftLeft 420 349371)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 12584)) 412225)) 1789128)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 42 9196)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 420 15059)) 36817)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 14960)) (Nat.shiftLeft (Nat.add 420 (Nat.shiftLeft 21 61336)) 46035)) 66836)) 2284392)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 1260 67804)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 35 703802)) 77264)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 7 375441)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 420 76296)) 443245)) 1285526)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 630 (Nat.shiftLeft 210 184481)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 42 49379)) 267234)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 420 260535)) (Nat.shiftLeft (Nat.add 840 (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 630 28919)) 18436)) 335511)) 353430)) 1851102)) 2513940)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 42 198858)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 420 122331)) 260535)) (Nat.shiftLeft (Nat.add (Nat.add 42 (Nat.shiftLeft 420 8459)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 21 19107)) 221188)) 694859)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 210 (Nat.shiftLeft 140 11814)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 68629)) 59862)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 630 56320)) (Nat.shiftLeft (Nat.add 210 (Nat.shiftLeft 840 46035)) 86581)) 139975)) 950268)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add (Nat.add 7 (Nat.shiftLeft 21 818488)) (Nat.shiftLeft (Nat.add 105 (Nat.shiftLeft 105 155089)) 1370776)) (Nat.shiftLeft (Nat.add (Nat.add 210 (Nat.shiftLeft 42 62854)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 210 36817)) 145893)) 1875236)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 140 (Nat.shiftLeft 42 122331)) (Nat.shiftLeft (Nat.add 42 (Nat.shiftLeft 840 67804)) 177672)) (Nat.shiftLeft (Nat.add (Nat.add 420 (Nat.shiftLeft 210 36817)) (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft (Nat.add 1260 (Nat.shiftLeft 42 57651)) 46035)) 66836)) 254936)) 2073005)) 1225345)) 6379439)) 10133992)) 22561418)) 46818255)) 512985) 5760)
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P37
noncomputable def raw7 : Nat → SliceKey
  | 0 => ⟨route7R0,value7R0-1⟩
  | _ => nilKey
noncomputable def load7 := reload 36 278528 raw7
noncomputable def fee7 := amount raw7
end Astra.P37
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to provide the seven moment and event streams at their true absolute offsets. -/

namespace Astra.P37
noncomputable def steps : Nat → Pulse
  | 1 => initial 278528 11 657317 initialValues
  | 2 => sample 36 278528 13 1314634 raw2
  | 3 => Pulse.add (sample 36 278528 11 1971951 Half3B0.raw) (sample 36 278528 11 1971951 Half3B1.raw)
  | 4 => sample 36 278528 8 2629268 raw4
  | 5 => sample 36 278528 6 3286585 raw5
  | 6 => sample 36 278528 4 3943902 raw6
  | 7 => sample 36 278528 1 4601219 raw7
  | _ => ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0⟩
end Astra.P37
end
