import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry96 : Row := ⟨1,49,50,225,1436721616823,33965,333⟩
private def grid96 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x0 : PLift (LevelCertificate entry96 grid96 0 1 1165524742588) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x1 : PLift (LevelCertificate entry96 grid96 1 1 1116590808922) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x2 : PLift (LevelCertificate entry96 grid96 2 1 1000817435983) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x3 : PLift (LevelCertificate entry96 grid96 3 1 863448137501) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x4 : PLift (LevelCertificate entry96 grid96 4 1 720477939554) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x5 : PLift (LevelCertificate entry96 grid96 5 1 580368757079) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x6 : PLift (LevelCertificate entry96 grid96 6 1 448321301074) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x7 : PLift (LevelCertificate entry96 grid96 7 1 328910706763) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x8 : PLift (LevelCertificate entry96 grid96 8 1 233430278262) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x9 : PLift (LevelCertificate entry96 grid96 9 1 161286963095) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x10 : PLift (LevelCertificate entry96 grid96 10 1 110829082322) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x11 : PLift (LevelCertificate entry96 grid96 11 1 76968382009) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x12 : PLift (LevelCertificate entry96 grid96 12 1 53106384818) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x13 : PLift (LevelCertificate entry96 grid96 13 1 35311359993) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x14 : PLift (LevelCertificate entry96 grid96 14 1 20372979571) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x15 : PLift (LevelCertificate entry96 grid96 15 1 9800548474) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x16 : PLift (LevelCertificate entry96 grid96 16 1 3825218719) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x17 : PLift (LevelCertificate entry96 grid96 17 1 1284516259) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x18 : PLift (LevelCertificate entry96 grid96 18 2 1215455420) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x20 : PLift (LevelCertificate entry96 grid96 20 2 176269227) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x22 : PLift (LevelCertificate entry96 grid96 22 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line96x27 : PLift (LevelCertificate entry96 grid96 27 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid96 : Paid ⟨1,49,50,225,1436721616823,33965,333⟩ 6932067267633 :=
  LevelCertificate.finish (r := entry96) (m := grid96) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line96x0.down line96x1.down) (LevelCertificate.join line96x2.down (LevelCertificate.join line96x3.down line96x4.down))) (LevelCertificate.join (LevelCertificate.join line96x5.down (LevelCertificate.join line96x6.down line96x7.down)) (LevelCertificate.join line96x8.down (LevelCertificate.join line96x9.down line96x10.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line96x11.down line96x12.down) (LevelCertificate.join line96x13.down (LevelCertificate.join line96x14.down line96x15.down))) (LevelCertificate.join (LevelCertificate.join line96x16.down (LevelCertificate.join line96x17.down line96x18.down)) (LevelCertificate.join line96x20.down (LevelCertificate.join line96x22.down line96x27.down))))) (by decide) (by decide)

private def entry149 : Row := ⟨2,65,66,225,1025376233534,32753,334⟩
private def grid149 : Mesh := ⟨28,336,280⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x0 : PLift (LevelCertificate entry149 grid149 0 1 585449906711) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x1 : PLift (LevelCertificate entry149 grid149 1 1 584277946390) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x2 : PLift (LevelCertificate entry149 grid149 2 1 540585935386) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x3 : PLift (LevelCertificate entry149 grid149 3 1 469011010577) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x4 : PLift (LevelCertificate entry149 grid149 4 2 668988886727) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x6 : PLift (LevelCertificate entry149 grid149 6 2 338505512590) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x8 : PLift (LevelCertificate entry149 grid149 8 2 128398183725) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x10 : PLift (LevelCertificate entry149 grid149 10 2 35202958169) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x12 : PLift (LevelCertificate entry149 grid149 12 2 7106329250) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x14 : PLift (LevelCertificate entry149 grid149 14 2 406691975) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x16 : PLift (LevelCertificate entry149 grid149 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x18 : PLift (LevelCertificate entry149 grid149 18 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x21 : PLift (LevelCertificate entry149 grid149 21 6 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line149x27 : PLift (LevelCertificate entry149 grid149 27 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid149 : Paid ⟨2,65,66,225,1025376233534,32753,334⟩ 3357933361500 :=
  LevelCertificate.finish (r := entry149) (m := grid149) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line149x0.down (LevelCertificate.join line149x1.down line149x2.down)) (LevelCertificate.join (LevelCertificate.join line149x3.down line149x4.down) (LevelCertificate.join line149x6.down line149x8.down))) (LevelCertificate.join (LevelCertificate.join line149x10.down (LevelCertificate.join line149x12.down line149x14.down)) (LevelCertificate.join (LevelCertificate.join line149x16.down line149x18.down) (LevelCertificate.join line149x21.down line149x27.down)))) (by decide) (by decide)

private def entry88 : Row := ⟨0,71,72,225,9768922056814,32979,334⟩
private def grid88 : Mesh := ⟨38,722,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x0 : PLift (LevelCertificate entry88 grid88 0 3 525141813635) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x3 : PLift (LevelCertificate entry88 grid88 3 3 477313237043) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x6 : PLift (LevelCertificate entry88 grid88 6 3 345836775930) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x9 : PLift (LevelCertificate entry88 grid88 9 3 219506316514) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x12 : PLift (LevelCertificate entry88 grid88 12 3 118034565018) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x15 : PLift (LevelCertificate entry88 grid88 15 3 29486978482) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x18 : PLift (LevelCertificate entry88 grid88 18 3 394309838) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x21 : PLift (LevelCertificate entry88 grid88 21 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x25 : PLift (LevelCertificate entry88 grid88 25 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line88x30 : PLift (LevelCertificate entry88 grid88 30 8 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid88 : Paid ⟨0,71,72,225,9768922056814,32979,334⟩ 1715713996460 :=
  LevelCertificate.finish (r := entry88) (m := grid88) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line88x0.down line88x3.down) (LevelCertificate.join line88x6.down (LevelCertificate.join line88x9.down line88x12.down))) (LevelCertificate.join (LevelCertificate.join line88x15.down line88x18.down) (LevelCertificate.join line88x21.down (LevelCertificate.join line88x25.down line88x30.down)))) (by decide) (by decide)

private def entry54 : Row := ⟨3,74,75,225,826759468923,33229,344⟩
private def grid54 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line54x0 : PLift (LevelCertificate entry54 grid54 0 5 1859231180100) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line54x5 : PLift (LevelCertificate entry54 grid54 5 5 1512392133092) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line54x10 : PLift (LevelCertificate entry54 grid54 10 5 555070615014) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line54x15 : PLift (LevelCertificate entry54 grid54 15 5 58317826296) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line54x20 : PLift (LevelCertificate entry54 grid54 20 9 558646370) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line54x29 : PLift (LevelCertificate entry54 grid54 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid54 : Paid ⟨3,74,75,225,826759468923,33229,344⟩ 3985570400872 :=
  LevelCertificate.finish (r := entry54) (m := grid54) (LevelCertificate.join (LevelCertificate.join line54x0.down (LevelCertificate.join line54x5.down line54x10.down)) (LevelCertificate.join line54x15.down (LevelCertificate.join line54x20.down line54x29.down))) (by decide) (by decide)

private def entry122 : Row := ⟨2,35,36,210,8670782435,49139,201⟩
private def grid122 : Mesh := ⟨12,144,60⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line122x0 : PLift (LevelCertificate entry122 grid122 0 12 77493932732) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid122 : Paid ⟨2,35,36,210,8670782435,49139,201⟩ 77493932732 :=
  LevelCertificate.finish (r := entry122) (m := grid122) line122x0.down (by decide) (by decide)

private def entry9 : Row := ⟨3,45,47,378,1370902493,38085,338⟩
private def grid9 : Mesh := ⟨9,81,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line9x0 : PLift (LevelCertificate entry9 grid9 0 9 28749797925) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid9 : Paid ⟨3,45,47,378,1370902493,38085,338⟩ 28749797925 :=
  LevelCertificate.finish (r := entry9) (m := grid9) line9x0.down (by decide) (by decide)

private def entry8 : Row := ⟨3,43,45,378,482532343,38724,340⟩
private def grid8 : Mesh := ⟨6,54,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line8x0 : PLift (LevelCertificate entry8 grid8 0 6 14285560693) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid8 : Paid ⟨3,43,45,378,482532343,38724,340⟩ 14285560693 :=
  LevelCertificate.finish (r := entry8) (m := grid8) line8x0.down (by decide) (by decide)

private def entry62 : Row := ⟨0,45,46,225,1327678141285,34048,333⟩
private def grid62 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line62x0 : PLift (LevelCertificate entry62 grid62 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid62 : Paid ⟨0,45,46,225,1327678141285,34048,333⟩ 0 :=
  LevelCertificate.finish (r := entry62) (m := grid62) line62x0.down (by decide) (by decide)

private def entry71 : Row := ⟨0,54,55,225,4082981082384,33178,334⟩
private def grid71 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line71x0 : PLift (LevelCertificate entry71 grid71 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid71 : Paid ⟨0,54,55,225,4082981082384,33178,334⟩ 0 :=
  LevelCertificate.finish (r := entry71) (m := grid71) line71x0.down (by decide) (by decide)

end Tri.Price.Checked
