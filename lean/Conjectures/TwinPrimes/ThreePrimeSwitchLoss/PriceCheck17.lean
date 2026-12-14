import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry105 : Row := ⟨1,58,59,225,4271291663397,33178,334⟩
private def grid105 : Mesh := ⟨32,384,320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x0p0 : PLift (SliceCertificate entry105 grid105 0 0 33 1832772654639) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x0p33 : PLift (SliceCertificate entry105 grid105 0 33 31 640583881317) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x0 : PLift (LevelCertificate entry105 grid105 0 1 2473356535956) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x0p0.down line105x0p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x1p0 : PLift (SliceCertificate entry105 grid105 1 0 33 1827455588100) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x1p33 : PLift (SliceCertificate entry105 grid105 1 33 31 608035756346) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x1 : PLift (LevelCertificate entry105 grid105 1 1 2435491344446) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x1p0.down line105x1p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x2p0 : PLift (SliceCertificate entry105 grid105 2 0 35 1790861028368) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x2p35 : PLift (SliceCertificate entry105 grid105 2 35 29 469733835665) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x2 : PLift (LevelCertificate entry105 grid105 2 1 2260594864033) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x2p0.down line105x2p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x3p0 : PLift (SliceCertificate entry105 grid105 3 0 35 1600591135442) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x3p35 : PLift (SliceCertificate entry105 grid105 3 35 29 390754216409) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x3 : PLift (LevelCertificate entry105 grid105 3 1 1991345351851) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x3p0.down line105x3p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x4p0 : PLift (SliceCertificate entry105 grid105 4 0 37 1414831113994) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x4p37 : PLift (SliceCertificate entry105 grid105 4 37 27 268190920359) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x4 : PLift (LevelCertificate entry105 grid105 4 1 1683022034353) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x4p0.down line105x4p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x5p0 : PLift (SliceCertificate entry105 grid105 5 0 37 1163698712463) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x5p37 : PLift (SliceCertificate entry105 grid105 5 37 27 207672651249) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x5 : PLift (LevelCertificate entry105 grid105 5 1 1371371363712) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x5p0.down line105x5p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x6p0 : PLift (SliceCertificate entry105 grid105 6 0 38 948051627613) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x6p38 : PLift (SliceCertificate entry105 grid105 6 38 25 134767170317) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x6 : PLift (LevelCertificate entry105 grid105 6 1 1082818797930) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x6p0.down line105x6p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x7p0 : PLift (SliceCertificate entry105 grid105 7 0 38 737312559639) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x7p38 : PLift (SliceCertificate entry105 grid105 7 38 25 96734369474) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x7 : PLift (LevelCertificate entry105 grid105 7 1 834046929113) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x7p0.down line105x7p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x8p0 : PLift (SliceCertificate entry105 grid105 8 0 40 574695087289) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x8p40 : PLift (SliceCertificate entry105 grid105 8 40 23 53537393023) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x8 : PLift (LevelCertificate entry105 grid105 8 1 628232480312) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x8p0.down line105x8p40.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x9p0 : PLift (SliceCertificate entry105 grid105 9 0 40 430228155622) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x9p40 : PLift (SliceCertificate entry105 grid105 9 40 23 35225972577) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x9 : PLift (LevelCertificate entry105 grid105 9 1 465454128199) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x9p0.down line105x9p40.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x10p0 : PLift (SliceCertificate entry105 grid105 10 0 42 325692509939) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x10p42 : PLift (SliceCertificate entry105 grid105 10 42 20 12003601103) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x10 : PLift (LevelCertificate entry105 grid105 10 1 337696111042) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x10p0.down line105x10p42.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x11p0 : PLift (SliceCertificate entry105 grid105 11 0 44 235821565110) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x11p44 : PLift (SliceCertificate entry105 grid105 11 44 18 3193395504) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x11 : PLift (LevelCertificate entry105 grid105 11 1 239014960614) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x11p0.down line105x11p44.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x12p0 : PLift (SliceCertificate entry105 grid105 12 0 46 162655945131) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x12p46 : PLift (SliceCertificate entry105 grid105 12 46 16 449821875) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x12 : PLift (LevelCertificate entry105 grid105 12 1 163105767006) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x12p0.down line105x12p46.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x13p0 : PLift (SliceCertificate entry105 grid105 13 0 48 108858807494) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x13p48 : PLift (SliceCertificate entry105 grid105 13 48 13 119809849) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x13 : PLift (LevelCertificate entry105 grid105 13 1 108978617343) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x13p0.down line105x13p48.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x14p0 : PLift (SliceCertificate entry105 grid105 14 0 50 68621181977) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x14p50 : PLift (SliceCertificate entry105 grid105 14 50 11 69421401) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x14 : PLift (LevelCertificate entry105 grid105 14 1 68690603378) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x14p0.down line105x14p50.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x15p0 : PLift (SliceCertificate entry105 grid105 15 0 52 41870463083) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x15p52 : PLift (SliceCertificate entry105 grid105 15 52 9 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x15 : PLift (LevelCertificate entry105 grid105 15 1 41870463083) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x15p0.down line105x15p52.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x16p0 : PLift (SliceCertificate entry105 grid105 16 0 55 23672081566) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x16p55 : PLift (SliceCertificate entry105 grid105 16 55 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x16 : PLift (LevelCertificate entry105 grid105 16 1 23672081566) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x16p0.down line105x16p55.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x17p0 : PLift (SliceCertificate entry105 grid105 17 0 57 12919806280) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x17p57 : PLift (SliceCertificate entry105 grid105 17 57 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x17 : PLift (LevelCertificate entry105 grid105 17 1 12919806280) := ⟨
  SliceCertificate.finish (SliceCertificate.join line105x17p0.down line105x17p57.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x18 : PLift (LevelCertificate entry105 grid105 18 1 7637741391) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x19 : PLift (LevelCertificate entry105 grid105 19 1 3398635634) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x20 : PLift (LevelCertificate entry105 grid105 20 1 1408094765) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x21 : PLift (LevelCertificate entry105 grid105 21 1 463711705) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x22 : PLift (LevelCertificate entry105 grid105 22 1 57658831) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x23 : PLift (LevelCertificate entry105 grid105 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x24 : PLift (LevelCertificate entry105 grid105 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x25 : PLift (LevelCertificate entry105 grid105 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x26 : PLift (LevelCertificate entry105 grid105 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line105x28 : PLift (LevelCertificate entry105 grid105 28 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid105 : Paid ⟨1,58,59,225,4271291663397,33178,334⟩ 16234648082543 :=
  LevelCertificate.finish (r := entry105) (m := grid105) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line105x0.down (LevelCertificate.join line105x1.down line105x2.down)) (LevelCertificate.join (LevelCertificate.join line105x3.down line105x4.down) (LevelCertificate.join line105x5.down line105x6.down))) (LevelCertificate.join (LevelCertificate.join line105x7.down (LevelCertificate.join line105x8.down line105x9.down)) (LevelCertificate.join (LevelCertificate.join line105x10.down line105x11.down) (LevelCertificate.join line105x12.down line105x13.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line105x14.down (LevelCertificate.join line105x15.down line105x16.down)) (LevelCertificate.join (LevelCertificate.join line105x17.down line105x18.down) (LevelCertificate.join line105x19.down line105x20.down))) (LevelCertificate.join (LevelCertificate.join line105x21.down (LevelCertificate.join line105x22.down line105x23.down)) (LevelCertificate.join (LevelCertificate.join line105x24.down line105x25.down) (LevelCertificate.join line105x26.down line105x28.down))))) (by decide) (by decide)

private def entry50 : Row := ⟨3,70,71,225,618382411390,33094,344⟩
private def grid50 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line50x0 : PLift (LevelCertificate entry50 grid50 0 5 1510247037979) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line50x5 : PLift (LevelCertificate entry50 grid50 5 5 1263012504725) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line50x10 : PLift (LevelCertificate entry50 grid50 10 5 513796553254) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line50x15 : PLift (LevelCertificate entry50 grid50 15 5 58118306323) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line50x20 : PLift (LevelCertificate entry50 grid50 20 9 1674637534) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line50x29 : PLift (LevelCertificate entry50 grid50 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid50 : Paid ⟨3,70,71,225,618382411390,33094,344⟩ 3346849039815 :=
  LevelCertificate.finish (r := entry50) (m := grid50) (LevelCertificate.join (LevelCertificate.join line50x0.down (LevelCertificate.join line50x5.down line50x10.down)) (LevelCertificate.join line50x15.down (LevelCertificate.join line50x20.down line50x29.down))) (by decide) (by decide)

private def entry41 : Row := ⟨3,61,62,225,472848633842,32795,344⟩
private def grid41 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line41x0 : PLift (LevelCertificate entry41 grid41 0 5 1708444537465) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line41x5 : PLift (LevelCertificate entry41 grid41 5 6 930460803072) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line41x11 : PLift (LevelCertificate entry41 grid41 11 8 97404291555) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line41x19 : PLift (LevelCertificate entry41 grid41 19 6 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid41 : Paid ⟨3,61,62,225,472848633842,32795,344⟩ 2736309632092 :=
  LevelCertificate.finish (r := entry41) (m := grid41) (LevelCertificate.join (LevelCertificate.join line41x0.down line41x5.down) (LevelCertificate.join line41x11.down line41x19.down)) (by decide) (by decide)

end Tri.Price.Checked
