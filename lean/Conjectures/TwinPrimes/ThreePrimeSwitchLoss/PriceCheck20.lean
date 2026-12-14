import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry102 : Row := ⟨1,55,56,225,3319004301384,33286,334⟩
private def grid102 : Mesh := ⟨32,384,320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x0p0 : PLift (SliceCertificate entry102 grid102 0 0 45 1867822897414) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x0p45 : PLift (SliceCertificate entry102 grid102 0 45 19 194380031918) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x0 : PLift (LevelCertificate entry102 grid102 0 1 2062202929332) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x0p0.down line102x0p45.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x1p0 : PLift (SliceCertificate entry102 grid102 1 0 47 1869403581915) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x1p47 : PLift (SliceCertificate entry102 grid102 1 47 17 143964363691) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x1 : PLift (LevelCertificate entry102 grid102 1 1 2013367945606) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x1p0.down line102x1p47.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x2p0 : PLift (SliceCertificate entry102 grid102 2 0 47 1731502740625) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x2p47 : PLift (SliceCertificate entry102 grid102 2 47 17 121201022635) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x2 : PLift (LevelCertificate entry102 grid102 2 1 1852703763260) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x2p0.down line102x2p47.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x3p0 : PLift (SliceCertificate entry102 grid102 3 0 47 1523589109271) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x3p47 : PLift (SliceCertificate entry102 grid102 3 47 17 95974424371) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x3 : PLift (LevelCertificate entry102 grid102 3 1 1619563533642) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x3p0.down line102x3p47.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x4p0 : PLift (SliceCertificate entry102 grid102 4 0 49 1307235111829) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x4p49 : PLift (SliceCertificate entry102 grid102 4 49 15 53326824020) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x4 : PLift (LevelCertificate entry102 grid102 4 1 1360561935849) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x4p0.down line102x4p49.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x5p0 : PLift (SliceCertificate entry102 grid102 5 0 49 1060982167375) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x5p49 : PLift (SliceCertificate entry102 grid102 5 49 15 38718700602) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x5 : PLift (LevelCertificate entry102 grid102 5 1 1099700867977) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x5p0.down line102x5p49.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x6p0 : PLift (SliceCertificate entry102 grid102 6 0 51 850532970794) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x6p51 : PLift (SliceCertificate entry102 grid102 6 51 12 12824108140) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x6 : PLift (LevelCertificate entry102 grid102 6 1 863357078934) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x6p0.down line102x6p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x7p0 : PLift (SliceCertificate entry102 grid102 7 0 51 653402441448) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x7p51 : PLift (SliceCertificate entry102 grid102 7 51 12 7130164328) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x7 : PLift (LevelCertificate entry102 grid102 7 1 660532605776) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x7p0.down line102x7p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x8p0 : PLift (SliceCertificate entry102 grid102 8 0 53 494521000020) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x8p53 : PLift (SliceCertificate entry102 grid102 8 53 10 2208491143) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x8 : PLift (LevelCertificate entry102 grid102 8 1 496729491163) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x8p0.down line102x8p53.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x9p0 : PLift (SliceCertificate entry102 grid102 9 0 55 360319394721) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x9p55 : PLift (SliceCertificate entry102 grid102 9 55 8 1172993462) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x9 : PLift (LevelCertificate entry102 grid102 9 1 361492388183) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x9p0.down line102x9p55.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x10p0 : PLift (SliceCertificate entry102 grid102 10 0 55 253868818451) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x10p55 : PLift (SliceCertificate entry102 grid102 10 55 7 713480699) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x10 : PLift (LevelCertificate entry102 grid102 10 1 254582299150) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x10p0.down line102x10p55.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x11p0 : PLift (SliceCertificate entry102 grid102 11 0 57 170921486107) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x11p57 : PLift (SliceCertificate entry102 grid102 11 57 5 189219510) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x11 : PLift (LevelCertificate entry102 grid102 11 1 171110705617) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x11p0.down line102x11p57.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x12p0 : PLift (SliceCertificate entry102 grid102 12 0 60 109201947789) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x12p60 : PLift (SliceCertificate entry102 grid102 12 60 2 128540110) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x12 : PLift (LevelCertificate entry102 grid102 12 1 109330487899) := ⟨
  SliceCertificate.finish (SliceCertificate.join line102x12p0.down line102x12p60.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x13 : PLift (LevelCertificate entry102 grid102 13 1 65922949052) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x14 : PLift (LevelCertificate entry102 grid102 14 1 37561747105) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x15 : PLift (LevelCertificate entry102 grid102 15 1 20448651983) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x16 : PLift (LevelCertificate entry102 grid102 16 1 11402033752) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x17 : PLift (LevelCertificate entry102 grid102 17 1 6646785795) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x18 : PLift (LevelCertificate entry102 grid102 18 1 3805132312) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x19 : PLift (LevelCertificate entry102 grid102 19 1 1390001726) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x20 : PLift (LevelCertificate entry102 grid102 20 1 457587410) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x21 : PLift (LevelCertificate entry102 grid102 21 1 36132084) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x22 : PLift (LevelCertificate entry102 grid102 22 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x23 : PLift (LevelCertificate entry102 grid102 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x24 : PLift (LevelCertificate entry102 grid102 24 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x26 : PLift (LevelCertificate entry102 grid102 26 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line102x29 : PLift (LevelCertificate entry102 grid102 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid102 : Paid ⟨1,55,56,225,3319004301384,33286,334⟩ 13072907053607 :=
  LevelCertificate.finish (r := entry102) (m := grid102) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line102x0.down (LevelCertificate.join line102x1.down line102x2.down)) (LevelCertificate.join line102x3.down (LevelCertificate.join line102x4.down line102x5.down))) (LevelCertificate.join (LevelCertificate.join line102x6.down (LevelCertificate.join line102x7.down line102x8.down)) (LevelCertificate.join (LevelCertificate.join line102x9.down line102x10.down) (LevelCertificate.join line102x11.down line102x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line102x13.down (LevelCertificate.join line102x14.down line102x15.down)) (LevelCertificate.join (LevelCertificate.join line102x16.down line102x17.down) (LevelCertificate.join line102x18.down line102x19.down))) (LevelCertificate.join (LevelCertificate.join line102x20.down (LevelCertificate.join line102x21.down line102x22.down)) (LevelCertificate.join (LevelCertificate.join line102x23.down line102x24.down) (LevelCertificate.join line102x26.down line102x29.down))))) (by decide) (by decide)

private def entry152 : Row := ⟨2,68,69,225,1018417410649,32758,334⟩
private def grid152 : Mesh := ⟨28,336,280⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x0 : PLift (LevelCertificate entry152 grid152 0 2 1094242076609) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x2 : PLift (LevelCertificate entry152 grid152 2 2 975283296337) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x4 : PLift (LevelCertificate entry152 grid152 4 2 678018969877) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x6 : PLift (LevelCertificate entry152 grid152 6 2 365931316410) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x8 : PLift (LevelCertificate entry152 grid152 8 2 149071470874) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x10 : PLift (LevelCertificate entry152 grid152 10 2 44852097185) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x12 : PLift (LevelCertificate entry152 grid152 12 2 10572781978) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x14 : PLift (LevelCertificate entry152 grid152 14 2 1678000204) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x16 : PLift (LevelCertificate entry152 grid152 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x18 : PLift (LevelCertificate entry152 grid152 18 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line152x21 : PLift (LevelCertificate entry152 grid152 21 7 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid152 : Paid ⟨2,68,69,225,1018417410649,32758,334⟩ 3319650009474 :=
  LevelCertificate.finish (r := entry152) (m := grid152) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line152x0.down line152x2.down) (LevelCertificate.join line152x4.down (LevelCertificate.join line152x6.down line152x8.down))) (LevelCertificate.join (LevelCertificate.join line152x10.down (LevelCertificate.join line152x12.down line152x14.down)) (LevelCertificate.join line152x16.down (LevelCertificate.join line152x18.down line152x21.down)))) (by decide) (by decide)

private def entry40 : Row := ⟨3,60,61,225,471395138239,32776,344⟩
private def grid40 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line40x0 : PLift (LevelCertificate entry40 grid40 0 5 1730784508031) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line40x5 : PLift (LevelCertificate entry40 grid40 5 6 925515747844) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line40x11 : PLift (LevelCertificate entry40 grid40 11 7 94919046179) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line40x18 : PLift (LevelCertificate entry40 grid40 18 7 649212660) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid40 : Paid ⟨3,60,61,225,471395138239,32776,344⟩ 2751868514714 :=
  LevelCertificate.finish (r := entry40) (m := grid40) (LevelCertificate.join (LevelCertificate.join line40x0.down line40x5.down) (LevelCertificate.join line40x11.down line40x18.down)) (by decide) (by decide)

end Tri.Price.Checked
