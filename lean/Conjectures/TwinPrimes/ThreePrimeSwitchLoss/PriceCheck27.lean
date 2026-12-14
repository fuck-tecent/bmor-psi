import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry130 : Row := ⟨2,46,47,225,1153252186611,32712,334⟩
private def grid130 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x0p0 : PLift (SliceCertificate entry130 grid130 0 0 65 1180165637904) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x0p65 : PLift (SliceCertificate entry130 grid130 0 65 3 2361655397) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x0 : PLift (LevelCertificate entry130 grid130 0 1 1182527293301) := ⟨
  SliceCertificate.finish (SliceCertificate.join line130x0p0.down line130x0p65.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x1p0 : PLift (SliceCertificate entry130 grid130 1 0 67 1086087540404) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x1p67 : PLift (SliceCertificate entry130 grid130 1 67 1 305826206) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x1 : PLift (LevelCertificate entry130 grid130 1 1 1086393366610) := ⟨
  SliceCertificate.finish (SliceCertificate.join line130x1p0.down line130x1p67.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x2p0 : PLift (SliceCertificate entry130 grid130 2 0 67 899783090214) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x2p67 : PLift (SliceCertificate entry130 grid130 2 67 1 319518976) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x2 : PLift (LevelCertificate entry130 grid130 2 1 900102609190) := ⟨
  SliceCertificate.finish (SliceCertificate.join line130x2p0.down line130x2p67.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x3 : PLift (LevelCertificate entry130 grid130 3 1 698178811238) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x4 : PLift (LevelCertificate entry130 grid130 4 1 511846247700) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x5 : PLift (LevelCertificate entry130 grid130 5 1 363804482195) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x6 : PLift (LevelCertificate entry130 grid130 6 1 247455708553) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x7 : PLift (LevelCertificate entry130 grid130 7 1 157940417496) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x8 : PLift (LevelCertificate entry130 grid130 8 1 95415073048) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x9 : PLift (LevelCertificate entry130 grid130 9 1 53156490518) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x10 : PLift (LevelCertificate entry130 grid130 10 1 29768877730) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x11 : PLift (LevelCertificate entry130 grid130 11 1 15632898602) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x12 : PLift (LevelCertificate entry130 grid130 12 1 7078997147) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x13 : PLift (LevelCertificate entry130 grid130 13 1 3308174197) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x14 : PLift (LevelCertificate entry130 grid130 14 1 2017146888) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x15 : PLift (LevelCertificate entry130 grid130 15 1 271532903) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x16 : PLift (LevelCertificate entry130 grid130 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x18 : PLift (LevelCertificate entry130 grid130 18 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line130x21 : PLift (LevelCertificate entry130 grid130 21 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid130 : Paid ⟨2,46,47,225,1153252186611,32712,334⟩ 5354898127316 :=
  LevelCertificate.finish (r := entry130) (m := grid130) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line130x0.down line130x1.down) (LevelCertificate.join line130x2.down line130x3.down)) (LevelCertificate.join (LevelCertificate.join line130x4.down line130x5.down) (LevelCertificate.join line130x6.down (LevelCertificate.join line130x7.down line130x8.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line130x9.down line130x10.down) (LevelCertificate.join line130x11.down (LevelCertificate.join line130x12.down line130x13.down))) (LevelCertificate.join (LevelCertificate.join line130x14.down line130x15.down) (LevelCertificate.join line130x16.down (LevelCertificate.join line130x18.down line130x21.down))))) (by decide) (by decide)

private def entry155 : Row := ⟨2,71,72,225,1014201135296,32763,334⟩
private def grid155 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x0 : PLift (LevelCertificate entry155 grid155 0 1 589948564013) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x1 : PLift (LevelCertificate entry155 grid155 1 1 594136637437) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x2 : PLift (LevelCertificate entry155 grid155 2 1 547212636388) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x3 : PLift (LevelCertificate entry155 grid155 3 1 466433382109) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x4 : PLift (LevelCertificate entry155 grid155 4 1 367353022159) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x5 : PLift (LevelCertificate entry155 grid155 5 1 263170284265) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x6 : PLift (LevelCertificate entry155 grid155 6 1 168420833190) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x7 : PLift (LevelCertificate entry155 grid155 7 1 95391183497) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x8 : PLift (LevelCertificate entry155 grid155 8 1 48284203941) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x9 : PLift (LevelCertificate entry155 grid155 9 1 22316684365) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x10 : PLift (LevelCertificate entry155 grid155 10 1 9356030794) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x11 : PLift (LevelCertificate entry155 grid155 11 1 3498247918) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x12 : PLift (LevelCertificate entry155 grid155 12 2 1065182621) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x14 : PLift (LevelCertificate entry155 grid155 14 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x16 : PLift (LevelCertificate entry155 grid155 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x18 : PLift (LevelCertificate entry155 grid155 18 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line155x22 : PLift (LevelCertificate entry155 grid155 22 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid155 : Paid ⟨2,71,72,225,1014201135296,32763,334⟩ 3176586892697 :=
  LevelCertificate.finish (r := entry155) (m := grid155) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line155x0.down line155x1.down) (LevelCertificate.join line155x2.down line155x3.down)) (LevelCertificate.join (LevelCertificate.join line155x4.down line155x5.down) (LevelCertificate.join line155x6.down line155x7.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line155x8.down line155x9.down) (LevelCertificate.join line155x10.down line155x11.down)) (LevelCertificate.join (LevelCertificate.join line155x12.down line155x14.down) (LevelCertificate.join line155x16.down (LevelCertificate.join line155x18.down line155x22.down))))) (by decide) (by decide)

private def entry45 : Row := ⟨3,65,66,225,500647602421,32906,344⟩
private def grid45 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line45x0 : PLift (LevelCertificate entry45 grid45 0 4 1070943035522) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line45x4 : PLift (LevelCertificate entry45 grid45 4 5 1139173070950) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line45x9 : PLift (LevelCertificate entry45 grid45 9 5 496894685930) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line45x14 : PLift (LevelCertificate entry45 grid45 14 5 98475419518) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line45x19 : PLift (LevelCertificate entry45 grid45 19 8 6034179691) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line45x27 : PLift (LevelCertificate entry45 grid45 27 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid45 : Paid ⟨3,65,66,225,500647602421,32906,344⟩ 2811520391611 :=
  LevelCertificate.finish (r := entry45) (m := grid45) (LevelCertificate.join (LevelCertificate.join line45x0.down (LevelCertificate.join line45x4.down line45x9.down)) (LevelCertificate.join line45x14.down (LevelCertificate.join line45x19.down line45x27.down))) (by decide) (by decide)

private def entry51 : Row := ⟨3,71,72,225,658655133698,33131,344⟩
private def grid51 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line51x0 : PLift (LevelCertificate entry51 grid51 0 5 1578524319523) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line51x5 : PLift (LevelCertificate entry51 grid51 5 5 1323972527906) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line51x10 : PLift (LevelCertificate entry51 grid51 10 5 524705374201) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line51x15 : PLift (LevelCertificate entry51 grid51 15 5 54035114272) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line51x20 : PLift (LevelCertificate entry51 grid51 20 9 1299528958) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line51x29 : PLift (LevelCertificate entry51 grid51 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid51 : Paid ⟨3,71,72,225,658655133698,33131,344⟩ 3482536864860 :=
  LevelCertificate.finish (r := entry51) (m := grid51) (LevelCertificate.join (LevelCertificate.join line51x0.down (LevelCertificate.join line51x5.down line51x10.down)) (LevelCertificate.join line51x15.down (LevelCertificate.join line51x20.down line51x29.down))) (by decide) (by decide)

private def entry87 : Row := ⟨0,70,71,225,9394295946205,32984,334⟩
private def grid87 : Mesh := ⟨28,532,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line87x0 : PLift (LevelCertificate entry87 grid87 0 4 303827397112) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line87x4 : PLift (LevelCertificate entry87 grid87 4 4 224902781690) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line87x8 : PLift (LevelCertificate entry87 grid87 8 5 47108203706) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line87x13 : PLift (LevelCertificate entry87 grid87 13 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line87x18 : PLift (LevelCertificate entry87 grid87 18 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid87 : Paid ⟨0,70,71,225,9394295946205,32984,334⟩ 575838382508 :=
  LevelCertificate.finish (r := entry87) (m := grid87) (LevelCertificate.join (LevelCertificate.join line87x0.down line87x4.down) (LevelCertificate.join line87x8.down (LevelCertificate.join line87x13.down line87x18.down))) (by decide) (by decide)

end Tri.Price.Checked
