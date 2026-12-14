import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry91 : Row := ⟨0,74,75,225,10936440254889,32968,334⟩
private def grid91 : Mesh := ⟨54,1026,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x0 : PLift (LevelCertificate entry91 grid91 0 2 3952201112082) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x2 : PLift (LevelCertificate entry91 grid91 2 2 4295911011603) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x4 : PLift (LevelCertificate entry91 grid91 4 2 4440463679240) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x6 : PLift (LevelCertificate entry91 grid91 6 2 4388818131425) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x8 : PLift (LevelCertificate entry91 grid91 8 2 4154057310980) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x10 : PLift (LevelCertificate entry91 grid91 10 2 3769849283731) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x12 : PLift (LevelCertificate entry91 grid91 12 2 3274333885577) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x14 : PLift (LevelCertificate entry91 grid91 14 2 2708891239908) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x16 : PLift (LevelCertificate entry91 grid91 16 2 2129553665269) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x18 : PLift (LevelCertificate entry91 grid91 18 2 1581636205862) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x20 : PLift (LevelCertificate entry91 grid91 20 2 1110421626473) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x22 : PLift (LevelCertificate entry91 grid91 22 2 725125917714) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x24 : PLift (LevelCertificate entry91 grid91 24 2 438076272426) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x26 : PLift (LevelCertificate entry91 grid91 26 2 245339931991) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x28 : PLift (LevelCertificate entry91 grid91 28 2 148788389504) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x30 : PLift (LevelCertificate entry91 grid91 30 2 91703033035) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x32 : PLift (LevelCertificate entry91 grid91 32 2 42264167154) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x34 : PLift (LevelCertificate entry91 grid91 34 3 12223992656) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x37 : PLift (LevelCertificate entry91 grid91 37 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x40 : PLift (LevelCertificate entry91 grid91 40 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x44 : PLift (LevelCertificate entry91 grid91 44 9 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line91x53 : PLift (LevelCertificate entry91 grid91 53 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid91 : Paid ⟨0,74,75,225,10936440254889,32968,334⟩ 37509658856630 :=
  LevelCertificate.finish (r := entry91) (m := grid91) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line91x0.down line91x2.down) (LevelCertificate.join line91x4.down (LevelCertificate.join line91x6.down line91x8.down))) (LevelCertificate.join (LevelCertificate.join line91x10.down (LevelCertificate.join line91x12.down line91x14.down)) (LevelCertificate.join line91x16.down (LevelCertificate.join line91x18.down line91x20.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line91x22.down line91x24.down) (LevelCertificate.join line91x26.down (LevelCertificate.join line91x28.down line91x30.down))) (LevelCertificate.join (LevelCertificate.join line91x32.down (LevelCertificate.join line91x34.down line91x37.down)) (LevelCertificate.join line91x40.down (LevelCertificate.join line91x44.down line91x53.down))))) (by decide) (by decide)

private def entry144 : Row := ⟨2,60,61,225,1043662206353,32744,334⟩
private def grid144 : Mesh := ⟨28,336,280⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x0 : PLift (LevelCertificate entry144 grid144 0 1 665866553378) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x1 : PLift (LevelCertificate entry144 grid144 1 1 651997972611) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x2 : PLift (LevelCertificate entry144 grid144 2 1 588639039187) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x3 : PLift (LevelCertificate entry144 grid144 3 1 492491581758) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x4 : PLift (LevelCertificate entry144 grid144 4 1 380468957183) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x5 : PLift (LevelCertificate entry144 grid144 5 1 271094497657) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x6 : PLift (LevelCertificate entry144 grid144 6 1 177414697089) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x7 : PLift (LevelCertificate entry144 grid144 7 1 105779376804) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x8 : PLift (LevelCertificate entry144 grid144 8 1 57049087142) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x9 : PLift (LevelCertificate entry144 grid144 9 2 40801150727) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x11 : PLift (LevelCertificate entry144 grid144 11 2 5978492740) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x13 : PLift (LevelCertificate entry144 grid144 13 2 432519692) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x15 : PLift (LevelCertificate entry144 grid144 15 2 20697584) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x17 : PLift (LevelCertificate entry144 grid144 17 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x19 : PLift (LevelCertificate entry144 grid144 19 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line144x22 : PLift (LevelCertificate entry144 grid144 22 6 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid144 : Paid ⟨2,60,61,225,1043662206353,32744,334⟩ 3438034623552 :=
  LevelCertificate.finish (r := entry144) (m := grid144) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line144x0.down line144x1.down) (LevelCertificate.join line144x2.down line144x3.down)) (LevelCertificate.join (LevelCertificate.join line144x4.down line144x5.down) (LevelCertificate.join line144x6.down line144x7.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line144x8.down line144x9.down) (LevelCertificate.join line144x11.down line144x13.down)) (LevelCertificate.join (LevelCertificate.join line144x15.down line144x17.down) (LevelCertificate.join line144x19.down line144x22.down)))) (by decide) (by decide)

private def entry20 : Row := ⟨3,37,38,210,425361885213,33227,344⟩
private def grid20 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x0 : PLift (LevelCertificate entry20 grid20 0 3 1221288036765) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x3 : PLift (LevelCertificate entry20 grid20 3 3 1128138912148) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x6 : PLift (LevelCertificate entry20 grid20 6 3 751219403405) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x9 : PLift (LevelCertificate entry20 grid20 9 4 409052629347) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x13 : PLift (LevelCertificate entry20 grid20 13 4 95435294002) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x17 : PLift (LevelCertificate entry20 grid20 17 5 11336701166) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line20x22 : PLift (LevelCertificate entry20 grid20 22 10 1653824) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid20 : Paid ⟨3,37,38,210,425361885213,33227,344⟩ 3616472630657 :=
  LevelCertificate.finish (r := entry20) (m := grid20) (LevelCertificate.join (LevelCertificate.join line20x0.down (LevelCertificate.join line20x3.down line20x6.down)) (LevelCertificate.join (LevelCertificate.join line20x9.down line20x13.down) (LevelCertificate.join line20x17.down line20x22.down))) (by decide) (by decide)

private def entry19 : Row := ⟨3,36,37,210,379987557283,33567,343⟩
private def grid19 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line19x0 : PLift (LevelCertificate entry19 grid19 0 4 1914855952516) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line19x4 : PLift (LevelCertificate entry19 grid19 4 5 1300050638598) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line19x9 : PLift (LevelCertificate entry19 grid19 9 5 186299565301) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line19x14 : PLift (LevelCertificate entry19 grid19 14 11 5020420799) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid19 : Paid ⟨3,36,37,210,379987557283,33567,343⟩ 3406226577214 :=
  LevelCertificate.finish (r := entry19) (m := grid19) (LevelCertificate.join (LevelCertificate.join line19x0.down line19x4.down) (LevelCertificate.join line19x9.down line19x14.down)) (by decide) (by decide)

private def entry13 : Row := ⟨3,53,55,378,31785135166,36194,341⟩
private def grid13 : Mesh := ⟨19,171,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line13x0 : PLift (LevelCertificate entry13 grid13 0 9 408923805030) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line13x9 : PLift (LevelCertificate entry13 grid13 9 10 5935950230) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid13 : Paid ⟨3,53,55,378,31785135166,36194,341⟩ 414859755260 :=
  LevelCertificate.finish (r := entry13) (m := grid13) (LevelCertificate.join line13x0.down line13x9.down) (by decide) (by decide)

private def entry65 : Row := ⟨0,48,49,225,2252087480240,33510,333⟩
private def grid65 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line65x0 : PLift (LevelCertificate entry65 grid65 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid65 : Paid ⟨0,48,49,225,2252087480240,33510,333⟩ 0 :=
  LevelCertificate.finish (r := entry65) (m := grid65) line65x0.down (by decide) (by decide)

end Tri.Price.Checked
