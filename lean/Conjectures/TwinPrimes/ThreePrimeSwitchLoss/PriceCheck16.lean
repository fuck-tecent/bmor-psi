import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry103 : Row := ⟨1,56,57,225,3634734045403,33243,334⟩
private def grid103 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x0p0 : PLift (SliceCertificate entry103 grid103 0 0 26 1316764205257) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x0p26 : PLift (SliceCertificate entry103 grid103 0 26 54 1179433643966) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x0 : PLift (LevelCertificate entry103 grid103 0 1 2496197849223) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x0p0.down line103x0p26.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x1p0 : PLift (SliceCertificate entry103 grid103 1 0 28 1384451440504) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x1p28 : PLift (SliceCertificate entry103 grid103 1 28 52 1024993819448) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x1 : PLift (LevelCertificate entry103 grid103 1 1 2409445259952) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x1p0.down line103x1p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x2p0 : PLift (SliceCertificate entry103 grid103 2 0 28 1284525546699) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x2p28 : PLift (SliceCertificate entry103 grid103 2 28 51 872577371504) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x2 : PLift (LevelCertificate entry103 grid103 2 1 2157102918203) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x2p0.down line103x2p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x3p0 : PLift (SliceCertificate entry103 grid103 3 0 29 1140390716868) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x3p29 : PLift (SliceCertificate entry103 grid103 3 29 50 678773342566) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x3 : PLift (LevelCertificate entry103 grid103 3 1 1819164059434) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x3p0.down line103x3p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x4p0 : PLift (SliceCertificate entry103 grid103 4 0 29 934558353291) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x4p29 : PLift (SliceCertificate entry103 grid103 4 29 50 519177681524) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x4 : PLift (LevelCertificate entry103 grid103 4 1 1453736034815) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x4p0.down line103x4p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x5p0 : PLift (SliceCertificate entry103 grid103 5 0 30 750319938172) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x5p30 : PLift (SliceCertificate entry103 grid103 5 30 49 363626837963) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x5 : PLift (LevelCertificate entry103 grid103 5 1 1113946776135) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x5p0.down line103x5p30.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x6p0 : PLift (SliceCertificate entry103 grid103 6 0 32 594211436612) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x6p32 : PLift (SliceCertificate entry103 grid103 6 32 46 232489914394) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x6 : PLift (LevelCertificate entry103 grid103 6 1 826701351006) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x6p0.down line103x6p32.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x7p0 : PLift (SliceCertificate entry103 grid103 7 0 33 444077738419) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x7p33 : PLift (SliceCertificate entry103 grid103 7 33 45 151879929500) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x7 : PLift (LevelCertificate entry103 grid103 7 1 595957667919) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x7p0.down line103x7p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x8p0 : PLift (SliceCertificate entry103 grid103 8 0 35 326005050546) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x8p35 : PLift (SliceCertificate entry103 grid103 8 35 43 90891328078) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x8 : PLift (LevelCertificate entry103 grid103 8 1 416896378624) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x8p0.down line103x8p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x9p0 : PLift (SliceCertificate entry103 grid103 9 0 36 227187839337) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x9p36 : PLift (SliceCertificate entry103 grid103 9 36 41 51579467732) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x9 : PLift (LevelCertificate entry103 grid103 9 1 278767307069) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x9p0.down line103x9p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x10p0 : PLift (SliceCertificate entry103 grid103 10 0 38 151835938789) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x10p38 : PLift (SliceCertificate entry103 grid103 10 38 39 25267400175) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x10 : PLift (LevelCertificate entry103 grid103 10 1 177103338964) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x10p0.down line103x10p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x11p0 : PLift (SliceCertificate entry103 grid103 11 0 40 93352715880) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x11p40 : PLift (SliceCertificate entry103 grid103 11 40 36 11305269565) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x11 : PLift (LevelCertificate entry103 grid103 11 1 104657985445) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x11p0.down line103x11p40.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x12p0 : PLift (SliceCertificate entry103 grid103 12 0 43 53268741971) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x12p43 : PLift (SliceCertificate entry103 grid103 12 43 33 4370291689) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x12 : PLift (LevelCertificate entry103 grid103 12 1 57639033660) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x12p0.down line103x12p43.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x13p0 : PLift (SliceCertificate entry103 grid103 13 0 45 27213669419) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x13p45 : PLift (SliceCertificate entry103 grid103 13 45 30 1381371152) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x13 : PLift (LevelCertificate entry103 grid103 13 1 28595040571) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x13p0.down line103x13p45.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x14p0 : PLift (SliceCertificate entry103 grid103 14 0 47 14047172417) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x14p47 : PLift (SliceCertificate entry103 grid103 14 47 28 258829019) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x14 : PLift (LevelCertificate entry103 grid103 14 1 14306001436) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x14p0.down line103x14p47.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x15p0 : PLift (SliceCertificate entry103 grid103 15 0 52 7546367387) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x15p52 : PLift (SliceCertificate entry103 grid103 15 52 22 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x15 : PLift (LevelCertificate entry103 grid103 15 1 7546367387) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x15p0.down line103x15p52.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x16p0 : PLift (SliceCertificate entry103 grid103 16 0 56 4012104063) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x16p56 : PLift (SliceCertificate entry103 grid103 16 56 17 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x16 : PLift (LevelCertificate entry103 grid103 16 1 4012104063) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x16p0.down line103x16p56.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x17p0 : PLift (SliceCertificate entry103 grid103 17 0 58 1158237054) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x17p58 : PLift (SliceCertificate entry103 grid103 17 58 11 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x17 : PLift (LevelCertificate entry103 grid103 17 1 1158237054) := ⟨
  SliceCertificate.finish (SliceCertificate.join line103x17p0.down line103x17p58.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x18 : PLift (LevelCertificate entry103 grid103 18 1 252807667) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x19 : PLift (LevelCertificate entry103 grid103 19 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x20 : PLift (LevelCertificate entry103 grid103 20 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x21 : PLift (LevelCertificate entry103 grid103 21 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x22 : PLift (LevelCertificate entry103 grid103 22 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x23 : PLift (LevelCertificate entry103 grid103 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x24 : PLift (LevelCertificate entry103 grid103 24 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line103x26 : PLift (LevelCertificate entry103 grid103 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid103 : Paid ⟨1,56,57,225,3634734045403,33243,334⟩ 13963186518627 :=
  LevelCertificate.finish (r := entry103) (m := grid103) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line103x0.down (LevelCertificate.join line103x1.down line103x2.down)) (LevelCertificate.join line103x3.down (LevelCertificate.join line103x4.down line103x5.down))) (LevelCertificate.join (LevelCertificate.join line103x6.down (LevelCertificate.join line103x7.down line103x8.down)) (LevelCertificate.join (LevelCertificate.join line103x9.down line103x10.down) (LevelCertificate.join line103x11.down line103x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line103x13.down (LevelCertificate.join line103x14.down line103x15.down)) (LevelCertificate.join line103x16.down (LevelCertificate.join line103x17.down line103x18.down))) (LevelCertificate.join (LevelCertificate.join line103x19.down (LevelCertificate.join line103x20.down line103x21.down)) (LevelCertificate.join (LevelCertificate.join line103x22.down line103x23.down) (LevelCertificate.join line103x24.down line103x26.down))))) (by decide) (by decide)

private def entry32 : Row := ⟨3,52,53,225,487510333594,32749,344⟩
private def grid32 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line32x0 : PLift (LevelCertificate entry32 grid32 0 5 2068999870667) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line32x5 : PLift (LevelCertificate entry32 grid32 5 5 899495600555) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line32x10 : PLift (LevelCertificate entry32 grid32 10 6 136821746474) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line32x16 : PLift (LevelCertificate entry32 grid32 16 9 2144356915) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid32 : Paid ⟨3,52,53,225,487510333594,32749,344⟩ 3107461574611 :=
  LevelCertificate.finish (r := entry32) (m := grid32) (LevelCertificate.join (LevelCertificate.join line32x0.down line32x5.down) (LevelCertificate.join line32x10.down line32x16.down)) (by decide) (by decide)

private def entry5 : Row := ⟨3,37,39,378,8976096,41005,578⟩
private def grid5 : Mesh := ⟨6,54,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line5x0 : PLift (LevelCertificate entry5 grid5 0 6 451074362) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid5 : Paid ⟨3,37,39,378,8976096,41005,578⟩ 451074362 :=
  LevelCertificate.finish (r := entry5) (m := grid5) line5x0.down (by decide) (by decide)

private def entry74 : Row := ⟨0,57,58,225,5011190835431,33109,334⟩
private def grid74 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line74x0 : PLift (LevelCertificate entry74 grid74 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid74 : Paid ⟨0,57,58,225,5011190835431,33109,334⟩ 0 :=
  LevelCertificate.finish (r := entry74) (m := grid74) line74x0.down (by decide) (by decide)

private def entry63 : Row := ⟨0,46,47,225,1637675102818,33798,333⟩
private def grid63 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line63x0 : PLift (LevelCertificate entry63 grid63 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid63 : Paid ⟨0,46,47,225,1637675102818,33798,333⟩ 0 :=
  LevelCertificate.finish (r := entry63) (m := grid63) line63x0.down (by decide) (by decide)

end Tri.Price.Checked
