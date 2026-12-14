import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry113 : Row := ⟨1,66,67,225,6936722067309,33043,334⟩
private def grid113 : Mesh := ⟨32,384,320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x0p0 : PLift (SliceCertificate entry113 grid113 0 0 22 1453292070471) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x0p22 : PLift (SliceCertificate entry113 grid113 0 22 40 1891385399649) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x0p62 : PLift (SliceCertificate entry113 grid113 0 62 2 5345164370) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x0 : PLift (LevelCertificate entry113 grid113 0 1 3350022634490) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x0p0.down (SliceCertificate.join line113x0p22.down line113x0p62.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x1p0 : PLift (SliceCertificate entry113 grid113 1 0 22 1509449618788) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x1p22 : PLift (SliceCertificate entry113 grid113 1 22 40 1850648734196) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x1p62 : PLift (SliceCertificate entry113 grid113 1 62 2 5659452850) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x1 : PLift (LevelCertificate entry113 grid113 1 1 3365757805834) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x1p0.down (SliceCertificate.join line113x1p22.down line113x1p62.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x2p0 : PLift (SliceCertificate entry113 grid113 2 0 24 1677021094161) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x2p24 : PLift (SliceCertificate entry113 grid113 2 24 40 1523190016741) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x2 : PLift (LevelCertificate entry113 grid113 2 1 3200211110902) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x2p0.down line113x2p24.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x3p0 : PLift (SliceCertificate entry113 grid113 3 0 24 1591947137693) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x3p24 : PLift (SliceCertificate entry113 grid113 3 24 40 1302313090519) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x3 : PLift (LevelCertificate entry113 grid113 3 1 2894260228212) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x3p0.down line113x3p24.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x4p0 : PLift (SliceCertificate entry113 grid113 4 0 25 1536010161477) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x4p25 : PLift (SliceCertificate entry113 grid113 4 25 39 987670592636) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x4 : PLift (LevelCertificate entry113 grid113 4 1 2523680754113) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x4p0.down line113x4p25.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x5p0 : PLift (SliceCertificate entry113 grid113 5 0 25 1350253149484) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x5p25 : PLift (SliceCertificate entry113 grid113 5 25 39 765421211237) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x5 : PLift (LevelCertificate entry113 grid113 5 1 2115674360721) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x5p0.down line113x5p25.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x6p0 : PLift (SliceCertificate entry113 grid113 6 0 27 1249541694788) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x6p27 : PLift (SliceCertificate entry113 grid113 6 27 36 467210811919) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x6 : PLift (LevelCertificate entry113 grid113 6 1 1716752506707) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x6p0.down line113x6p27.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x7p0 : PLift (SliceCertificate entry113 grid113 7 0 27 1012140686783) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x7p27 : PLift (SliceCertificate entry113 grid113 7 27 36 331171163958) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x7 : PLift (LevelCertificate entry113 grid113 7 1 1343311850741) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x7p0.down line113x7p27.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x8p0 : PLift (SliceCertificate entry113 grid113 8 0 28 823718531335) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x8p28 : PLift (SliceCertificate entry113 grid113 8 28 35 209318017254) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x8 : PLift (LevelCertificate entry113 grid113 8 1 1033036548589) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x8p0.down line113x8p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x9p0 : PLift (SliceCertificate entry113 grid113 9 0 28 636491234164) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x9p28 : PLift (SliceCertificate entry113 grid113 9 28 35 142369314033) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x9 : PLift (LevelCertificate entry113 grid113 9 1 778860548197) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x9p0.down line113x9p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x10p0 : PLift (SliceCertificate entry113 grid113 10 0 30 515316770552) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x10p30 : PLift (SliceCertificate entry113 grid113 10 30 32 73083280600) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x10 : PLift (LevelCertificate entry113 grid113 10 1 588400051152) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x10p0.down line113x10p30.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x11p0 : PLift (SliceCertificate entry113 grid113 11 0 31 400853879936) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x11p31 : PLift (SliceCertificate entry113 grid113 11 31 31 41777381445) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x11 : PLift (LevelCertificate entry113 grid113 11 1 442631261381) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x11p0.down line113x11p31.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x12p0 : PLift (SliceCertificate entry113 grid113 12 0 33 312046189466) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x12p33 : PLift (SliceCertificate entry113 grid113 12 33 29 19087053103) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x12 : PLift (LevelCertificate entry113 grid113 12 1 331133242569) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x12p0.down line113x12p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x13p0 : PLift (SliceCertificate entry113 grid113 13 0 35 239471230956) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x13p35 : PLift (SliceCertificate entry113 grid113 13 35 26 5982575249) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x13 : PLift (LevelCertificate entry113 grid113 13 1 245453806205) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x13p0.down line113x13p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x14p0 : PLift (SliceCertificate entry113 grid113 14 0 35 174339232324) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x14p35 : PLift (SliceCertificate entry113 grid113 14 35 26 2539179277) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x14 : PLift (LevelCertificate entry113 grid113 14 1 176878411601) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x14p0.down line113x14p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x15p0 : PLift (SliceCertificate entry113 grid113 15 0 35 123075823455) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x15p35 : PLift (SliceCertificate entry113 grid113 15 35 26 965912250) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x15 : PLift (LevelCertificate entry113 grid113 15 1 124041735705) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x15p0.down line113x15p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x16p0 : PLift (SliceCertificate entry113 grid113 16 0 36 82340420880) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x16p36 : PLift (SliceCertificate entry113 grid113 16 36 24 231477419) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x16 : PLift (LevelCertificate entry113 grid113 16 1 82571898299) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x16p0.down line113x16p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x17p0 : PLift (SliceCertificate entry113 grid113 17 0 36 50874130388) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x17p36 : PLift (SliceCertificate entry113 grid113 17 36 24 74808988) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x17 : PLift (LevelCertificate entry113 grid113 17 1 50948939376) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x17p0.down line113x17p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x18p0 : PLift (SliceCertificate entry113 grid113 18 0 37 31260016618) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x18p37 : PLift (SliceCertificate entry113 grid113 18 37 22 20511014) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x18 : PLift (LevelCertificate entry113 grid113 18 1 31280527632) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x18p0.down line113x18p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x19p0 : PLift (SliceCertificate entry113 grid113 19 0 37 14457399736) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x19p37 : PLift (SliceCertificate entry113 grid113 19 37 20 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x19 : PLift (LevelCertificate entry113 grid113 19 1 14457399736) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x19p0.down line113x19p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x20p0 : PLift (SliceCertificate entry113 grid113 20 0 37 7900597727) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x20p37 : PLift (SliceCertificate entry113 grid113 20 37 16 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x20 : PLift (LevelCertificate entry113 grid113 20 1 7900597727) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x20p0.down line113x20p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x21p0 : PLift (SliceCertificate entry113 grid113 21 0 38 5111156511) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x21p38 : PLift (SliceCertificate entry113 grid113 21 38 12 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x21 : PLift (LevelCertificate entry113 grid113 21 1 5111156511) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x21p0.down line113x21p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x22p0 : PLift (SliceCertificate entry113 grid113 22 0 39 3167633577) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x22p39 : PLift (SliceCertificate entry113 grid113 22 39 7 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x22 : PLift (LevelCertificate entry113 grid113 22 1 3167633577) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x22p0.down line113x22p39.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x23p0 : PLift (SliceCertificate entry113 grid113 23 0 39 1341339792) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x23p39 : PLift (SliceCertificate entry113 grid113 23 39 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x23 : PLift (LevelCertificate entry113 grid113 23 1 1341339792) := ⟨
  SliceCertificate.finish (SliceCertificate.join line113x23p0.down line113x23p39.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x24 : PLift (LevelCertificate entry113 grid113 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x25 : PLift (LevelCertificate entry113 grid113 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x26 : PLift (LevelCertificate entry113 grid113 26 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x27 : PLift (LevelCertificate entry113 grid113 27 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x28 : PLift (LevelCertificate entry113 grid113 28 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line113x30 : PLift (LevelCertificate entry113 grid113 30 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid113 : Paid ⟨1,66,67,225,6936722067309,33043,334⟩ 24426886349769 :=
  LevelCertificate.finish (r := entry113) (m := grid113) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line113x0.down (LevelCertificate.join line113x1.down line113x2.down)) (LevelCertificate.join (LevelCertificate.join line113x3.down line113x4.down) (LevelCertificate.join line113x5.down line113x6.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line113x7.down line113x8.down) (LevelCertificate.join line113x9.down line113x10.down)) (LevelCertificate.join (LevelCertificate.join line113x11.down line113x12.down) (LevelCertificate.join line113x13.down line113x14.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line113x15.down (LevelCertificate.join line113x16.down line113x17.down)) (LevelCertificate.join (LevelCertificate.join line113x18.down line113x19.down) (LevelCertificate.join line113x20.down line113x21.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line113x22.down line113x23.down) (LevelCertificate.join line113x24.down line113x25.down)) (LevelCertificate.join (LevelCertificate.join line113x26.down line113x27.down) (LevelCertificate.join line113x28.down line113x30.down))))) (by decide) (by decide)

end Tri.Price.Checked
