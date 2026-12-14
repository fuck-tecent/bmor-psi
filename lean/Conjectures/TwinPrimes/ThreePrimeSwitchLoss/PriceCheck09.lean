import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry111 : Row := ⟨1,64,65,225,6247085029098,33065,334⟩
private def grid111 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x0p0 : PLift (SliceCertificate entry111 grid111 0 0 16 826523286628) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x0p16 : PLift (SliceCertificate entry111 grid111 0 16 34 2104793985257) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x0p50 : PLift (SliceCertificate entry111 grid111 0 50 30 647512075672) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x0 : PLift (LevelCertificate entry111 grid111 0 1 3578829347557) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x0p0.down (SliceCertificate.join line111x0p16.down line111x0p50.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x1p0 : PLift (SliceCertificate entry111 grid111 1 0 17 924423992115) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x1p17 : PLift (SliceCertificate entry111 grid111 1 17 34 2058285193115) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x1p51 : PLift (SliceCertificate entry111 grid111 1 51 29 560330008006) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x1 : PLift (LevelCertificate entry111 grid111 1 1 3543039193236) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x1p0.down (SliceCertificate.join line111x1p17.down line111x1p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x2p0 : PLift (SliceCertificate entry111 grid111 2 0 18 981491608921) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x2p18 : PLift (SliceCertificate entry111 grid111 2 18 35 1897048422856) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x2p53 : PLift (SliceCertificate entry111 grid111 2 53 26 381790967310) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x2 : PLift (LevelCertificate entry111 grid111 2 1 3260330999087) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x2p0.down (SliceCertificate.join line111x2p18.down line111x2p53.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x3p0 : PLift (SliceCertificate entry111 grid111 3 0 19 964103673871) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x3p19 : PLift (SliceCertificate entry111 grid111 3 19 35 1595872992952) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x3p54 : PLift (SliceCertificate entry111 grid111 3 54 25 270218379827) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x3 : PLift (LevelCertificate entry111 grid111 3 1 2830195046650) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x3p0.down (SliceCertificate.join line111x3p19.down line111x3p54.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x4p0 : PLift (SliceCertificate entry111 grid111 4 0 19 839255259198) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x4p19 : PLift (SliceCertificate entry111 grid111 4 19 36 1313052431560) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x4p55 : PLift (SliceCertificate entry111 grid111 4 55 24 172807744708) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x4 : PLift (LevelCertificate entry111 grid111 4 1 2325115435466) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x4p0.down (SliceCertificate.join line111x4p19.down line111x4p55.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x5p0 : PLift (SliceCertificate entry111 grid111 5 0 20 740432078259) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x5p20 : PLift (SliceCertificate entry111 grid111 5 20 36 979633129190) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x5p56 : PLift (SliceCertificate entry111 grid111 5 56 23 102761012345) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x5 : PLift (LevelCertificate entry111 grid111 5 1 1822826219794) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x5p0.down (SliceCertificate.join line111x5p20.down line111x5p56.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x6p0 : PLift (SliceCertificate entry111 grid111 6 0 21 631998854271) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x6p21 : PLift (SliceCertificate entry111 grid111 6 21 37 689084553967) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x6p58 : PLift (SliceCertificate entry111 grid111 6 58 20 47718708816) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x6 : PLift (LevelCertificate entry111 grid111 6 1 1368802117054) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x6p0.down (SliceCertificate.join line111x6p21.down line111x6p58.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x7p0 : PLift (SliceCertificate entry111 grid111 7 0 23 538597050238) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x7p23 : PLift (SliceCertificate entry111 grid111 7 23 37 431506547051) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x7p60 : PLift (SliceCertificate entry111 grid111 7 60 18 25682864390) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x7 : PLift (LevelCertificate entry111 grid111 7 1 995786461679) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x7p0.down (SliceCertificate.join line111x7p23.down line111x7p60.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x8p0 : PLift (SliceCertificate entry111 grid111 8 0 24 421899266477) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x8p24 : PLift (SliceCertificate entry111 grid111 8 24 38 275723869599) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x8p62 : PLift (SliceCertificate entry111 grid111 8 62 16 14836375831) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x8 : PLift (LevelCertificate entry111 grid111 8 1 712459511907) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x8p0.down (SliceCertificate.join line111x8p24.down line111x8p62.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x9p0 : PLift (SliceCertificate entry111 grid111 9 0 25 337749893673) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x9p25 : PLift (SliceCertificate entry111 grid111 9 25 39 167524171210) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x9p64 : PLift (SliceCertificate entry111 grid111 9 64 13 7933705821) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x9 : PLift (LevelCertificate entry111 grid111 9 1 513207770704) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x9p0.down (SliceCertificate.join line111x9p25.down line111x9p64.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x10p0 : PLift (SliceCertificate entry111 grid111 10 0 27 277004862327) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x10p27 : PLift (SliceCertificate entry111 grid111 10 27 40 91470942159) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x10p67 : PLift (SliceCertificate entry111 grid111 10 67 10 3581457655) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x10 : PLift (LevelCertificate entry111 grid111 10 1 372057262141) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x10p0.down (SliceCertificate.join line111x10p27.down line111x10p67.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x11p0 : PLift (SliceCertificate entry111 grid111 11 0 29 219624944435) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x11p29 : PLift (SliceCertificate entry111 grid111 11 29 41 45851068597) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x11p70 : PLift (SliceCertificate entry111 grid111 11 70 6 1264693521) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x11 : PLift (LevelCertificate entry111 grid111 11 1 266740706553) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x11p0.down (SliceCertificate.join line111x11p29.down line111x11p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x12p0 : PLift (SliceCertificate entry111 grid111 12 0 30 161790789596) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x12p30 : PLift (SliceCertificate entry111 grid111 12 30 42 24220277046) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x12p72 : PLift (SliceCertificate entry111 grid111 12 72 4 474303702) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x12 : PLift (LevelCertificate entry111 grid111 12 1 186485370344) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x12p0.down (SliceCertificate.join line111x12p30.down line111x12p72.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x13p0 : PLift (SliceCertificate entry111 grid111 13 0 33 115045019128) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x13p33 : PLift (SliceCertificate entry111 grid111 13 33 42 10213919586) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x13 : PLift (LevelCertificate entry111 grid111 13 1 125258938714) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x13p0.down line111x13p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x14p0 : PLift (SliceCertificate entry111 grid111 14 0 33 73593220503) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x14p33 : PLift (SliceCertificate entry111 grid111 14 33 42 5194513507) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x14 : PLift (LevelCertificate entry111 grid111 14 1 78787734010) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x14p0.down line111x14p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x15p0 : PLift (SliceCertificate entry111 grid111 15 0 34 42823930204) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x15p34 : PLift (SliceCertificate entry111 grid111 15 34 40 2195153240) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x15 : PLift (LevelCertificate entry111 grid111 15 1 45019083444) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x15p0.down line111x15p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x16p0 : PLift (SliceCertificate entry111 grid111 16 0 34 22505114496) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x16p34 : PLift (SliceCertificate entry111 grid111 16 34 39 1841189190) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x16 : PLift (LevelCertificate entry111 grid111 16 1 24346303686) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x16p0.down line111x16p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x17p0 : PLift (SliceCertificate entry111 grid111 17 0 35 10665640812) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x17p35 : PLift (SliceCertificate entry111 grid111 17 35 34 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x17 : PLift (LevelCertificate entry111 grid111 17 1 10665640812) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x17p0.down line111x17p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x18p0 : PLift (SliceCertificate entry111 grid111 18 0 35 6575045558) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x18p35 : PLift (SliceCertificate entry111 grid111 18 35 28 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x18 : PLift (LevelCertificate entry111 grid111 18 1 6575045558) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x18p0.down line111x18p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x19p0 : PLift (SliceCertificate entry111 grid111 19 0 36 3743468816) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x19p36 : PLift (SliceCertificate entry111 grid111 19 36 22 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x19 : PLift (LevelCertificate entry111 grid111 19 1 3743468816) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x19p0.down line111x19p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x20p0 : PLift (SliceCertificate entry111 grid111 20 0 36 1621349846) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x20p36 : PLift (SliceCertificate entry111 grid111 20 36 17 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x20 : PLift (LevelCertificate entry111 grid111 20 1 1621349846) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x20p0.down line111x20p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x21p0 : PLift (SliceCertificate entry111 grid111 21 0 37 432442312) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x21p37 : PLift (SliceCertificate entry111 grid111 21 37 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x21 : PLift (LevelCertificate entry111 grid111 21 1 432442312) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x21p0.down line111x21p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x22p0 : PLift (SliceCertificate entry111 grid111 22 0 38 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x22p38 : PLift (SliceCertificate entry111 grid111 22 38 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x22 : PLift (LevelCertificate entry111 grid111 22 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line111x22p0.down line111x22p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x23 : PLift (LevelCertificate entry111 grid111 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x24 : PLift (LevelCertificate entry111 grid111 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x25 : PLift (LevelCertificate entry111 grid111 25 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line111x27 : PLift (LevelCertificate entry111 grid111 27 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid111 : Paid ⟨1,64,65,225,6247085029098,33065,334⟩ 22072325449370 :=
  LevelCertificate.finish (r := entry111) (m := grid111) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line111x0.down (LevelCertificate.join line111x1.down line111x2.down)) (LevelCertificate.join line111x3.down (LevelCertificate.join line111x4.down line111x5.down))) (LevelCertificate.join (LevelCertificate.join line111x6.down (LevelCertificate.join line111x7.down line111x8.down)) (LevelCertificate.join (LevelCertificate.join line111x9.down line111x10.down) (LevelCertificate.join line111x11.down line111x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line111x13.down (LevelCertificate.join line111x14.down line111x15.down)) (LevelCertificate.join (LevelCertificate.join line111x16.down line111x17.down) (LevelCertificate.join line111x18.down line111x19.down))) (LevelCertificate.join (LevelCertificate.join line111x20.down (LevelCertificate.join line111x21.down line111x22.down)) (LevelCertificate.join (LevelCertificate.join line111x23.down line111x24.down) (LevelCertificate.join line111x25.down line111x27.down))))) (by decide) (by decide)

end Tri.Price.Checked
