import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry108 : Row := ⟨1,61,62,225,5244221618948,33110,334⟩
private def grid108 : Mesh := ⟨32,384,320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x0p0 : PLift (SliceCertificate entry108 grid108 0 0 27 1725710955223) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x0p27 : PLift (SliceCertificate entry108 grid108 0 27 37 1109759853261) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x0 : PLift (LevelCertificate entry108 grid108 0 1 2835470808484) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x0p0.down line108x0p27.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x1p0 : PLift (SliceCertificate entry108 grid108 1 0 28 1807256622061) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x1p28 : PLift (SliceCertificate entry108 grid108 1 28 36 1004221767780) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x1 : PLift (LevelCertificate entry108 grid108 1 1 2811478389841) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x1p0.down line108x1p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x2p0 : PLift (SliceCertificate entry108 grid108 2 0 28 1738173775689) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x2p28 : PLift (SliceCertificate entry108 grid108 2 28 36 893768317602) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x2 : PLift (LevelCertificate entry108 grid108 2 1 2631942093291) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x2p0.down line108x2p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x3p0 : PLift (SliceCertificate entry108 grid108 3 0 29 1633200867620) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x3p29 : PLift (SliceCertificate entry108 grid108 3 29 35 708668472842) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x3 : PLift (LevelCertificate entry108 grid108 3 1 2341869340462) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x3p0.down line108x3p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x4p0 : PLift (SliceCertificate entry108 grid108 4 0 29 1432868220119) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x4p29 : PLift (SliceCertificate entry108 grid108 4 29 35 568996414165) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x4 : PLift (LevelCertificate entry108 grid108 4 1 2001864634284) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x4p0.down line108x4p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x5p0 : PLift (SliceCertificate entry108 grid108 5 0 30 1226531062573) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x5p30 : PLift (SliceCertificate entry108 grid108 5 30 34 412313880452) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x5 : PLift (LevelCertificate entry108 grid108 5 1 1638844943025) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x5p0.down line108x5p30.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x6p0 : PLift (SliceCertificate entry108 grid108 6 0 31 1024167596831) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x6p31 : PLift (SliceCertificate entry108 grid108 6 31 32 277367723187) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x6 : PLift (LevelCertificate entry108 grid108 6 1 1301535320018) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x6p0.down line108x6p31.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x7p0 : PLift (SliceCertificate entry108 grid108 7 0 32 819906099376) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x7p32 : PLift (SliceCertificate entry108 grid108 7 32 31 182384460001) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x7 : PLift (LevelCertificate entry108 grid108 7 1 1002290559377) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x7p0.down line108x7p32.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x8p0 : PLift (SliceCertificate entry108 grid108 8 0 32 630679936172) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x8p32 : PLift (SliceCertificate entry108 grid108 8 32 31 125099650990) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x8 : PLift (LevelCertificate entry108 grid108 8 1 755779587162) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x8p0.down line108x8p32.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x9p0 : PLift (SliceCertificate entry108 grid108 9 0 34 492088325748) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x9p34 : PLift (SliceCertificate entry108 grid108 9 34 29 69210381708) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x9 : PLift (LevelCertificate entry108 grid108 9 1 561298707456) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x9p0.down line108x9p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x10p0 : PLift (SliceCertificate entry108 grid108 10 0 35 376453670999) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x10p35 : PLift (SliceCertificate entry108 grid108 10 35 27 37394862609) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x10 : PLift (LevelCertificate entry108 grid108 10 1 413848533608) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x10p0.down line108x10p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x11p0 : PLift (SliceCertificate entry108 grid108 11 0 37 287227659251) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x11p37 : PLift (SliceCertificate entry108 grid108 11 37 25 16067219244) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x11 : PLift (LevelCertificate entry108 grid108 11 1 303294878495) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x11p0.down line108x11p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x12p0 : PLift (SliceCertificate entry108 grid108 12 0 37 212725333082) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x12p37 : PLift (SliceCertificate entry108 grid108 12 37 25 8895039113) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x12 : PLift (LevelCertificate entry108 grid108 12 1 221620372195) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x12p0.down line108x12p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x13p0 : PLift (SliceCertificate entry108 grid108 13 0 39 159068541939) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x13p39 : PLift (SliceCertificate entry108 grid108 13 39 22 1973618272) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x13 : PLift (LevelCertificate entry108 grid108 13 1 161042160211) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x13p0.down line108x13p39.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x14p0 : PLift (SliceCertificate entry108 grid108 14 0 41 112750616239) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x14p41 : PLift (SliceCertificate entry108 grid108 14 41 20 224951332) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x14 : PLift (LevelCertificate entry108 grid108 14 1 112975567571) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x14p0.down line108x14p41.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x15p0 : PLift (SliceCertificate entry108 grid108 15 0 43 76248100943) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x15p43 : PLift (SliceCertificate entry108 grid108 15 43 18 67400240) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x15 : PLift (LevelCertificate entry108 grid108 15 1 76315501183) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x15p0.down line108x15p43.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x16p0 : PLift (SliceCertificate entry108 grid108 16 0 45 48129605808) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x16p45 : PLift (SliceCertificate entry108 grid108 16 45 15 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x16 : PLift (LevelCertificate entry108 grid108 16 1 48129605808) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x16p0.down line108x16p45.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x17p0 : PLift (SliceCertificate entry108 grid108 17 0 48 27978815241) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x17p48 : PLift (SliceCertificate entry108 grid108 17 48 12 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x17 : PLift (LevelCertificate entry108 grid108 17 1 27978815241) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x17p0.down line108x17p48.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x18p0 : PLift (SliceCertificate entry108 grid108 18 0 50 16540186655) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x18p50 : PLift (SliceCertificate entry108 grid108 18 50 9 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x18 : PLift (LevelCertificate entry108 grid108 18 1 16540186655) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x18p0.down line108x18p50.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x19p0 : PLift (SliceCertificate entry108 grid108 19 0 51 7781088306) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x19p51 : PLift (SliceCertificate entry108 grid108 19 51 6 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x19 : PLift (LevelCertificate entry108 grid108 19 1 7781088306) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x19p0.down line108x19p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x20p0 : PLift (SliceCertificate entry108 grid108 20 0 51 4206378785) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x20p51 : PLift (SliceCertificate entry108 grid108 20 51 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x20 : PLift (LevelCertificate entry108 grid108 20 1 4206378785) := ⟨
  SliceCertificate.finish (SliceCertificate.join line108x20p0.down line108x20p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x21 : PLift (LevelCertificate entry108 grid108 21 1 2275456957) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x22 : PLift (LevelCertificate entry108 grid108 22 1 1166104907) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x23 : PLift (LevelCertificate entry108 grid108 23 1 332415689) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x24 : PLift (LevelCertificate entry108 grid108 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x25 : PLift (LevelCertificate entry108 grid108 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x26 : PLift (LevelCertificate entry108 grid108 26 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x27 : PLift (LevelCertificate entry108 grid108 27 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line108x29 : PLift (LevelCertificate entry108 grid108 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid108 : Paid ⟨1,61,62,225,5244221618948,33110,334⟩ 19279881449011 :=
  LevelCertificate.finish (r := entry108) (m := grid108) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line108x0.down (LevelCertificate.join line108x1.down line108x2.down)) (LevelCertificate.join (LevelCertificate.join line108x3.down line108x4.down) (LevelCertificate.join line108x5.down line108x6.down))) (LevelCertificate.join (LevelCertificate.join line108x7.down (LevelCertificate.join line108x8.down line108x9.down)) (LevelCertificate.join (LevelCertificate.join line108x10.down line108x11.down) (LevelCertificate.join line108x12.down line108x13.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line108x14.down (LevelCertificate.join line108x15.down line108x16.down)) (LevelCertificate.join (LevelCertificate.join line108x17.down line108x18.down) (LevelCertificate.join line108x19.down line108x20.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line108x21.down line108x22.down) (LevelCertificate.join line108x23.down line108x24.down)) (LevelCertificate.join (LevelCertificate.join line108x25.down line108x26.down) (LevelCertificate.join line108x27.down line108x29.down))))) (by decide) (by decide)

private def entry38 : Row := ⟨3,58,59,225,472592939915,32749,344⟩
private def grid38 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line38x0 : PLift (LevelCertificate entry38 grid38 0 5 1794114101826) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line38x5 : PLift (LevelCertificate entry38 grid38 5 6 930863688493) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line38x11 : PLift (LevelCertificate entry38 grid38 11 7 93469532217) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line38x18 : PLift (LevelCertificate entry38 grid38 18 7 450120983) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid38 : Paid ⟨3,58,59,225,472592939915,32749,344⟩ 2818897443519 :=
  LevelCertificate.finish (r := entry38) (m := grid38) (LevelCertificate.join (LevelCertificate.join line38x0.down line38x5.down) (LevelCertificate.join line38x11.down line38x18.down)) (by decide) (by decide)

end Tri.Price.Checked
