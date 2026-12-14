import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry112 : Row := ⟨1,65,66,225,6589546562641,33054,334⟩
private def grid112 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x0p0 : PLift (SliceCertificate entry112 grid112 0 0 16 804458502272) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x0p16 : PLift (SliceCertificate entry112 grid112 0 16 32 2113461193659) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x0p48 : PLift (SliceCertificate entry112 grid112 0 48 32 773657049288) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x0 : PLift (LevelCertificate entry112 grid112 0 1 3691576745219) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x0p0.down (SliceCertificate.join line112x0p16.down line112x0p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x1p0 : PLift (SliceCertificate entry112 grid112 1 0 17 901964663377) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x1p17 : PLift (SliceCertificate entry112 grid112 1 17 33 2129239144954) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x1p50 : PLift (SliceCertificate entry112 grid112 1 50 30 631242282394) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x1 : PLift (LevelCertificate entry112 grid112 1 1 3662446090725) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x1p0.down (SliceCertificate.join line112x1p17.down line112x1p50.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x2p0 : PLift (SliceCertificate entry112 grid112 2 0 17 895444358413) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x2p17 : PLift (SliceCertificate entry112 grid112 2 17 33 1983036381791) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x2p50 : PLift (SliceCertificate entry112 grid112 2 50 29 505458358506) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x2 : PLift (LevelCertificate entry112 grid112 2 1 3383939098710) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x2p0.down (SliceCertificate.join line112x2p17.down line112x2p50.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x3p0 : PLift (SliceCertificate entry112 grid112 3 0 18 882538417139) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x3p18 : PLift (SliceCertificate entry112 grid112 3 18 33 1709311095282) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x3p51 : PLift (SliceCertificate entry112 grid112 3 51 28 361952247745) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x3 : PLift (LevelCertificate entry112 grid112 3 1 2953801760166) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x3p0.down (SliceCertificate.join line112x3p18.down line112x3p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x4p0 : PLift (SliceCertificate entry112 grid112 4 0 18 764682037635) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x4p18 : PLift (SliceCertificate entry112 grid112 4 18 33 1418916209724) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x4p51 : PLift (SliceCertificate entry112 grid112 4 51 28 258039459246) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x4 : PLift (LevelCertificate entry112 grid112 4 1 2441637706605) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x4p0.down (SliceCertificate.join line112x4p18.down line112x4p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x5p0 : PLift (SliceCertificate entry112 grid112 5 0 20 722066970128) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x5p20 : PLift (SliceCertificate entry112 grid112 5 20 34 1072012515457) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x5p54 : PLift (SliceCertificate entry112 grid112 5 54 25 132778437136) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x5 : PLift (LevelCertificate entry112 grid112 5 1 1926857922721) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x5p0.down (SliceCertificate.join line112x5p20.down line112x5p54.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x6p0 : PLift (SliceCertificate entry112 grid112 6 0 21 624659783039) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x6p21 : PLift (SliceCertificate entry112 grid112 6 21 35 769434138557) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x6p56 : PLift (SliceCertificate entry112 grid112 6 56 22 63735966851) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x6 : PLift (LevelCertificate entry112 grid112 6 1 1457829888447) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x6p0.down (SliceCertificate.join line112x6p21.down line112x6p56.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x7p0 : PLift (SliceCertificate entry112 grid112 7 0 22 513724593020) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x7p22 : PLift (SliceCertificate entry112 grid112 7 22 35 516580007570) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x7p57 : PLift (SliceCertificate entry112 grid112 7 57 21 34728867588) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x7 : PLift (LevelCertificate entry112 grid112 7 1 1065033468178) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x7p0.down (SliceCertificate.join line112x7p22.down line112x7p57.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x8p0 : PLift (SliceCertificate entry112 grid112 8 0 24 438839050109) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x8p24 : PLift (SliceCertificate entry112 grid112 8 24 36 308183760638) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x8p60 : PLift (SliceCertificate entry112 grid112 8 60 18 18521541476) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x8 : PLift (LevelCertificate entry112 grid112 8 1 765544352223) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x8p0.down (SliceCertificate.join line112x8p24.down line112x8p60.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x9p0 : PLift (SliceCertificate entry112 grid112 9 0 25 358553608793) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x9p25 : PLift (SliceCertificate entry112 grid112 9 25 37 185150853748) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x9p62 : PLift (SliceCertificate entry112 grid112 9 62 15 9966356994) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x9 : PLift (LevelCertificate entry112 grid112 9 1 553670819535) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x9p0.down (SliceCertificate.join line112x9p25.down line112x9p62.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x10p0 : PLift (SliceCertificate entry112 grid112 10 0 27 299317355359) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x10p27 : PLift (SliceCertificate entry112 grid112 10 27 38 99185741220) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x10p65 : PLift (SliceCertificate entry112 grid112 10 65 12 4501619279) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x10 : PLift (LevelCertificate entry112 grid112 10 1 403004715858) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x10p0.down (SliceCertificate.join line112x10p27.down line112x10p65.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x11p0 : PLift (SliceCertificate entry112 grid112 11 0 28 233181765115) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x11p28 : PLift (SliceCertificate entry112 grid112 11 28 38 52936103359) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x11p66 : PLift (SliceCertificate entry112 grid112 11 66 10 1916692457) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x11 : PLift (LevelCertificate entry112 grid112 11 1 288034560931) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x11p0.down (SliceCertificate.join line112x11p28.down line112x11p66.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x12p0 : PLift (SliceCertificate entry112 grid112 12 0 30 176200429732) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x12p30 : PLift (SliceCertificate entry112 grid112 12 30 40 24624740295) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x12p70 : PLift (SliceCertificate entry112 grid112 12 70 6 696949878) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x12 : PLift (LevelCertificate entry112 grid112 12 1 201522119905) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x12p0.down (SliceCertificate.join line112x12p30.down line112x12p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x13p0 : PLift (SliceCertificate entry112 grid112 13 0 31 123912004540) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x13p31 : PLift (SliceCertificate entry112 grid112 13 31 41 11663262044) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x13p72 : PLift (SliceCertificate entry112 grid112 13 72 3 207792110) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x13 : PLift (LevelCertificate entry112 grid112 13 1 135783058694) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x13p0.down (SliceCertificate.join line112x13p31.down line112x13p72.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x14p0 : PLift (SliceCertificate entry112 grid112 14 0 32 79910957147) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x14p32 : PLift (SliceCertificate entry112 grid112 14 32 41 5592302685) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x14p73 : PLift (SliceCertificate entry112 grid112 14 73 2 71548011) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x14 : PLift (LevelCertificate entry112 grid112 14 1 85574807843) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x14p0.down (SliceCertificate.join line112x14p32.down line112x14p73.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x15p0 : PLift (SliceCertificate entry112 grid112 15 0 32 46594052269) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x15p32 : PLift (SliceCertificate entry112 grid112 15 32 42 2461284052) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x15 : PLift (LevelCertificate entry112 grid112 15 1 49055336321) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x15p0.down line112x15p32.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x16p0 : PLift (SliceCertificate entry112 grid112 16 0 32 24442954360) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x16p32 : PLift (SliceCertificate entry112 grid112 16 32 41 2122368834) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x16 : PLift (LevelCertificate entry112 grid112 16 1 26565323194) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x16p0.down line112x16p32.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x17p0 : PLift (SliceCertificate entry112 grid112 17 0 33 11672453355) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x17p33 : PLift (SliceCertificate entry112 grid112 17 33 36 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x17 : PLift (LevelCertificate entry112 grid112 17 1 11672453355) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x17p0.down line112x17p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x18p0 : PLift (SliceCertificate entry112 grid112 18 0 33 7283892252) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x18p33 : PLift (SliceCertificate entry112 grid112 18 33 30 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x18 : PLift (LevelCertificate entry112 grid112 18 1 7283892252) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x18p0.down line112x18p33.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x19p0 : PLift (SliceCertificate entry112 grid112 19 0 34 4201010938) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x19p34 : PLift (SliceCertificate entry112 grid112 19 34 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x19 : PLift (LevelCertificate entry112 grid112 19 1 4201010938) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x19p0.down line112x19p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x20p0 : PLift (SliceCertificate entry112 grid112 20 0 34 1871154783) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x20p34 : PLift (SliceCertificate entry112 grid112 20 34 19 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x20 : PLift (LevelCertificate entry112 grid112 20 1 1871154783) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x20p0.down line112x20p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x21p0 : PLift (SliceCertificate entry112 grid112 21 0 35 424698097) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x21p35 : PLift (SliceCertificate entry112 grid112 21 35 12 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x21 : PLift (LevelCertificate entry112 grid112 21 1 424698097) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x21p0.down line112x21p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x22p0 : PLift (SliceCertificate entry112 grid112 22 0 35 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x22p35 : PLift (SliceCertificate entry112 grid112 22 35 6 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x22 : PLift (LevelCertificate entry112 grid112 22 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line112x22p0.down line112x22p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x23 : PLift (LevelCertificate entry112 grid112 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x24 : PLift (LevelCertificate entry112 grid112 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x25 : PLift (LevelCertificate entry112 grid112 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line112x26 : PLift (LevelCertificate entry112 grid112 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid112 : Paid ⟨1,65,66,225,6589546562641,33054,334⟩ 23117330984700 :=
  LevelCertificate.finish (r := entry112) (m := grid112) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line112x0.down (LevelCertificate.join line112x1.down line112x2.down)) (LevelCertificate.join line112x3.down (LevelCertificate.join line112x4.down line112x5.down))) (LevelCertificate.join (LevelCertificate.join line112x6.down (LevelCertificate.join line112x7.down line112x8.down)) (LevelCertificate.join (LevelCertificate.join line112x9.down line112x10.down) (LevelCertificate.join line112x11.down line112x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line112x13.down (LevelCertificate.join line112x14.down line112x15.down)) (LevelCertificate.join (LevelCertificate.join line112x16.down line112x17.down) (LevelCertificate.join line112x18.down line112x19.down))) (LevelCertificate.join (LevelCertificate.join line112x20.down (LevelCertificate.join line112x21.down line112x22.down)) (LevelCertificate.join (LevelCertificate.join line112x23.down line112x24.down) (LevelCertificate.join line112x25.down line112x26.down))))) (by decide) (by decide)

end Tri.Price.Checked
