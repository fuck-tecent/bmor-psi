import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry104 : Row := ⟨1,57,58,225,3952017797754,33208,334⟩
private def grid104 : Mesh := ⟨32,384,320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x0p0 : PLift (SliceCertificate entry104 grid104 0 0 36 1855916325342) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x0p36 : PLift (SliceCertificate entry104 grid104 0 36 28 487507328439) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x0 : PLift (LevelCertificate entry104 grid104 0 1 2343423653781) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x0p0.down line104x0p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x1p0 : PLift (SliceCertificate entry104 grid104 1 0 36 1840536538614) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x1p36 : PLift (SliceCertificate entry104 grid104 1 36 28 460385839096) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x1 : PLift (LevelCertificate entry104 grid104 1 1 2300922377710) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x1p0.down line104x1p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x2p0 : PLift (SliceCertificate entry104 grid104 2 0 38 1778483500684) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x2p38 : PLift (SliceCertificate entry104 grid104 2 38 26 346817801639) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x2 : PLift (LevelCertificate entry104 grid104 2 1 2125301302323) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x2p0.down line104x2p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x3p0 : PLift (SliceCertificate entry104 grid104 3 0 38 1583657753460) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x3p38 : PLift (SliceCertificate entry104 grid104 3 38 26 286504250311) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x3 : PLift (LevelCertificate entry104 grid104 3 1 1870162003771) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x3p0.down line104x3p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x4p0 : PLift (SliceCertificate entry104 grid104 4 0 39 1368641482700) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x4p39 : PLift (SliceCertificate entry104 grid104 4 39 25 211137806999) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x4 : PLift (LevelCertificate entry104 grid104 4 1 1579779289699) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x4p0.down line104x4p39.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x5p0 : PLift (SliceCertificate entry104 grid104 5 0 40 1134017757145) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x5p40 : PLift (SliceCertificate entry104 grid104 5 40 24 148878849330) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x5 : PLift (LevelCertificate entry104 grid104 5 1 1282896606475) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x5p0.down line104x5p40.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x6p0 : PLift (SliceCertificate entry104 grid104 6 0 42 925085424799) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x6p42 : PLift (SliceCertificate entry104 grid104 6 42 21 83701818783) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x6 : PLift (LevelCertificate entry104 grid104 6 1 1008787243582) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x6p0.down line104x6p42.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x7p0 : PLift (SliceCertificate entry104 grid104 7 0 42 713895233746) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x7p42 : PLift (SliceCertificate entry104 grid104 7 42 21 59387740538) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x7 : PLift (LevelCertificate entry104 grid104 7 1 773282974284) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x7p0.down line104x7p42.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x8p0 : PLift (SliceCertificate entry104 grid104 8 0 44 554684104633) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x8p44 : PLift (SliceCertificate entry104 grid104 8 44 19 28670915546) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x8 : PLift (LevelCertificate entry104 grid104 8 1 583355020179) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x8p0.down line104x8p44.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x9p0 : PLift (SliceCertificate entry104 grid104 9 0 44 413854063601) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x9p44 : PLift (SliceCertificate entry104 grid104 9 44 19 16960711753) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x9 : PLift (LevelCertificate entry104 grid104 9 1 430814775354) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x9p0.down line104x9p44.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x10p0 : PLift (SliceCertificate entry104 grid104 10 0 46 307051658786) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x10p46 : PLift (SliceCertificate entry104 grid104 10 46 16 3729868440) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x10 : PLift (LevelCertificate entry104 grid104 10 1 310781527226) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x10p0.down line104x10p46.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x11p0 : PLift (SliceCertificate entry104 grid104 11 0 48 214487552194) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x11p48 : PLift (SliceCertificate entry104 grid104 11 48 14 738320791) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x11 : PLift (LevelCertificate entry104 grid104 11 1 215225872985) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x11p0.down line104x11p48.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x12p0 : PLift (SliceCertificate entry104 grid104 12 0 50 143661140369) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x12p50 : PLift (SliceCertificate entry104 grid104 12 50 12 389233218) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x12 : PLift (LevelCertificate entry104 grid104 12 1 144050373587) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x12p0.down line104x12p50.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x13p0 : PLift (SliceCertificate entry104 grid104 13 0 52 92463677144) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x13p52 : PLift (SliceCertificate entry104 grid104 13 52 9 94617809) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x13 : PLift (LevelCertificate entry104 grid104 13 1 92558294953) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x13p0.down line104x13p52.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x14p0 : PLift (SliceCertificate entry104 grid104 14 0 54 55147282782) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x14p54 : PLift (SliceCertificate entry104 grid104 14 54 7 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x14 : PLift (LevelCertificate entry104 grid104 14 1 55147282782) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x14p0.down line104x14p54.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x15p0 : PLift (SliceCertificate entry104 grid104 15 0 57 31711936384) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x15p57 : PLift (SliceCertificate entry104 grid104 15 57 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x15 : PLift (LevelCertificate entry104 grid104 15 1 31711936384) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x15p0.down line104x15p57.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x16p0 : PLift (SliceCertificate entry104 grid104 16 0 59 17544485549) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x16p59 : PLift (SliceCertificate entry104 grid104 16 59 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x16 : PLift (LevelCertificate entry104 grid104 16 1 17544485549) := ⟨
  SliceCertificate.finish (SliceCertificate.join line104x16p0.down line104x16p59.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x17 : PLift (LevelCertificate entry104 grid104 17 1 9430541117) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x18 : PLift (LevelCertificate entry104 grid104 18 1 5635481924) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x19 : PLift (LevelCertificate entry104 grid104 19 1 2363883572) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x20 : PLift (LevelCertificate entry104 grid104 20 1 842645555) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x21 : PLift (LevelCertificate entry104 grid104 21 1 269014646) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x22 : PLift (LevelCertificate entry104 grid104 22 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x23 : PLift (LevelCertificate entry104 grid104 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x24 : PLift (LevelCertificate entry104 grid104 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x25 : PLift (LevelCertificate entry104 grid104 25 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x27 : PLift (LevelCertificate entry104 grid104 27 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line104x30 : PLift (LevelCertificate entry104 grid104 30 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid104 : Paid ⟨1,57,58,225,3952017797754,33208,334⟩ 15184286587438 :=
  LevelCertificate.finish (r := entry104) (m := grid104) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line104x0.down (LevelCertificate.join line104x1.down line104x2.down)) (LevelCertificate.join (LevelCertificate.join line104x3.down line104x4.down) (LevelCertificate.join line104x5.down line104x6.down))) (LevelCertificate.join (LevelCertificate.join line104x7.down (LevelCertificate.join line104x8.down line104x9.down)) (LevelCertificate.join (LevelCertificate.join line104x10.down line104x11.down) (LevelCertificate.join line104x12.down line104x13.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line104x14.down (LevelCertificate.join line104x15.down line104x16.down)) (LevelCertificate.join (LevelCertificate.join line104x17.down line104x18.down) (LevelCertificate.join line104x19.down line104x20.down))) (LevelCertificate.join (LevelCertificate.join line104x21.down (LevelCertificate.join line104x22.down line104x23.down)) (LevelCertificate.join (LevelCertificate.join line104x24.down line104x25.down) (LevelCertificate.join line104x27.down line104x30.down))))) (by decide) (by decide)

private def entry47 : Row := ⟨3,67,68,225,533589716884,32979,344⟩
private def grid47 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line47x0 : PLift (LevelCertificate entry47 grid47 0 4 1098521121621) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line47x4 : PLift (LevelCertificate entry47 grid47 4 5 1212478576082) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line47x9 : PLift (LevelCertificate entry47 grid47 9 5 564958758351) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line47x14 : PLift (LevelCertificate entry47 grid47 14 5 105883576876) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line47x19 : PLift (LevelCertificate entry47 grid47 19 8 5545505666) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line47x27 : PLift (LevelCertificate entry47 grid47 27 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid47 : Paid ⟨3,67,68,225,533589716884,32979,344⟩ 2987387538596 :=
  LevelCertificate.finish (r := entry47) (m := grid47) (LevelCertificate.join (LevelCertificate.join line47x0.down (LevelCertificate.join line47x4.down line47x9.down)) (LevelCertificate.join line47x14.down (LevelCertificate.join line47x19.down line47x27.down))) (by decide) (by decide)

private def entry34 : Row := ⟨3,54,55,225,482897384189,32737,344⟩
private def grid34 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line34x0 : PLift (LevelCertificate entry34 grid34 0 5 1970689821056) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line34x5 : PLift (LevelCertificate entry34 grid34 5 5 895667201883) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line34x10 : PLift (LevelCertificate entry34 grid34 10 6 141613941149) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line34x16 : PLift (LevelCertificate entry34 grid34 16 9 2638894103) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid34 : Paid ⟨3,54,55,225,482897384189,32737,344⟩ 3010609858191 :=
  LevelCertificate.finish (r := entry34) (m := grid34) (LevelCertificate.join (LevelCertificate.join line34x0.down line34x5.down) (LevelCertificate.join line34x10.down line34x16.down)) (by decide) (by decide)

private def entry2 : Row := ⟨3,31,33,378,335248,32915,1000⟩
private def grid2 : Mesh := ⟨6,54,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line2x0 : PLift (LevelCertificate entry2 grid2 0 6 31298604) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid2 : Paid ⟨3,31,33,378,335248,32915,1000⟩ 31298604 :=
  LevelCertificate.finish (r := entry2) (m := grid2) line2x0.down (by decide) (by decide)

private def entry80 : Row := ⟨0,63,64,225,6940519737311,33030,334⟩
private def grid80 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line80x0 : PLift (LevelCertificate entry80 grid80 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid80 : Paid ⟨0,63,64,225,6940519737311,33030,334⟩ 0 :=
  LevelCertificate.finish (r := entry80) (m := grid80) line80x0.down (by decide) (by decide)

private def entry58 : Row := ⟨0,38,39,210,317442101945,35854,330⟩
private def grid58 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line58x0 : PLift (LevelCertificate entry58 grid58 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid58 : Paid ⟨0,38,39,210,317442101945,35854,330⟩ 0 :=
  LevelCertificate.finish (r := entry58) (m := grid58) line58x0.down (by decide) (by decide)

private def entry69 : Row := ⟨0,52,53,225,3471385682069,33248,334⟩
private def grid69 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line69x0 : PLift (LevelCertificate entry69 grid69 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid69 : Paid ⟨0,52,53,225,3471385682069,33248,334⟩ 0 :=
  LevelCertificate.finish (r := entry69) (m := grid69) line69x0.down (by decide) (by decide)

end Tri.Price.Checked
