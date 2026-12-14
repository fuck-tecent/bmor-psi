import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry115 : Row := ⟨1,68,69,225,7646475137898,33025,334⟩
private def grid115 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x0p0 : PLift (SliceCertificate entry115 grid115 0 0 16 721278154710) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x0p16 : PLift (SliceCertificate entry115 grid115 0 16 28 2162145145872) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x0p44 : PLift (SliceCertificate entry115 grid115 0 44 35 1124439149010) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x0p79 : PLift (SliceCertificate entry115 grid115 0 79 1 1129931209) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x0 : PLift (LevelCertificate entry115 grid115 0 1 4008992380801) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line115x0p0.down line115x0p16.down) (SliceCertificate.join line115x0p44.down line115x0p79.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x1p0 : PLift (SliceCertificate entry115 grid115 1 0 17 814043696646) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x1p17 : PLift (SliceCertificate entry115 grid115 1 17 28 2203620653314) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x1p45 : PLift (SliceCertificate entry115 grid115 1 45 35 994919482898) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x1 : PLift (LevelCertificate entry115 grid115 1 1 4012583832858) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x1p0.down (SliceCertificate.join line115x1p17.down line115x1p45.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x2p0 : PLift (SliceCertificate entry115 grid115 2 0 17 805596360281) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x2p17 : PLift (SliceCertificate entry115 grid115 2 17 28 2119588897395) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x2p45 : PLift (SliceCertificate entry115 grid115 2 45 34 813672676945) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x2 : PLift (LevelCertificate entry115 grid115 2 1 3738857934621) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x2p0.down (SliceCertificate.join line115x2p17.down line115x2p45.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x3p0 : PLift (SliceCertificate entry115 grid115 3 0 18 797227303253) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x3p18 : PLift (SliceCertificate entry115 grid115 3 18 29 1938725464336) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x3p47 : PLift (SliceCertificate entry115 grid115 3 47 32 563488034969) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x3 : PLift (LevelCertificate entry115 grid115 3 1 3299440802558) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x3p0.down (SliceCertificate.join line115x3p18.down line115x3p47.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x4p0 : PLift (SliceCertificate entry115 grid115 4 0 19 749095170868) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x4p19 : PLift (SliceCertificate entry115 grid115 4 19 29 1642697823884) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x4p48 : PLift (SliceCertificate entry115 grid115 4 48 31 378815973714) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x4 : PLift (LevelCertificate entry115 grid115 4 1 2770608968466) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x4p0.down (SliceCertificate.join line115x4p19.down line115x4p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x5p0 : PLift (SliceCertificate entry115 grid115 5 0 19 626369976052) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x5p19 : PLift (SliceCertificate entry115 grid115 5 19 29 1354625957006) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x5p48 : PLift (SliceCertificate entry115 grid115 5 48 31 253508145996) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x5 : PLift (LevelCertificate entry115 grid115 5 1 2234504079054) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x5p0.down (SliceCertificate.join line115x5p19.down line115x5p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x6p0 : PLift (SliceCertificate entry115 grid115 6 0 21 625638822896) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x6p21 : PLift (SliceCertificate entry115 grid115 6 21 30 989286451805) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x6p51 : PLift (SliceCertificate entry115 grid115 6 51 27 123851721310) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x6 : PLift (LevelCertificate entry115 grid115 6 1 1738776996011) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x6p0.down (SliceCertificate.join line115x6p21.down line115x6p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x7p0 : PLift (SliceCertificate entry115 grid115 7 0 22 553355180741) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x7p22 : PLift (SliceCertificate entry115 grid115 7 22 30 692183596625) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x7p52 : PLift (SliceCertificate entry115 grid115 7 52 26 68778437849) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x7 : PLift (LevelCertificate entry115 grid115 7 1 1314317215215) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x7p0.down (SliceCertificate.join line115x7p22.down line115x7p52.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x8p0 : PLift (SliceCertificate entry115 grid115 8 0 23 483362426001) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x8p23 : PLift (SliceCertificate entry115 grid115 8 23 31 448448529606) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x8p54 : PLift (SliceCertificate entry115 grid115 8 54 24 35884317486) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x8 : PLift (LevelCertificate entry115 grid115 8 1 967695273093) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x8p0.down (SliceCertificate.join line115x8p23.down line115x8p54.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x9p0 : PLift (SliceCertificate entry115 grid115 9 0 25 438483422394) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x9p25 : PLift (SliceCertificate entry115 grid115 9 25 32 239418530423) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x9p57 : PLift (SliceCertificate entry115 grid115 9 57 20 19104997227) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x9 : PLift (LevelCertificate entry115 grid115 9 1 697006950044) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x9p0.down (SliceCertificate.join line115x9p25.down line115x9p57.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x10p0 : PLift (SliceCertificate entry115 grid115 10 0 26 349753689788) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x10p26 : PLift (SliceCertificate entry115 grid115 10 26 32 135495168000) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x10p58 : PLift (SliceCertificate entry115 grid115 10 58 19 9948300381) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x10 : PLift (LevelCertificate entry115 grid115 10 1 495197158169) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x10p0.down (SliceCertificate.join line115x10p26.down line115x10p58.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x11p0 : PLift (SliceCertificate entry115 grid115 11 0 27 275245769120) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x11p27 : PLift (SliceCertificate entry115 grid115 11 27 33 67761359748) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x11p60 : PLift (SliceCertificate entry115 grid115 11 60 16 4554082499) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x11 : PLift (LevelCertificate entry115 grid115 11 1 347561211367) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x11p0.down (SliceCertificate.join line115x11p27.down line115x11p60.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x12p0 : PLift (SliceCertificate entry115 grid115 12 0 27 199759039024) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x12p27 : PLift (SliceCertificate entry115 grid115 12 27 33 36385682985) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x12p60 : PLift (SliceCertificate entry115 grid115 12 60 16 2269357935) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x12 : PLift (LevelCertificate entry115 grid115 12 1 238414079944) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x12p0.down (SliceCertificate.join line115x12p27.down line115x12p60.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x13p0 : PLift (SliceCertificate entry115 grid115 13 0 27 137931750291) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x13p27 : PLift (SliceCertificate entry115 grid115 13 27 34 18661964332) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x13p61 : PLift (SliceCertificate entry115 grid115 13 61 14 999780859) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x13 : PLift (LevelCertificate entry115 grid115 13 1 157593495482) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x13p0.down (SliceCertificate.join line115x13p27.down line115x13p61.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x14p0 : PLift (SliceCertificate entry115 grid115 14 0 27 87530534022) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x14p27 : PLift (SliceCertificate entry115 grid115 14 27 34 9620016973) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x14p61 : PLift (SliceCertificate entry115 grid115 14 61 14 429053137) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x14 : PLift (LevelCertificate entry115 grid115 14 1 97579604132) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x14p0.down (SliceCertificate.join line115x14p27.down line115x14p61.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x15p0 : PLift (SliceCertificate entry115 grid115 15 0 28 51578207865) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x15p28 : PLift (SliceCertificate entry115 grid115 15 28 35 4032602582) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x15p63 : PLift (SliceCertificate entry115 grid115 15 63 11 170286280) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x15 : PLift (LevelCertificate entry115 grid115 15 1 55781096727) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x15p0.down (SliceCertificate.join line115x15p28.down line115x15p63.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x16p0 : PLift (SliceCertificate entry115 grid115 16 0 28 27663268544) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x16p28 : PLift (SliceCertificate entry115 grid115 16 28 35 3039834059) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x16p63 : PLift (SliceCertificate entry115 grid115 16 63 10 41274621) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x16 : PLift (LevelCertificate entry115 grid115 16 1 30744377224) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x16p0.down (SliceCertificate.join line115x16p28.down line115x16p63.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x17p0 : PLift (SliceCertificate entry115 grid115 17 0 28 13262387569) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x17p28 : PLift (SliceCertificate entry115 grid115 17 28 36 378827376) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x17p64 : PLift (SliceCertificate entry115 grid115 17 64 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x17 : PLift (LevelCertificate entry115 grid115 17 1 13641214945) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x17p0.down (SliceCertificate.join line115x17p28.down line115x17p64.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x18p0 : PLift (SliceCertificate entry115 grid115 18 0 29 7970854023) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x18p29 : PLift (SliceCertificate entry115 grid115 18 29 34 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x18 : PLift (LevelCertificate entry115 grid115 18 1 7970854023) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x18p0.down line115x18p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x19p0 : PLift (SliceCertificate entry115 grid115 19 0 29 3835772242) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x19p29 : PLift (SliceCertificate entry115 grid115 19 29 29 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x19 : PLift (LevelCertificate entry115 grid115 19 1 3835772242) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x19p0.down line115x19p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x20p0 : PLift (SliceCertificate entry115 grid115 20 0 30 900375270) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x20p30 : PLift (SliceCertificate entry115 grid115 20 30 23 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x20 : PLift (LevelCertificate entry115 grid115 20 1 900375270) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x20p0.down line115x20p30.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x21p0 : PLift (SliceCertificate entry115 grid115 21 0 30 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x21p30 : PLift (SliceCertificate entry115 grid115 21 30 17 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x21 : PLift (LevelCertificate entry115 grid115 21 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x21p0.down line115x21p30.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x22p0 : PLift (SliceCertificate entry115 grid115 22 0 30 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x22p30 : PLift (SliceCertificate entry115 grid115 22 30 11 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x22 : PLift (LevelCertificate entry115 grid115 22 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x22p0.down line115x22p30.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x23p0 : PLift (SliceCertificate entry115 grid115 23 0 31 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x23p31 : PLift (SliceCertificate entry115 grid115 23 31 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x23 : PLift (LevelCertificate entry115 grid115 23 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line115x23p0.down line115x23p31.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x24 : PLift (LevelCertificate entry115 grid115 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x25 : PLift (LevelCertificate entry115 grid115 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line115x26 : PLift (LevelCertificate entry115 grid115 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid115 : Paid ⟨1,68,69,225,7646475137898,33025,334⟩ 26232003672246 :=
  LevelCertificate.finish (r := entry115) (m := grid115) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line115x0.down (LevelCertificate.join line115x1.down line115x2.down)) (LevelCertificate.join line115x3.down (LevelCertificate.join line115x4.down line115x5.down))) (LevelCertificate.join (LevelCertificate.join line115x6.down (LevelCertificate.join line115x7.down line115x8.down)) (LevelCertificate.join (LevelCertificate.join line115x9.down line115x10.down) (LevelCertificate.join line115x11.down line115x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line115x13.down (LevelCertificate.join line115x14.down line115x15.down)) (LevelCertificate.join (LevelCertificate.join line115x16.down line115x17.down) (LevelCertificate.join line115x18.down line115x19.down))) (LevelCertificate.join (LevelCertificate.join line115x20.down (LevelCertificate.join line115x21.down line115x22.down)) (LevelCertificate.join (LevelCertificate.join line115x23.down line115x24.down) (LevelCertificate.join line115x25.down line115x26.down))))) (by decide) (by decide)

end Tri.Price.Checked
