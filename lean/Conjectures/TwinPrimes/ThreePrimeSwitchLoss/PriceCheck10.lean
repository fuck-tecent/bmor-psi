import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry110 : Row := ⟨1,63,64,225,5908893619512,33079,334⟩
private def grid110 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x0p0 : PLift (SliceCertificate entry110 grid110 0 0 17 905227924029) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x0p17 : PLift (SliceCertificate entry110 grid110 0 17 36 2055999349532) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x0p53 : PLift (SliceCertificate entry110 grid110 0 53 27 500072324485) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x0 : PLift (LevelCertificate entry110 grid110 0 1 3461299598046) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x0p0.down (SliceCertificate.join line110x0p17.down line110x0p53.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x1p0 : PLift (SliceCertificate entry110 grid110 1 0 18 1005630122868) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x1p18 : PLift (SliceCertificate entry110 grid110 1 18 37 2016522476523) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x1p55 : PLift (SliceCertificate entry110 grid110 1 55 25 395274128497) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x1 : PLift (LevelCertificate entry110 grid110 1 1 3417426727888) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x1p0.down (SliceCertificate.join line110x1p18.down line110x1p55.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x2p0 : PLift (SliceCertificate entry110 grid110 2 0 18 997921869457) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x2p18 : PLift (SliceCertificate entry110 grid110 2 18 37 1830398033453) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x2p55 : PLift (SliceCertificate entry110 grid110 2 55 24 305101767231) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x2 : PLift (LevelCertificate entry110 grid110 2 1 3133421670141) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x2p0.down (SliceCertificate.join line110x2p18.down line110x2p55.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x3p0 : PLift (SliceCertificate entry110 grid110 3 0 19 979458217809) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x3p19 : PLift (SliceCertificate entry110 grid110 3 19 37 1517595889659) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x3p56 : PLift (SliceCertificate entry110 grid110 3 56 23 211263962483) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x3 : PLift (LevelCertificate entry110 grid110 3 1 2708318069951) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x3p0.down (SliceCertificate.join line110x3p19.down line110x3p56.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x4p0 : PLift (SliceCertificate entry110 grid110 4 0 19 853591129015) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x4p19 : PLift (SliceCertificate entry110 grid110 4 19 38 1228269303461) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x4p57 : PLift (SliceCertificate entry110 grid110 4 57 22 133474695462) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x4 : PLift (LevelCertificate entry110 grid110 4 1 2215335127938) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x4p0.down (SliceCertificate.join line110x4p19.down line110x4p57.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x5p0 : PLift (SliceCertificate entry110 grid110 5 0 21 800932891902) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x5p21 : PLift (SliceCertificate entry110 grid110 5 21 38 856544200934) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x5p59 : PLift (SliceCertificate entry110 grid110 5 59 20 68970993613) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x5 : PLift (LevelCertificate entry110 grid110 5 1 1726448086449) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x5p0.down (SliceCertificate.join line110x5p21.down line110x5p59.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x6p0 : PLift (SliceCertificate entry110 grid110 6 0 22 670199212930) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x6p22 : PLift (SliceCertificate entry110 grid110 6 22 39 586797908979) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x6p61 : PLift (SliceCertificate entry110 grid110 6 61 17 33855006372) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x6 : PLift (LevelCertificate entry110 grid110 6 1 1290852128281) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x6p0.down (SliceCertificate.join line110x6p22.down line110x6p61.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x7p0 : PLift (SliceCertificate entry110 grid110 7 0 23 529014144112) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x7p23 : PLift (SliceCertificate entry110 grid110 7 23 40 386800769222) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x7p63 : PLift (SliceCertificate entry110 grid110 7 63 15 19941560159) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x7 : PLift (LevelCertificate entry110 grid110 7 1 935756473493) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x7p0.down (SliceCertificate.join line110x7p23.down line110x7p63.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x8p0 : PLift (SliceCertificate entry110 grid110 8 0 25 427505581214) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x8p25 : PLift (SliceCertificate entry110 grid110 8 25 41 229821549065) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x8p66 : PLift (SliceCertificate entry110 grid110 8 66 12 11120767270) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x8 : PLift (LevelCertificate entry110 grid110 8 1 668447897549) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x8p0.down (SliceCertificate.join line110x8p25.down line110x8p66.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x9p0 : PLift (SliceCertificate entry110 grid110 9 0 26 332541353295) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x9p26 : PLift (SliceCertificate entry110 grid110 9 26 42 139087964065) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x9p68 : PLift (SliceCertificate entry110 grid110 9 68 9 5697419372) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x9 : PLift (LevelCertificate entry110 grid110 9 1 477326736732) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x9p0.down (SliceCertificate.join line110x9p26.down line110x9p68.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x10p0 : PLift (SliceCertificate entry110 grid110 10 0 27 257123906225) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x10p27 : PLift (SliceCertificate entry110 grid110 10 27 42 83416478081) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x10p69 : PLift (SliceCertificate entry110 grid110 10 69 8 2734084893) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x10 : PLift (LevelCertificate entry110 grid110 10 1 343274469199) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x10p0.down (SliceCertificate.join line110x10p27.down line110x10p69.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x11p0 : PLift (SliceCertificate entry110 grid110 11 0 29 201352337084) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x11p29 : PLift (SliceCertificate entry110 grid110 11 29 44 43405494926) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x11p73 : PLift (SliceCertificate entry110 grid110 11 73 3 551613431) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x11 : PLift (LevelCertificate entry110 grid110 11 1 245309445441) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x11p0.down (SliceCertificate.join line110x11p29.down line110x11p73.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x12p0 : PLift (SliceCertificate entry110 grid110 12 0 31 149471375378) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x12p31 : PLift (SliceCertificate entry110 grid110 12 31 45 21498423648) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x12 : PLift (LevelCertificate entry110 grid110 12 1 170969799026) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x12p0.down line110x12p31.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x13p0 : PLift (SliceCertificate entry110 grid110 13 0 34 104657952497) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x13p34 : PLift (SliceCertificate entry110 grid110 13 34 41 9270822309) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x13 : PLift (LevelCertificate entry110 grid110 13 1 113928774806) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x13p0.down line110x13p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x14p0 : PLift (SliceCertificate entry110 grid110 14 0 36 66974104172) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x14p36 : PLift (SliceCertificate entry110 grid110 14 36 39 4143572809) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x14 : PLift (LevelCertificate entry110 grid110 14 1 71117676981) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x14p0.down line110x14p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x15p0 : PLift (SliceCertificate entry110 grid110 15 0 36 38209614511) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x15p36 : PLift (SliceCertificate entry110 grid110 15 36 38 1825228540) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x15 : PLift (LevelCertificate entry110 grid110 15 1 40034843051) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x15p0.down line110x15p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x16p0 : PLift (SliceCertificate entry110 grid110 16 0 36 20421138788) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x16p36 : PLift (SliceCertificate entry110 grid110 16 36 37 1297828716) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x16 : PLift (LevelCertificate entry110 grid110 16 1 21718967504) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x16p0.down line110x16p36.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x17p0 : PLift (SliceCertificate entry110 grid110 17 0 37 9749167372) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x17p37 : PLift (SliceCertificate entry110 grid110 17 37 32 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x17 : PLift (LevelCertificate entry110 grid110 17 1 9749167372) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x17p0.down line110x17p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x18p0 : PLift (SliceCertificate entry110 grid110 18 0 37 5530567856) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x18p37 : PLift (SliceCertificate entry110 grid110 18 37 26 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x18 : PLift (LevelCertificate entry110 grid110 18 1 5530567856) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x18p0.down line110x18p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x19p0 : PLift (SliceCertificate entry110 grid110 19 0 38 3208562002) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x19p38 : PLift (SliceCertificate entry110 grid110 19 38 20 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x19 : PLift (LevelCertificate entry110 grid110 19 1 3208562002) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x19p0.down line110x19p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x20p0 : PLift (SliceCertificate entry110 grid110 20 0 39 1309833108) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x20p39 : PLift (SliceCertificate entry110 grid110 20 39 14 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x20 : PLift (LevelCertificate entry110 grid110 20 1 1309833108) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x20p0.down line110x20p39.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x21p0 : PLift (SliceCertificate entry110 grid110 21 0 39 321651276) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x21p39 : PLift (SliceCertificate entry110 grid110 21 39 8 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x21 : PLift (LevelCertificate entry110 grid110 21 1 321651276) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x21p0.down line110x21p39.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x22p0 : PLift (SliceCertificate entry110 grid110 22 0 40 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x22p40 : PLift (SliceCertificate entry110 grid110 22 40 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x22 : PLift (LevelCertificate entry110 grid110 22 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line110x22p0.down line110x22p40.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x23 : PLift (LevelCertificate entry110 grid110 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x24 : PLift (LevelCertificate entry110 grid110 24 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x25 : PLift (LevelCertificate entry110 grid110 25 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line110x27 : PLift (LevelCertificate entry110 grid110 27 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid110 : Paid ⟨1,63,64,225,5908893619512,33079,334⟩ 21061106274090 :=
  LevelCertificate.finish (r := entry110) (m := grid110) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line110x0.down (LevelCertificate.join line110x1.down line110x2.down)) (LevelCertificate.join line110x3.down (LevelCertificate.join line110x4.down line110x5.down))) (LevelCertificate.join (LevelCertificate.join line110x6.down (LevelCertificate.join line110x7.down line110x8.down)) (LevelCertificate.join (LevelCertificate.join line110x9.down line110x10.down) (LevelCertificate.join line110x11.down line110x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line110x13.down (LevelCertificate.join line110x14.down line110x15.down)) (LevelCertificate.join (LevelCertificate.join line110x16.down line110x17.down) (LevelCertificate.join line110x18.down line110x19.down))) (LevelCertificate.join (LevelCertificate.join line110x20.down (LevelCertificate.join line110x21.down line110x22.down)) (LevelCertificate.join (LevelCertificate.join line110x23.down line110x24.down) (LevelCertificate.join line110x25.down line110x27.down))))) (by decide) (by decide)

end Tri.Price.Checked
