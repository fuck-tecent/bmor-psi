import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry120 : Row := ⟨1,73,74,225,9526839340674,32993,334⟩
private def grid120 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x0p0 : PLift (SliceCertificate entry120 grid120 0 0 17 614808560424) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x0p17 : PLift (SliceCertificate entry120 grid120 0 17 23 2116759561175) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x0p40 : PLift (SliceCertificate entry120 grid120 0 40 27 1535532719188) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x0p67 : PLift (SliceCertificate entry120 grid120 0 67 13 203199570507) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x0 : PLift (LevelCertificate entry120 grid120 0 1 4470300411294) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x0p0.down line120x0p17.down) (SliceCertificate.join line120x0p40.down line120x0p67.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x1p0 : PLift (SliceCertificate entry120 grid120 1 0 18 709250285773) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x1p18 : PLift (SliceCertificate entry120 grid120 1 18 23 2211542127819) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x1p41 : PLift (SliceCertificate entry120 grid120 1 41 28 1450925271241) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x1p69 : PLift (SliceCertificate entry120 grid120 1 69 11 146019972138) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x1 : PLift (LevelCertificate entry120 grid120 1 1 4517737656971) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x1p0.down line120x1p18.down) (SliceCertificate.join line120x1p41.down line120x1p69.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x2p0 : PLift (SliceCertificate entry120 grid120 2 0 18 707325401600) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x2p18 : PLift (SliceCertificate entry120 grid120 2 18 23 2184859284466) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x2p41 : PLift (SliceCertificate entry120 grid120 2 41 28 1262353529789) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x2p69 : PLift (SliceCertificate entry120 grid120 2 69 10 112858837601) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x2 : PLift (LevelCertificate entry120 grid120 2 1 4267397053456) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x2p0.down line120x2p18.down) (SliceCertificate.join line120x2p41.down line120x2p69.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x3p0 : PLift (SliceCertificate entry120 grid120 3 0 19 726790680044) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x3p19 : PLift (SliceCertificate entry120 grid120 3 19 23 2032189910954) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x3p42 : PLift (SliceCertificate entry120 grid120 3 42 28 981559351151) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x3p70 : PLift (SliceCertificate entry120 grid120 3 70 9 78227180628) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x3 : PLift (LevelCertificate entry120 grid120 3 1 3818767122777) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x3p0.down line120x3p19.down) (SliceCertificate.join line120x3p42.down line120x3p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x4p0 : PLift (SliceCertificate entry120 grid120 4 0 19 648219286617) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x4p19 : PLift (SliceCertificate entry120 grid120 4 19 23 1806688031411) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x4p42 : PLift (SliceCertificate entry120 grid120 4 42 28 745230630350) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x4p70 : PLift (SliceCertificate entry120 grid120 4 70 9 61718342993) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x4 : PLift (LevelCertificate entry120 grid120 4 1 3261856291371) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x4p0.down line120x4p19.down) (SliceCertificate.join line120x4p42.down line120x4p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x5p0 : PLift (SliceCertificate entry120 grid120 5 0 21 669178602074) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x5p21 : PLift (SliceCertificate entry120 grid120 5 21 24 1544348894064) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x5p45 : PLift (SliceCertificate entry120 grid120 5 45 29 437028262433) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x5p74 : PLift (SliceCertificate entry120 grid120 5 74 5 16327305792) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x5 : PLift (LevelCertificate entry120 grid120 5 1 2666883064363) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x5p0.down line120x5p21.down) (SliceCertificate.join line120x5p45.down line120x5p74.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x6p0 : PLift (SliceCertificate entry120 grid120 6 0 21 562816693994) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x6p21 : PLift (SliceCertificate entry120 grid120 6 21 24 1238390525348) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x6p45 : PLift (SliceCertificate entry120 grid120 6 45 30 284507175225) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x6p75 : PLift (SliceCertificate entry120 grid120 6 75 3 5285389909) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x6 : PLift (LevelCertificate entry120 grid120 6 1 2090999784476) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x6p0.down line120x6p21.down) (SliceCertificate.join line120x6p45.down line120x6p75.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x7p0 : PLift (SliceCertificate entry120 grid120 7 0 21 448865064710) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x7p21 : PLift (SliceCertificate entry120 grid120 7 21 24 944065961374) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x7p45 : PLift (SliceCertificate entry120 grid120 7 45 30 182095008831) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x7p75 : PLift (SliceCertificate entry120 grid120 7 75 3 4053312607) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x7 : PLift (LevelCertificate entry120 grid120 7 1 1579079347522) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x7p0.down line120x7p21.down) (SliceCertificate.join line120x7p45.down line120x7p75.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x8p0 : PLift (SliceCertificate entry120 grid120 8 0 21 348529215542) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x8p21 : PLift (SliceCertificate entry120 grid120 8 21 24 681882351511) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x8p45 : PLift (SliceCertificate entry120 grid120 8 45 30 112245206387) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x8p75 : PLift (SliceCertificate entry120 grid120 8 75 3 2895313563) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x8 : PLift (LevelCertificate entry120 grid120 8 1 1145552087003) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line120x8p0.down line120x8p21.down) (SliceCertificate.join line120x8p45.down line120x8p75.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x9p0 : PLift (SliceCertificate entry120 grid120 9 0 21 275117452251) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x9p21 : PLift (SliceCertificate entry120 grid120 9 21 25 469428555745) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x9p46 : PLift (SliceCertificate entry120 grid120 9 46 31 63260148432) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x9 : PLift (LevelCertificate entry120 grid120 9 1 807806156428) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x9p0.down (SliceCertificate.join line120x9p21.down line120x9p46.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x10p0 : PLift (SliceCertificate entry120 grid120 10 0 21 205883614722) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x10p21 : PLift (SliceCertificate entry120 grid120 10 21 25 305147863887) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x10p46 : PLift (SliceCertificate entry120 grid120 10 46 31 38484040077) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x10 : PLift (LevelCertificate entry120 grid120 10 1 549515518686) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x10p0.down (SliceCertificate.join line120x10p21.down line120x10p46.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x11p0 : PLift (SliceCertificate entry120 grid120 11 0 22 170214277489) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x11p22 : PLift (SliceCertificate entry120 grid120 11 22 25 164819290374) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x11p47 : PLift (SliceCertificate entry120 grid120 11 47 29 22605297453) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x11 : PLift (LevelCertificate entry120 grid120 11 1 357638865316) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x11p0.down (SliceCertificate.join line120x11p22.down line120x11p47.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x12p0 : PLift (SliceCertificate entry120 grid120 12 0 22 117448860809) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x12p22 : PLift (SliceCertificate entry120 grid120 12 22 26 92152737231) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x12p48 : PLift (SliceCertificate entry120 grid120 12 48 28 12939519969) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x12 : PLift (LevelCertificate entry120 grid120 12 1 222541118009) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x12p0.down (SliceCertificate.join line120x12p22.down line120x12p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x13p0 : PLift (SliceCertificate entry120 grid120 13 0 22 78858395341) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x13p22 : PLift (SliceCertificate entry120 grid120 13 22 26 45032789468) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x13p48 : PLift (SliceCertificate entry120 grid120 13 48 27 6711727545) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x13 : PLift (LevelCertificate entry120 grid120 13 1 130602912354) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x13p0.down (SliceCertificate.join line120x13p22.down line120x13p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x14p0 : PLift (SliceCertificate entry120 grid120 14 0 22 49254954685) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x14p22 : PLift (SliceCertificate entry120 grid120 14 22 26 20854930633) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x14p48 : PLift (SliceCertificate entry120 grid120 14 48 27 3073520081) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x14 : PLift (LevelCertificate entry120 grid120 14 1 73183405399) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x14p0.down (SliceCertificate.join line120x14p22.down line120x14p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x15p0 : PLift (SliceCertificate entry120 grid120 15 0 22 29126872827) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x15p22 : PLift (SliceCertificate entry120 grid120 15 22 26 9793689041) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x15p48 : PLift (SliceCertificate entry120 grid120 15 48 26 1282433757) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x15 : PLift (LevelCertificate entry120 grid120 15 1 40202995625) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x15p0.down (SliceCertificate.join line120x15p22.down line120x15p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x16p0 : PLift (SliceCertificate entry120 grid120 16 0 23 16788403664) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x16p23 : PLift (SliceCertificate entry120 grid120 16 23 27 5601540340) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x16p50 : PLift (SliceCertificate entry120 grid120 16 50 23 649931609) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x16 : PLift (LevelCertificate entry120 grid120 16 1 23039875613) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x16p0.down (SliceCertificate.join line120x16p23.down line120x16p50.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x17p0 : PLift (SliceCertificate entry120 grid120 17 0 23 8409469242) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x17p23 : PLift (SliceCertificate entry120 grid120 17 23 28 1289305911) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x17p51 : PLift (SliceCertificate entry120 grid120 17 51 18 64718172) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x17 : PLift (LevelCertificate entry120 grid120 17 1 9763493325) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x17p0.down (SliceCertificate.join line120x17p23.down line120x17p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x18p0 : PLift (SliceCertificate entry120 grid120 18 0 23 3353207986) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x18p23 : PLift (SliceCertificate entry120 grid120 18 23 28 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x18p51 : PLift (SliceCertificate entry120 grid120 18 51 12 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x18 : PLift (LevelCertificate entry120 grid120 18 1 3353207986) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x18p0.down (SliceCertificate.join line120x18p23.down line120x18p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x19p0 : PLift (SliceCertificate entry120 grid120 19 0 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x19p24 : PLift (SliceCertificate entry120 grid120 19 24 29 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x19p53 : PLift (SliceCertificate entry120 grid120 19 53 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x19 : PLift (LevelCertificate entry120 grid120 19 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x19p0.down (SliceCertificate.join line120x19p24.down line120x19p53.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x20p0 : PLift (SliceCertificate entry120 grid120 20 0 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x20p24 : PLift (SliceCertificate entry120 grid120 20 24 29 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x20 : PLift (LevelCertificate entry120 grid120 20 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x20p0.down line120x20p24.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x21p0 : PLift (SliceCertificate entry120 grid120 21 0 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x21p24 : PLift (SliceCertificate entry120 grid120 21 24 23 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x21 : PLift (LevelCertificate entry120 grid120 21 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x21p0.down line120x21p24.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x22p0 : PLift (SliceCertificate entry120 grid120 22 0 25 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x22p25 : PLift (SliceCertificate entry120 grid120 22 25 16 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x22 : PLift (LevelCertificate entry120 grid120 22 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x22p0.down line120x22p25.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x23p0 : PLift (SliceCertificate entry120 grid120 23 0 25 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x23p25 : PLift (SliceCertificate entry120 grid120 23 25 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x23 : PLift (LevelCertificate entry120 grid120 23 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x23p0.down line120x23p25.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x24p0 : PLift (SliceCertificate entry120 grid120 24 0 26 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x24p26 : PLift (SliceCertificate entry120 grid120 24 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x24 : PLift (LevelCertificate entry120 grid120 24 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line120x24p0.down line120x24p26.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x25 : PLift (LevelCertificate entry120 grid120 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line120x26 : PLift (LevelCertificate entry120 grid120 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid120 : Paid ⟨1,73,74,225,9526839340674,32993,334⟩ 30036220367974 :=
  LevelCertificate.finish (r := entry120) (m := grid120) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line120x0.down (LevelCertificate.join line120x1.down line120x2.down)) (LevelCertificate.join line120x3.down (LevelCertificate.join line120x4.down line120x5.down))) (LevelCertificate.join (LevelCertificate.join line120x6.down (LevelCertificate.join line120x7.down line120x8.down)) (LevelCertificate.join (LevelCertificate.join line120x9.down line120x10.down) (LevelCertificate.join line120x11.down line120x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line120x13.down (LevelCertificate.join line120x14.down line120x15.down)) (LevelCertificate.join (LevelCertificate.join line120x16.down line120x17.down) (LevelCertificate.join line120x18.down line120x19.down))) (LevelCertificate.join (LevelCertificate.join line120x20.down (LevelCertificate.join line120x21.down line120x22.down)) (LevelCertificate.join (LevelCertificate.join line120x23.down line120x24.down) (LevelCertificate.join line120x25.down line120x26.down))))) (by decide) (by decide)

end Tri.Price.Checked
