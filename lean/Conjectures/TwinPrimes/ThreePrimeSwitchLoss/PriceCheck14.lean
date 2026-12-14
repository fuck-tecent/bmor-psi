import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry106 : Row := ⟨1,59,60,225,4592807362973,33152,334⟩
private def grid106 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x0p0 : PLift (SliceCertificate entry106 grid106 0 0 21 1160857483911) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x0p21 : PLift (SliceCertificate entry106 grid106 0 21 49 1724072757318) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x0p70 : PLift (SliceCertificate entry106 grid106 0 70 10 58767467349) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x0 : PLift (LevelCertificate entry106 grid106 0 1 2943697708578) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x0p0.down (SliceCertificate.join line106x0p21.down line106x0p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x1p0 : PLift (SliceCertificate entry106 grid106 1 0 21 1188725945985) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x1p21 : PLift (SliceCertificate entry106 grid106 1 21 50 1629880536152) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x1p71 : PLift (SliceCertificate entry106 grid106 1 71 9 46369903553) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x1 : PLift (LevelCertificate entry106 grid106 1 1 2864976385690) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x1p0.down (SliceCertificate.join line106x1p21.down line106x1p71.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x2p0 : PLift (SliceCertificate entry106 grid106 2 0 22 1207283333736) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x2p22 : PLift (SliceCertificate entry106 grid106 2 22 51 1366357484267) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x2p73 : PLift (SliceCertificate entry106 grid106 2 73 6 18698797788) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x2 : PLift (LevelCertificate entry106 grid106 2 1 2592339615791) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x2p0.down (SliceCertificate.join line106x2p22.down line106x2p73.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x3p0 : PLift (SliceCertificate entry106 grid106 3 0 22 1087530634874) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x3p22 : PLift (SliceCertificate entry106 grid106 3 22 51 1103024721969) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x3p73 : PLift (SliceCertificate entry106 grid106 3 73 6 14596237630) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x3 : PLift (LevelCertificate entry106 grid106 3 1 2205151594473) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x3p0.down (SliceCertificate.join line106x3p22.down line106x3p73.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x4p0 : PLift (SliceCertificate entry106 grid106 4 0 24 995074555328) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x4p24 : PLift (SliceCertificate entry106 grid106 4 24 52 783343506651) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x4p76 : PLift (SliceCertificate entry106 grid106 4 76 3 3824874958) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x4 : PLift (LevelCertificate entry106 grid106 4 1 1782242936937) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x4p0.down (SliceCertificate.join line106x4p24.down line106x4p76.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x5p0 : PLift (SliceCertificate entry106 grid106 5 0 25 830948772065) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x5p25 : PLift (SliceCertificate entry106 grid106 5 25 52 541664378129) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x5p77 : PLift (SliceCertificate entry106 grid106 5 77 2 1718671716) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x5 : PLift (LevelCertificate entry106 grid106 5 1 1374331821910) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x5p0.down (SliceCertificate.join line106x5p25.down line106x5p77.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x6p0 : PLift (SliceCertificate entry106 grid106 6 0 25 655491298056) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x6p25 : PLift (SliceCertificate entry106 grid106 6 25 53 370383495859) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x6 : PLift (LevelCertificate entry106 grid106 6 1 1025874793915) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x6p0.down line106x6p25.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x7p0 : PLift (SliceCertificate entry106 grid106 7 0 26 507945983040) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x7p26 : PLift (SliceCertificate entry106 grid106 7 26 52 236470904700) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x7 : PLift (LevelCertificate entry106 grid106 7 1 744416887740) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x7p0.down line106x7p26.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x8p0 : PLift (SliceCertificate entry106 grid106 8 0 28 386421647142) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x8p28 : PLift (SliceCertificate entry106 grid106 8 28 50 139882260530) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x8 : PLift (LevelCertificate entry106 grid106 8 1 526303907672) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x8p0.down line106x8p28.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x9p0 : PLift (SliceCertificate entry106 grid106 9 0 29 284809622339) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x9p29 : PLift (SliceCertificate entry106 grid106 9 29 48 81642279443) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x9 : PLift (LevelCertificate entry106 grid106 9 1 366451901782) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x9p0.down line106x9p29.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x10p0 : PLift (SliceCertificate entry106 grid106 10 0 31 204311266907) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x10p31 : PLift (SliceCertificate entry106 grid106 10 31 46 44591562073) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x10 : PLift (LevelCertificate entry106 grid106 10 1 248902828980) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x10p0.down line106x10p31.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x11p0 : PLift (SliceCertificate entry106 grid106 11 0 34 141291885233) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x11p34 : PLift (SliceCertificate entry106 grid106 11 34 42 22950265484) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x11 : PLift (LevelCertificate entry106 grid106 11 1 164242150717) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x11p0.down line106x11p34.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x12p0 : PLift (SliceCertificate entry106 grid106 12 0 35 90708256957) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x12p35 : PLift (SliceCertificate entry106 grid106 12 35 41 12806854659) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x12 : PLift (LevelCertificate entry106 grid106 12 1 103515111616) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x12p0.down line106x12p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x13p0 : PLift (SliceCertificate entry106 grid106 13 0 37 56219865645) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x13p37 : PLift (SliceCertificate entry106 grid106 13 37 38 6207740598) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x13 : PLift (LevelCertificate entry106 grid106 13 1 62427606243) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x13p0.down line106x13p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x14p0 : PLift (SliceCertificate entry106 grid106 14 0 41 32642053334) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x14p41 : PLift (SliceCertificate entry106 grid106 14 41 34 1659985340) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x14 : PLift (LevelCertificate entry106 grid106 14 1 34302038674) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x14p0.down line106x14p41.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x15p0 : PLift (SliceCertificate entry106 grid106 15 0 43 17305072371) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x15p43 : PLift (SliceCertificate entry106 grid106 15 43 31 170743800) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x15 : PLift (LevelCertificate entry106 grid106 15 1 17475816171) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x15p0.down line106x15p43.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x16p0 : PLift (SliceCertificate entry106 grid106 16 0 46 9383514625) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x16p46 : PLift (SliceCertificate entry106 grid106 16 46 27 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x16 : PLift (LevelCertificate entry106 grid106 16 1 9383514625) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x16p0.down line106x16p46.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x17p0 : PLift (SliceCertificate entry106 grid106 17 0 48 4046655602) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x17p48 : PLift (SliceCertificate entry106 grid106 17 48 21 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x17 : PLift (LevelCertificate entry106 grid106 17 1 4046655602) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x17p0.down line106x17p48.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x18p0 : PLift (SliceCertificate entry106 grid106 18 0 49 1737157464) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x18p49 : PLift (SliceCertificate entry106 grid106 18 49 14 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x18 : PLift (LevelCertificate entry106 grid106 18 1 1737157464) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x18p0.down line106x18p49.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x19p0 : PLift (SliceCertificate entry106 grid106 19 0 50 463885206) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x19p50 : PLift (SliceCertificate entry106 grid106 19 50 8 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x19 : PLift (LevelCertificate entry106 grid106 19 1 463885206) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x19p0.down line106x19p50.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x20p0 : PLift (SliceCertificate entry106 grid106 20 0 51 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x20p51 : PLift (SliceCertificate entry106 grid106 20 51 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x20 : PLift (LevelCertificate entry106 grid106 20 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line106x20p0.down line106x20p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x21 : PLift (LevelCertificate entry106 grid106 21 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x22 : PLift (LevelCertificate entry106 grid106 22 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x23 : PLift (LevelCertificate entry106 grid106 23 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x24 : PLift (LevelCertificate entry106 grid106 24 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line106x26 : PLift (LevelCertificate entry106 grid106 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid106 : Paid ⟨1,59,60,225,4592807362973,33152,334⟩ 17072284319786 :=
  LevelCertificate.finish (r := entry106) (m := grid106) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line106x0.down (LevelCertificate.join line106x1.down line106x2.down)) (LevelCertificate.join line106x3.down (LevelCertificate.join line106x4.down line106x5.down))) (LevelCertificate.join (LevelCertificate.join line106x6.down (LevelCertificate.join line106x7.down line106x8.down)) (LevelCertificate.join (LevelCertificate.join line106x9.down line106x10.down) (LevelCertificate.join line106x11.down line106x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line106x13.down (LevelCertificate.join line106x14.down line106x15.down)) (LevelCertificate.join line106x16.down (LevelCertificate.join line106x17.down line106x18.down))) (LevelCertificate.join (LevelCertificate.join line106x19.down (LevelCertificate.join line106x20.down line106x21.down)) (LevelCertificate.join (LevelCertificate.join line106x22.down line106x23.down) (LevelCertificate.join line106x24.down line106x26.down))))) (by decide) (by decide)

end Tri.Price.Checked
