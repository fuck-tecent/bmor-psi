import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry121 : Row := ⟨1,74,75,225,9923929537134,32989,334⟩
private def grid121 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x0p0 : PLift (SliceCertificate entry121 grid121 0 0 17 574707931249) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x0p17 : PLift (SliceCertificate entry121 grid121 0 17 22 2073653050541) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x0p39 : PLift (SliceCertificate entry121 grid121 0 39 26 1625962889727) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x0p65 : PLift (SliceCertificate entry121 grid121 0 65 15 278394655618) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x0 : PLift (LevelCertificate entry121 grid121 0 1 4552718527135) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x0p0.down line121x0p17.down) (SliceCertificate.join line121x0p39.down line121x0p65.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x1p0 : PLift (SliceCertificate entry121 grid121 1 0 18 665003227729) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x1p18 : PLift (SliceCertificate entry121 grid121 1 18 22 2175415174601) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x1p40 : PLift (SliceCertificate entry121 grid121 1 40 26 1530488515852) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x1p66 : PLift (SliceCertificate entry121 grid121 1 66 14 240430296321) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x1 : PLift (LevelCertificate entry121 grid121 1 1 4611337214503) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x1p0.down line121x1p18.down) (SliceCertificate.join line121x1p40.down line121x1p66.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x2p0 : PLift (SliceCertificate entry121 grid121 2 0 18 652620707534) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x2p18 : PLift (SliceCertificate entry121 grid121 2 18 22 2154091939946) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x2p40 : PLift (SliceCertificate entry121 grid121 2 40 27 1383697989518) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x2p67 : PLift (SliceCertificate entry121 grid121 2 67 12 165484812802) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x2 : PLift (LevelCertificate entry121 grid121 2 1 4355895449800) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x2p0.down line121x2p18.down) (SliceCertificate.join line121x2p40.down line121x2p67.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x3p0 : PLift (SliceCertificate entry121 grid121 3 0 20 733638889452) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x3p20 : PLift (SliceCertificate entry121 grid121 3 20 23 2087075795889) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x3p43 : PLift (SliceCertificate entry121 grid121 3 43 27 984478907134) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x3p70 : PLift (SliceCertificate entry121 grid121 3 70 9 81980926890) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x3 : PLift (LevelCertificate entry121 grid121 3 1 3887174519365) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x3p0.down line121x3p20.down) (SliceCertificate.join line121x3p43.down line121x3p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x4p0 : PLift (SliceCertificate entry121 grid121 4 0 20 638506804978) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x4p20 : PLift (SliceCertificate entry121 grid121 4 20 23 1853162431548) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x4p43 : PLift (SliceCertificate entry121 grid121 4 43 27 756104132422) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x4p70 : PLift (SliceCertificate entry121 grid121 4 70 9 65404082066) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x4 : PLift (LevelCertificate entry121 grid121 4 1 3313177451014) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x4p0.down line121x4p20.down) (SliceCertificate.join line121x4p43.down line121x4p70.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x5p0 : PLift (SliceCertificate entry121 grid121 5 0 20 533510341768) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x5p20 : PLift (SliceCertificate entry121 grid121 5 20 23 1576710502599) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x5p43 : PLift (SliceCertificate entry121 grid121 5 43 28 544460668646) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x5p71 : PLift (SliceCertificate entry121 grid121 5 71 8 39775864581) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x5 : PLift (LevelCertificate entry121 grid121 5 1 2694457377594) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x5p0.down line121x5p20.down) (SliceCertificate.join line121x5p43.down line121x5p71.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x6p0 : PLift (SliceCertificate entry121 grid121 6 0 20 442332927999) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x6p20 : PLift (SliceCertificate entry121 grid121 6 20 23 1288073101673) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x6p43 : PLift (SliceCertificate entry121 grid121 6 43 28 351023296830) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x6p71 : PLift (SliceCertificate entry121 grid121 6 71 7 24369967510) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x6 : PLift (LevelCertificate entry121 grid121 6 1 2105799294012) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x6p0.down line121x6p20.down) (SliceCertificate.join line121x6p43.down line121x6p71.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x7p0 : PLift (SliceCertificate entry121 grid121 7 0 20 346052217078) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x7p20 : PLift (SliceCertificate entry121 grid121 7 20 23 994136586351) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x7p43 : PLift (SliceCertificate entry121 grid121 7 43 28 223098537098) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x7p71 : PLift (SliceCertificate entry121 grid121 7 71 7 18254335404) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x7 : PLift (LevelCertificate entry121 grid121 7 1 1581541675931) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x7p0.down line121x7p20.down) (SliceCertificate.join line121x7p43.down line121x7p71.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x8p0 : PLift (SliceCertificate entry121 grid121 8 0 20 264609988533) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x8p20 : PLift (SliceCertificate entry121 grid121 8 20 23 728067544304) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x8p43 : PLift (SliceCertificate entry121 grid121 8 43 28 136790452308) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x8p71 : PLift (SliceCertificate entry121 grid121 8 71 7 13285724769) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x8 : PLift (LevelCertificate entry121 grid121 8 1 1142753709914) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x8p0.down line121x8p20.down) (SliceCertificate.join line121x8p43.down line121x8p71.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x9p0 : PLift (SliceCertificate entry121 grid121 9 0 20 205228887661) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x9p20 : PLift (SliceCertificate entry121 grid121 9 20 24 510107810786) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x9p44 : PLift (SliceCertificate entry121 grid121 9 44 29 78732687446) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x9p73 : PLift (SliceCertificate entry121 grid121 9 73 4 3337646852) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x9 : PLift (LevelCertificate entry121 grid121 9 1 797407032745) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x9p0.down line121x9p20.down) (SliceCertificate.join line121x9p44.down line121x9p73.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x10p0 : PLift (SliceCertificate entry121 grid121 10 0 21 171070097155) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x10p21 : PLift (SliceCertificate entry121 grid121 10 21 24 315558930059) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x10p45 : PLift (SliceCertificate entry121 grid121 10 45 30 47575118524) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x10p75 : PLift (SliceCertificate entry121 grid121 10 75 2 642949929) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x10 : PLift (LevelCertificate entry121 grid121 10 1 534847095667) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x10p0.down line121x10p21.down) (SliceCertificate.join line121x10p45.down line121x10p75.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x11p0 : PLift (SliceCertificate entry121 grid121 11 0 21 125318308069) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x11p21 : PLift (SliceCertificate entry121 grid121 11 21 24 187801587496) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x11p45 : PLift (SliceCertificate entry121 grid121 11 45 30 29875131847) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x11p75 : PLift (SliceCertificate entry121 grid121 11 75 1 159097972) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x11 : PLift (LevelCertificate entry121 grid121 11 1 343154125384) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x11p0.down line121x11p21.down) (SliceCertificate.join line121x11p45.down line121x11p75.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x12p0 : PLift (SliceCertificate entry121 grid121 12 0 21 84773154019) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x12p21 : PLift (SliceCertificate entry121 grid121 12 21 24 107126660042) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x12p45 : PLift (SliceCertificate entry121 grid121 12 45 30 17718778330) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x12p75 : PLift (SliceCertificate entry121 grid121 12 75 1 131312856) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x12 : PLift (LevelCertificate entry121 grid121 12 1 209749905247) := ⟨
  SliceCertificate.finish (SliceCertificate.join (SliceCertificate.join line121x12p0.down line121x12p21.down) (SliceCertificate.join line121x12p45.down line121x12p75.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x13p0 : PLift (SliceCertificate entry121 grid121 13 0 21 57038896006) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x13p21 : PLift (SliceCertificate entry121 grid121 13 21 25 54527691307) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x13p46 : PLift (SliceCertificate entry121 grid121 13 46 29 9520935323) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x13 : PLift (LevelCertificate entry121 grid121 13 1 121087522636) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x13p0.down (SliceCertificate.join line121x13p21.down line121x13p46.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x14p0 : PLift (SliceCertificate entry121 grid121 14 0 21 35085147263) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x14p21 : PLift (SliceCertificate entry121 grid121 14 21 25 26587779650) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x14p46 : PLift (SliceCertificate entry121 grid121 14 46 29 4481965761) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x14 : PLift (LevelCertificate entry121 grid121 14 1 66154892674) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x14p0.down (SliceCertificate.join line121x14p21.down line121x14p46.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x15p0 : PLift (SliceCertificate entry121 grid121 15 0 22 23936335739) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x15p22 : PLift (SliceCertificate entry121 grid121 15 22 26 9517108038) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x15p48 : PLift (SliceCertificate entry121 grid121 15 48 26 1887585279) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x15 : PLift (LevelCertificate entry121 grid121 15 1 35341029056) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x15p0.down (SliceCertificate.join line121x15p22.down line121x15p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x16p0 : PLift (SliceCertificate entry121 grid121 16 0 22 12880835472) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x16p22 : PLift (SliceCertificate entry121 grid121 16 22 26 6539777167) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x16p48 : PLift (SliceCertificate entry121 grid121 16 48 25 971045589) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x16 : PLift (LevelCertificate entry121 grid121 16 1 20391658228) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x16p0.down (SliceCertificate.join line121x16p22.down line121x16p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x17p0 : PLift (SliceCertificate entry121 grid121 17 0 22 6704704256) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x17p22 : PLift (SliceCertificate entry121 grid121 17 22 26 1774971171) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x17p48 : PLift (SliceCertificate entry121 grid121 17 48 21 157580396) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x17 : PLift (LevelCertificate entry121 grid121 17 1 8637255823) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x17p0.down (SliceCertificate.join line121x17p22.down line121x17p48.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x18p0 : PLift (SliceCertificate entry121 grid121 18 0 22 2205821347) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x18p22 : PLift (SliceCertificate entry121 grid121 18 22 27 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x18p49 : PLift (SliceCertificate entry121 grid121 18 49 14 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x18 : PLift (LevelCertificate entry121 grid121 18 1 2205821347) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x18p0.down (SliceCertificate.join line121x18p22.down line121x18p49.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x19p0 : PLift (SliceCertificate entry121 grid121 19 0 23 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x19p23 : PLift (SliceCertificate entry121 grid121 19 23 27 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x19p50 : PLift (SliceCertificate entry121 grid121 19 50 8 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x19 : PLift (LevelCertificate entry121 grid121 19 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x19p0.down (SliceCertificate.join line121x19p23.down line121x19p50.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x20p0 : PLift (SliceCertificate entry121 grid121 20 0 23 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x20p23 : PLift (SliceCertificate entry121 grid121 20 23 28 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x20p51 : PLift (SliceCertificate entry121 grid121 20 51 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x20 : PLift (LevelCertificate entry121 grid121 20 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x20p0.down (SliceCertificate.join line121x20p23.down line121x20p51.down)) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x21p0 : PLift (SliceCertificate entry121 grid121 21 0 23 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x21p23 : PLift (SliceCertificate entry121 grid121 21 23 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x21 : PLift (LevelCertificate entry121 grid121 21 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x21p0.down line121x21p23.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x22p0 : PLift (SliceCertificate entry121 grid121 22 0 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x22p24 : PLift (SliceCertificate entry121 grid121 22 24 17 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x22 : PLift (LevelCertificate entry121 grid121 22 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x22p0.down line121x22p24.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x23p0 : PLift (SliceCertificate entry121 grid121 23 0 24 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x23p24 : PLift (SliceCertificate entry121 grid121 23 24 11 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x23 : PLift (LevelCertificate entry121 grid121 23 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x23p0.down line121x23p24.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x24p0 : PLift (SliceCertificate entry121 grid121 24 0 25 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x24p25 : PLift (SliceCertificate entry121 grid121 24 25 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x24 : PLift (LevelCertificate entry121 grid121 24 1 0) := ⟨
  SliceCertificate.finish (SliceCertificate.join line121x24p0.down line121x24p25.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x25 : PLift (LevelCertificate entry121 grid121 25 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line121x26 : PLift (LevelCertificate entry121 grid121 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid121 : Paid ⟨1,74,75,225,9923929537134,32989,334⟩ 30383831558075 :=
  LevelCertificate.finish (r := entry121) (m := grid121) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line121x0.down (LevelCertificate.join line121x1.down line121x2.down)) (LevelCertificate.join line121x3.down (LevelCertificate.join line121x4.down line121x5.down))) (LevelCertificate.join (LevelCertificate.join line121x6.down (LevelCertificate.join line121x7.down line121x8.down)) (LevelCertificate.join (LevelCertificate.join line121x9.down line121x10.down) (LevelCertificate.join line121x11.down line121x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line121x13.down (LevelCertificate.join line121x14.down line121x15.down)) (LevelCertificate.join (LevelCertificate.join line121x16.down line121x17.down) (LevelCertificate.join line121x18.down line121x19.down))) (LevelCertificate.join (LevelCertificate.join line121x20.down (LevelCertificate.join line121x21.down line121x22.down)) (LevelCertificate.join (LevelCertificate.join line121x23.down line121x24.down) (LevelCertificate.join line121x25.down line121x26.down))))) (by decide) (by decide)

end Tri.Price.Checked
