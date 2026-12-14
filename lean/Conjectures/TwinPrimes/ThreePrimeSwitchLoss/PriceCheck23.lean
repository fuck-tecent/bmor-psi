import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry98 : Row := ⟨1,51,52,225,2064516974166,33597,333⟩
private def grid98 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x0p0 : PLift (SliceCertificate entry98 grid98 0 0 60 1499093676523) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x0p60 : PLift (SliceCertificate entry98 grid98 0 60 20 96775299451) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x0 : PLift (LevelCertificate entry98 grid98 0 1 1595868975974) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x0p0.down line98x0p60.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x1p0 : PLift (SliceCertificate entry98 grid98 1 0 61 1449082227259) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x1p61 : PLift (SliceCertificate entry98 grid98 1 61 19 74853590797) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x1 : PLift (LevelCertificate entry98 grid98 1 1 1523935818056) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x1p0.down line98x1p61.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x2p0 : PLift (SliceCertificate entry98 grid98 2 0 62 1306662643578) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x2p62 : PLift (SliceCertificate entry98 grid98 2 62 17 47298919095) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x2 : PLift (LevelCertificate entry98 grid98 2 1 1353961562673) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x2p0.down line98x2p62.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x3p0 : PLift (SliceCertificate entry98 grid98 3 0 63 1114088058103) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x3p63 : PLift (SliceCertificate entry98 grid98 3 63 16 30577057819) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x3 : PLift (LevelCertificate entry98 grid98 3 1 1144665115922) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x3p0.down line98x3p63.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x4p0 : PLift (SliceCertificate entry98 grid98 4 0 63 902270042500) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x4p63 : PLift (SliceCertificate entry98 grid98 4 63 16 22866582693) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x4 : PLift (LevelCertificate entry98 grid98 4 1 925136625193) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x4p0.down line98x4p63.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x5p0 : PLift (SliceCertificate entry98 grid98 5 0 64 711804439095) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x5p64 : PLift (SliceCertificate entry98 grid98 5 64 15 13406829324) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x5 : PLift (LevelCertificate entry98 grid98 5 1 725211268419) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x5p0.down line98x5p64.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x6p0 : PLift (SliceCertificate entry98 grid98 6 0 66 545359129938) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x6p66 : PLift (SliceCertificate entry98 grid98 6 66 12 3035021827) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x6 : PLift (LevelCertificate entry98 grid98 6 1 548394151765) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x6p0.down line98x6p66.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x7p0 : PLift (SliceCertificate entry98 grid98 7 0 69 395825191145) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x7p69 : PLift (SliceCertificate entry98 grid98 7 69 9 146142962) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x7 : PLift (LevelCertificate entry98 grid98 7 1 395971334107) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x7p0.down line98x7p69.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x8p0 : PLift (SliceCertificate entry98 grid98 8 0 71 274777677022) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x8p71 : PLift (SliceCertificate entry98 grid98 8 71 7 119316372) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x8 : PLift (LevelCertificate entry98 grid98 8 1 274896993394) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x8p0.down line98x8p71.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x9p0 : PLift (SliceCertificate entry98 grid98 9 0 74 183352615729) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x9p74 : PLift (SliceCertificate entry98 grid98 9 74 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x9 : PLift (LevelCertificate entry98 grid98 9 1 183352615729) := ⟨
  SliceCertificate.finish (SliceCertificate.join line98x9p0.down line98x9p74.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x10 : PLift (LevelCertificate entry98 grid98 10 1 120292095443) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x11 : PLift (LevelCertificate entry98 grid98 11 1 78113546797) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x12 : PLift (LevelCertificate entry98 grid98 12 1 51584240944) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x13 : PLift (LevelCertificate entry98 grid98 13 1 33338579764) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x14 : PLift (LevelCertificate entry98 grid98 14 1 20021510731) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x15 : PLift (LevelCertificate entry98 grid98 15 1 9773810472) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x16 : PLift (LevelCertificate entry98 grid98 16 1 3610518515) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x17 : PLift (LevelCertificate entry98 grid98 17 1 1189261258) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x18 : PLift (LevelCertificate entry98 grid98 18 1 762849171) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x19 : PLift (LevelCertificate entry98 grid98 19 1 437048858) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x20 : PLift (LevelCertificate entry98 grid98 20 2 130562850) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x22 : PLift (LevelCertificate entry98 grid98 22 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line98x25 : PLift (LevelCertificate entry98 grid98 25 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid98 : Paid ⟨1,51,52,225,2064516974166,33597,333⟩ 8990648486035 :=
  LevelCertificate.finish (r := entry98) (m := grid98) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line98x0.down line98x1.down) (LevelCertificate.join line98x2.down (LevelCertificate.join line98x3.down line98x4.down))) (LevelCertificate.join (LevelCertificate.join line98x5.down (LevelCertificate.join line98x6.down line98x7.down)) (LevelCertificate.join line98x8.down (LevelCertificate.join line98x9.down line98x10.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line98x11.down (LevelCertificate.join line98x12.down line98x13.down)) (LevelCertificate.join line98x14.down (LevelCertificate.join line98x15.down line98x16.down))) (LevelCertificate.join (LevelCertificate.join line98x17.down (LevelCertificate.join line98x18.down line98x19.down)) (LevelCertificate.join line98x20.down (LevelCertificate.join line98x22.down line98x25.down))))) (by decide) (by decide)

private def entry157 : Row := ⟨2,73,74,225,1012823779466,32766,334⟩
private def grid157 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x0 : PLift (LevelCertificate entry157 grid157 0 1 564230065055) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x1 : PLift (LevelCertificate entry157 grid157 1 1 570800963572) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x2 : PLift (LevelCertificate entry157 grid157 2 1 529072205714) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x3 : PLift (LevelCertificate entry157 grid157 3 1 453833723790) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x4 : PLift (LevelCertificate entry157 grid157 4 1 356560048621) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x5 : PLift (LevelCertificate entry157 grid157 5 1 253399364979) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x6 : PLift (LevelCertificate entry157 grid157 6 1 160007271302) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x7 : PLift (LevelCertificate entry157 grid157 7 1 87088058031) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x8 : PLift (LevelCertificate entry157 grid157 8 1 41072888892) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x9 : PLift (LevelCertificate entry157 grid157 9 1 16943540928) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x10 : PLift (LevelCertificate entry157 grid157 10 1 6310023256) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x11 : PLift (LevelCertificate entry157 grid157 11 1 1959539830) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x12 : PLift (LevelCertificate entry157 grid157 12 2 175854083) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x14 : PLift (LevelCertificate entry157 grid157 14 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x16 : PLift (LevelCertificate entry157 grid157 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x18 : PLift (LevelCertificate entry157 grid157 18 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line157x22 : PLift (LevelCertificate entry157 grid157 22 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid157 : Paid ⟨2,73,74,225,1012823779466,32766,334⟩ 3041453548053 :=
  LevelCertificate.finish (r := entry157) (m := grid157) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line157x0.down line157x1.down) (LevelCertificate.join line157x2.down line157x3.down)) (LevelCertificate.join (LevelCertificate.join line157x4.down line157x5.down) (LevelCertificate.join line157x6.down line157x7.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line157x8.down line157x9.down) (LevelCertificate.join line157x10.down line157x11.down)) (LevelCertificate.join (LevelCertificate.join line157x12.down line157x14.down) (LevelCertificate.join line157x16.down (LevelCertificate.join line157x18.down line157x22.down))))) (by decide) (by decide)

private def entry17 : Row := ⟨3,61,63,378,247626943713,34981,343⟩
private def grid17 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line17x0 : PLift (LevelCertificate entry17 grid17 0 4 1341297492083) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line17x4 : PLift (LevelCertificate entry17 grid17 4 4 846296786030) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line17x8 : PLift (LevelCertificate entry17 grid17 8 5 215967236925) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line17x13 : PLift (LevelCertificate entry17 grid17 13 9 6834914040) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line17x22 : PLift (LevelCertificate entry17 grid17 22 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid17 : Paid ⟨3,61,63,378,247626943713,34981,343⟩ 2410396429078 :=
  LevelCertificate.finish (r := entry17) (m := grid17) (LevelCertificate.join (LevelCertificate.join line17x0.down line17x4.down) (LevelCertificate.join line17x8.down (LevelCertificate.join line17x13.down line17x22.down))) (by decide) (by decide)

private def entry43 : Row := ⟨3,63,64,225,481577567273,32844,344⟩
private def grid43 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line43x0 : PLift (LevelCertificate entry43 grid43 0 6 1959268660262) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line43x6 : PLift (LevelCertificate entry43 grid43 6 6 738133966891) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line43x12 : PLift (LevelCertificate entry43 grid43 12 8 59546416374) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line43x20 : PLift (LevelCertificate entry43 grid43 20 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid43 : Paid ⟨3,63,64,225,481577567273,32844,344⟩ 2756949043527 :=
  LevelCertificate.finish (r := entry43) (m := grid43) (LevelCertificate.join (LevelCertificate.join line43x0.down line43x6.down) (LevelCertificate.join line43x12.down line43x20.down)) (by decide) (by decide)

end Tri.Price.Checked
