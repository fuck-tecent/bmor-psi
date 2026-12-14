import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry99 : Row := ⟨1,52,53,225,2377639089760,33487,334⟩
private def grid99 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x0p0 : PLift (SliceCertificate entry99 grid99 0 0 48 1515985849028) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x0p48 : PLift (SliceCertificate entry99 grid99 0 48 32 277456659614) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x0 : PLift (LevelCertificate entry99 grid99 0 1 1793442508642) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x0p0.down line99x0p48.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x1p0 : PLift (SliceCertificate entry99 grid99 1 0 49 1478170236876) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x1p49 : PLift (SliceCertificate entry99 grid99 1 49 31 236455850789) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x1 : PLift (LevelCertificate entry99 grid99 1 1 1714626087665) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x1p0.down line99x1p49.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x2p0 : PLift (SliceCertificate entry99 grid99 2 0 49 1333284277800) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x2p49 : PLift (SliceCertificate entry99 grid99 2 49 30 187631727299) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x2 : PLift (LevelCertificate entry99 grid99 2 1 1520916005099) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x2p0.down line99x2p49.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x3p0 : PLift (SliceCertificate entry99 grid99 3 0 51 1151066652850) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x3p51 : PLift (SliceCertificate entry99 grid99 3 51 28 127936193904) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x3 : PLift (LevelCertificate entry99 grid99 3 1 1279002846754) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x3p0.down line99x3p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x4p0 : PLift (SliceCertificate entry99 grid99 4 0 52 933933256530) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x4p52 : PLift (SliceCertificate entry99 grid99 4 52 27 91095684825) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x4 : PLift (LevelCertificate entry99 grid99 4 1 1025028941355) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x4p0.down line99x4p52.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x5p0 : PLift (SliceCertificate entry99 grid99 5 0 53 731143353897) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x5p53 : PLift (SliceCertificate entry99 grid99 5 53 26 64753646203) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x5 : PLift (LevelCertificate entry99 grid99 5 1 795897000100) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x5p0.down line99x5p53.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x6p0 : PLift (SliceCertificate entry99 grid99 6 0 55 560114636681) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x6p55 : PLift (SliceCertificate entry99 grid99 6 55 23 37374039499) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x6 : PLift (LevelCertificate entry99 grid99 6 1 597488676180) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x6p0.down line99x6p55.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x7p0 : PLift (SliceCertificate entry99 grid99 7 0 57 408601065077) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x7p57 : PLift (SliceCertificate entry99 grid99 7 57 21 19680628605) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x7 : PLift (LevelCertificate entry99 grid99 7 1 428281693682) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x7p0.down line99x7p57.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x8p0 : PLift (SliceCertificate entry99 grid99 8 0 59 287209552180) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x8p59 : PLift (SliceCertificate entry99 grid99 8 59 19 7734073762) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x8 : PLift (LevelCertificate entry99 grid99 8 1 294943625942) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x8p0.down line99x8p59.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x9p0 : PLift (SliceCertificate entry99 grid99 9 0 61 193653717463) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x9p61 : PLift (SliceCertificate entry99 grid99 9 61 16 869766569) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x9 : PLift (LevelCertificate entry99 grid99 9 1 194523484032) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x9p0.down line99x9p61.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x10p0 : PLift (SliceCertificate entry99 grid99 10 0 63 124017831797) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x10p63 : PLift (SliceCertificate entry99 grid99 10 63 14 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x10 : PLift (LevelCertificate entry99 grid99 10 1 124017831797) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x10p0.down line99x10p63.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x11p0 : PLift (SliceCertificate entry99 grid99 11 0 65 76801053440) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x11p65 : PLift (SliceCertificate entry99 grid99 11 65 11 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x11 : PLift (LevelCertificate entry99 grid99 11 1 76801053440) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x11p0.down line99x11p65.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x12p0 : PLift (SliceCertificate entry99 grid99 12 0 69 47852977825) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x12p69 : PLift (SliceCertificate entry99 grid99 12 69 7 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x12 : PLift (LevelCertificate entry99 grid99 12 1 47852977825) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x12p0.down line99x12p69.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x13p0 : PLift (SliceCertificate entry99 grid99 13 0 71 29673347946) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x13p71 : PLift (SliceCertificate entry99 grid99 13 71 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x13 : PLift (LevelCertificate entry99 grid99 13 1 29673347946) := ⟨
  SliceCertificate.finish (SliceCertificate.join line99x13p0.down line99x13p71.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x14 : PLift (LevelCertificate entry99 grid99 14 1 17694824631) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x15 : PLift (LevelCertificate entry99 grid99 15 1 8832198202) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x16 : PLift (LevelCertificate entry99 grid99 16 1 3453809505) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x17 : PLift (LevelCertificate entry99 grid99 17 1 1059686126) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x18 : PLift (LevelCertificate entry99 grid99 18 1 605570312) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x19 : PLift (LevelCertificate entry99 grid99 19 1 292553448) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x20 : PLift (LevelCertificate entry99 grid99 20 1 49229752) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x21 : PLift (LevelCertificate entry99 grid99 21 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x23 : PLift (LevelCertificate entry99 grid99 23 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line99x26 : PLift (LevelCertificate entry99 grid99 26 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid99 : Paid ⟨1,52,53,225,2377639089760,33487,334⟩ 9954483952435 :=
  LevelCertificate.finish (r := entry99) (m := grid99) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line99x0.down (LevelCertificate.join line99x1.down line99x2.down)) (LevelCertificate.join line99x3.down (LevelCertificate.join line99x4.down line99x5.down))) (LevelCertificate.join (LevelCertificate.join line99x6.down (LevelCertificate.join line99x7.down line99x8.down)) (LevelCertificate.join line99x9.down (LevelCertificate.join line99x10.down line99x11.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line99x12.down (LevelCertificate.join line99x13.down line99x14.down)) (LevelCertificate.join line99x15.down (LevelCertificate.join line99x16.down line99x17.down))) (LevelCertificate.join (LevelCertificate.join line99x18.down (LevelCertificate.join line99x19.down line99x20.down)) (LevelCertificate.join line99x21.down (LevelCertificate.join line99x23.down line99x26.down))))) (by decide) (by decide)

private def entry158 : Row := ⟨2,74,75,225,1012553461888,32767,334⟩
private def grid158 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x0 : PLift (LevelCertificate entry158 grid158 0 1 551299049857) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x1 : PLift (LevelCertificate entry158 grid158 1 1 559510540786) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x2 : PLift (LevelCertificate entry158 grid158 2 1 519877646817) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x3 : PLift (LevelCertificate entry158 grid158 3 1 444453918867) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x4 : PLift (LevelCertificate entry158 grid158 4 1 348532522893) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x5 : PLift (LevelCertificate entry158 grid158 5 1 248146020089) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x6 : PLift (LevelCertificate entry158 grid158 6 1 155265274858) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x7 : PLift (LevelCertificate entry158 grid158 7 1 85165690633) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x8 : PLift (LevelCertificate entry158 grid158 8 1 39645086056) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x9 : PLift (LevelCertificate entry158 grid158 9 1 15703713879) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x10 : PLift (LevelCertificate entry158 grid158 10 1 5516379815) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x11 : PLift (LevelCertificate entry158 grid158 11 1 1437797800) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x12 : PLift (LevelCertificate entry158 grid158 12 2 71335742) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x14 : PLift (LevelCertificate entry158 grid158 14 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x16 : PLift (LevelCertificate entry158 grid158 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x18 : PLift (LevelCertificate entry158 grid158 18 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line158x22 : PLift (LevelCertificate entry158 grid158 22 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid158 : Paid ⟨2,74,75,225,1012553461888,32767,334⟩ 2974624978092 :=
  LevelCertificate.finish (r := entry158) (m := grid158) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line158x0.down line158x1.down) (LevelCertificate.join line158x2.down line158x3.down)) (LevelCertificate.join (LevelCertificate.join line158x4.down line158x5.down) (LevelCertificate.join line158x6.down line158x7.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line158x8.down line158x9.down) (LevelCertificate.join line158x10.down line158x11.down)) (LevelCertificate.join (LevelCertificate.join line158x12.down line158x14.down) (LevelCertificate.join line158x16.down (LevelCertificate.join line158x18.down line158x22.down))))) (by decide) (by decide)

private def entry36 : Row := ⟨3,56,57,225,477200325236,32736,344⟩
private def grid36 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line36x0 : PLift (LevelCertificate entry36 grid36 0 5 1875635683863) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line36x5 : PLift (LevelCertificate entry36 grid36 5 6 943507892514) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line36x11 : PLift (LevelCertificate entry36 grid36 11 7 90610679462) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line36x18 : PLift (LevelCertificate entry36 grid36 18 7 172154572) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid36 : Paid ⟨3,56,57,225,477200325236,32736,344⟩ 2909926410411 :=
  LevelCertificate.finish (r := entry36) (m := grid36) (LevelCertificate.join (LevelCertificate.join line36x0.down line36x5.down) (LevelCertificate.join line36x11.down line36x18.down)) (by decide) (by decide)

end Tri.Price.Checked
