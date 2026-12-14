import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry100 : Row := ⟨1,53,54,225,2690822042559,33404,334⟩
private def grid100 : Mesh := ⟨32,384,320⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x0p0 : PLift (SliceCertificate entry100 grid100 0 0 60 1746069592401) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x0p60 : PLift (SliceCertificate entry100 grid100 0 60 4 8027674044) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x0 : PLift (LevelCertificate entry100 grid100 0 1 1754097266445) := ⟨
  SliceCertificate.finish (SliceCertificate.join line100x0p0.down line100x0p60.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x1p0 : PLift (SliceCertificate entry100 grid100 1 0 62 1701647144482) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x1p62 : PLift (SliceCertificate entry100 grid100 1 62 2 2220367040) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x1 : PLift (LevelCertificate entry100 grid100 1 1 1703867511522) := ⟨
  SliceCertificate.finish (SliceCertificate.join line100x1p0.down line100x1p62.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x2p0 : PLift (SliceCertificate entry100 grid100 2 0 62 1558143753505) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x2p62 : PLift (SliceCertificate entry100 grid100 2 62 2 2032476782) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x2 : PLift (LevelCertificate entry100 grid100 2 1 1560176230287) := ⟨
  SliceCertificate.finish (SliceCertificate.join line100x2p0.down line100x2p62.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x3p0 : PLift (SliceCertificate entry100 grid100 3 0 62 1359337841689) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x3p62 : PLift (SliceCertificate entry100 grid100 3 62 2 1483756350) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x3 : PLift (LevelCertificate entry100 grid100 3 1 1360821598039) := ⟨
  SliceCertificate.finish (SliceCertificate.join line100x3p0.down line100x3p62.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x4 : PLift (LevelCertificate entry100 grid100 4 1 1141468892493) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x5 : PLift (LevelCertificate entry100 grid100 5 1 925268326635) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x6 : PLift (LevelCertificate entry100 grid100 6 1 731395270317) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x7 : PLift (LevelCertificate entry100 grid100 7 1 561485081070) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x8 : PLift (LevelCertificate entry100 grid100 8 1 419821628811) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x9 : PLift (LevelCertificate entry100 grid100 9 1 303143713585) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x10 : PLift (LevelCertificate entry100 grid100 10 1 212557687625) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x11 : PLift (LevelCertificate entry100 grid100 11 1 142216972801) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x12 : PLift (LevelCertificate entry100 grid100 12 1 91654060369) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x13 : PLift (LevelCertificate entry100 grid100 13 1 57412484114) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x14 : PLift (LevelCertificate entry100 grid100 14 1 35694843417) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x15 : PLift (LevelCertificate entry100 grid100 15 1 22124518180) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x16 : PLift (LevelCertificate entry100 grid100 16 1 13471162401) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x17 : PLift (LevelCertificate entry100 grid100 17 1 7787615923) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x18 : PLift (LevelCertificate entry100 grid100 18 1 3924063238) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x19 : PLift (LevelCertificate entry100 grid100 19 1 1359580872) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x20 : PLift (LevelCertificate entry100 grid100 20 1 527388097) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x21 : PLift (LevelCertificate entry100 grid100 21 1 274767404) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x22 : PLift (LevelCertificate entry100 grid100 22 2 69654850) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x24 : PLift (LevelCertificate entry100 grid100 24 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x26 : PLift (LevelCertificate entry100 grid100 26 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line100x30 : PLift (LevelCertificate entry100 grid100 30 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid100 : Paid ⟨1,53,54,225,2690822042559,33404,334⟩ 11050620318495 :=
  LevelCertificate.finish (r := entry100) (m := grid100) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line100x0.down (LevelCertificate.join line100x1.down line100x2.down)) (LevelCertificate.join line100x3.down (LevelCertificate.join line100x4.down line100x5.down))) (LevelCertificate.join (LevelCertificate.join line100x6.down (LevelCertificate.join line100x7.down line100x8.down)) (LevelCertificate.join (LevelCertificate.join line100x9.down line100x10.down) (LevelCertificate.join line100x11.down line100x12.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line100x13.down (LevelCertificate.join line100x14.down line100x15.down)) (LevelCertificate.join line100x16.down (LevelCertificate.join line100x17.down line100x18.down))) (LevelCertificate.join (LevelCertificate.join line100x19.down (LevelCertificate.join line100x20.down line100x21.down)) (LevelCertificate.join (LevelCertificate.join line100x22.down line100x24.down) (LevelCertificate.join line100x26.down line100x30.down))))) (by decide) (by decide)

private def entry151 : Row := ⟨2,67,68,225,1020434844178,32756,334⟩
private def grid151 : Mesh := ⟨28,336,280⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x0 : PLift (LevelCertificate entry151 grid151 0 2 1118423384736) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x2 : PLift (LevelCertificate entry151 grid151 2 2 985746607441) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x4 : PLift (LevelCertificate entry151 grid151 4 2 676562287452) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x6 : PLift (LevelCertificate entry151 grid151 6 2 358538142100) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x8 : PLift (LevelCertificate entry151 grid151 8 2 144649423463) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x10 : PLift (LevelCertificate entry151 grid151 10 2 42280650937) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x12 : PLift (LevelCertificate entry151 grid151 12 2 9865701225) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x14 : PLift (LevelCertificate entry151 grid151 14 2 1248020003) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x16 : PLift (LevelCertificate entry151 grid151 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x18 : PLift (LevelCertificate entry151 grid151 18 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line151x21 : PLift (LevelCertificate entry151 grid151 21 7 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid151 : Paid ⟨2,67,68,225,1020434844178,32756,334⟩ 3337314217357 :=
  LevelCertificate.finish (r := entry151) (m := grid151) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line151x0.down line151x2.down) (LevelCertificate.join line151x4.down (LevelCertificate.join line151x6.down line151x8.down))) (LevelCertificate.join (LevelCertificate.join line151x10.down (LevelCertificate.join line151x12.down line151x14.down)) (LevelCertificate.join line151x16.down (LevelCertificate.join line151x18.down line151x21.down)))) (by decide) (by decide)

private def entry16 : Row := ⟨3,59,61,378,161207107595,35247,342⟩
private def grid16 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line16x0 : PLift (LevelCertificate entry16 grid16 0 4 909773228623) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line16x4 : PLift (LevelCertificate entry16 grid16 4 4 586965570289) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line16x8 : PLift (LevelCertificate entry16 grid16 8 5 150116531420) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line16x13 : PLift (LevelCertificate entry16 grid16 13 10 4185360221) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line16x23 : PLift (LevelCertificate entry16 grid16 23 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid16 : Paid ⟨3,59,61,378,161207107595,35247,342⟩ 1651040690553 :=
  LevelCertificate.finish (r := entry16) (m := grid16) (LevelCertificate.join (LevelCertificate.join line16x0.down line16x4.down) (LevelCertificate.join line16x8.down (LevelCertificate.join line16x13.down line16x23.down))) (by decide) (by decide)

private def entry44 : Row := ⟨3,64,65,225,489614739928,32873,344⟩
private def grid44 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line44x0 : PLift (LevelCertificate entry44 grid44 0 6 1967782805300) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line44x6 : PLift (LevelCertificate entry44 grid44 6 6 769003640096) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line44x12 : PLift (LevelCertificate entry44 grid44 12 9 61864605596) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line44x21 : PLift (LevelCertificate entry44 grid44 21 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid44 : Paid ⟨3,64,65,225,489614739928,32873,344⟩ 2798651050992 :=
  LevelCertificate.finish (r := entry44) (m := grid44) (LevelCertificate.join (LevelCertificate.join line44x0.down line44x6.down) (LevelCertificate.join line44x12.down line44x21.down)) (by decide) (by decide)

end Tri.Price.Checked
