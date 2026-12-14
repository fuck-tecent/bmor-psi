import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry101 : Row := ⟨1,54,55,225,3004491102909,33339,334⟩
private def grid101 : Mesh := ⟨28,476,364⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x0p0 : PLift (SliceCertificate entry101 grid101 0 0 35 1481174750747) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x0p35 : PLift (SliceCertificate entry101 grid101 0 35 45 679603531134) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x0 : PLift (LevelCertificate entry101 grid101 0 1 2160778281881) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x0p0.down line101x0p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x1p0 : PLift (SliceCertificate entry101 grid101 1 0 35 1440676175338) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x1p35 : PLift (SliceCertificate entry101 grid101 1 35 45 634470580364) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x1 : PLift (LevelCertificate entry101 grid101 1 1 2075146755702) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x1p0.down line101x1p35.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x2p0 : PLift (SliceCertificate entry101 grid101 2 0 37 1359789521168) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x2p37 : PLift (SliceCertificate entry101 grid101 2 37 42 484722791049) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x2 : PLift (LevelCertificate entry101 grid101 2 1 1844512312217) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x2p0.down line101x2p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x3p0 : PLift (SliceCertificate entry101 grid101 3 0 37 1153877819736) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x3p37 : PLift (SliceCertificate entry101 grid101 3 37 42 392042114858) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x3 : PLift (LevelCertificate entry101 grid101 3 1 1545919934594) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x3p0.down line101x3p37.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x4p0 : PLift (SliceCertificate entry101 grid101 4 0 38 949688467262) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x4p38 : PLift (SliceCertificate entry101 grid101 4 38 41 287399306436) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x4 : PLift (LevelCertificate entry101 grid101 4 1 1237087773698) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x4p0.down line101x4p38.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x5p0 : PLift (SliceCertificate entry101 grid101 5 0 40 759261709000) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x5p40 : PLift (SliceCertificate entry101 grid101 5 40 39 190550291213) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x5 : PLift (LevelCertificate entry101 grid101 5 1 949812000213) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x5p0.down line101x5p40.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x6p0 : PLift (SliceCertificate entry101 grid101 6 0 42 586337753195) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x6p42 : PLift (SliceCertificate entry101 grid101 6 42 36 119013303497) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x6 : PLift (LevelCertificate entry101 grid101 6 1 705351056692) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x6p0.down line101x6p42.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x7p0 : PLift (SliceCertificate entry101 grid101 7 0 42 422234019851) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x7p42 : PLift (SliceCertificate entry101 grid101 7 42 36 82196366875) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x7 : PLift (LevelCertificate entry101 grid101 7 1 504430386726) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x7p0.down line101x7p42.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x8p0 : PLift (SliceCertificate entry101 grid101 8 0 44 299007966861) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x8p44 : PLift (SliceCertificate entry101 grid101 8 44 34 47483402943) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x8 : PLift (LevelCertificate entry101 grid101 8 1 346491369804) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x8p0.down line101x8p44.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x9p0 : PLift (SliceCertificate entry101 grid101 9 0 47 206217292821) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x9p47 : PLift (SliceCertificate entry101 grid101 9 47 30 21761827100) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x9 : PLift (LevelCertificate entry101 grid101 9 1 227979119921) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x9p0.down line101x9p47.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x10p0 : PLift (SliceCertificate entry101 grid101 10 0 48 130626379041) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x10p48 : PLift (SliceCertificate entry101 grid101 10 48 29 10137173506) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x10 : PLift (LevelCertificate entry101 grid101 10 1 140763552547) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x10p0.down line101x10p48.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x11p0 : PLift (SliceCertificate entry101 grid101 11 0 51 78394220299) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x11p51 : PLift (SliceCertificate entry101 grid101 11 51 25 2535725141) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x11 : PLift (LevelCertificate entry101 grid101 11 1 80929945440) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x11p0.down line101x11p51.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x12p0 : PLift (SliceCertificate entry101 grid101 12 0 53 44325816830) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x12p53 : PLift (SliceCertificate entry101 grid101 12 53 23 549146135) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x12 : PLift (LevelCertificate entry101 grid101 12 1 44874962965) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x12p0.down line101x12p53.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x13p0 : PLift (SliceCertificate entry101 grid101 13 0 56 24044749015) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x13p56 : PLift (SliceCertificate entry101 grid101 13 56 19 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x13 : PLift (LevelCertificate entry101 grid101 13 1 24044749015) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x13p0.down line101x13p56.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x14p0 : PLift (SliceCertificate entry101 grid101 14 0 59 12954561680) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x14p59 : PLift (SliceCertificate entry101 grid101 14 59 16 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x14 : PLift (LevelCertificate entry101 grid101 14 1 12954561680) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x14p0.down line101x14p59.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x15p0 : PLift (SliceCertificate entry101 grid101 15 0 62 7137078821) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x15p62 : PLift (SliceCertificate entry101 grid101 15 62 12 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x15 : PLift (LevelCertificate entry101 grid101 15 1 7137078821) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x15p0.down line101x15p62.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x16p0 : PLift (SliceCertificate entry101 grid101 16 0 65 3267432612) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x16p65 : PLift (SliceCertificate entry101 grid101 16 65 8 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x16 : PLift (LevelCertificate entry101 grid101 16 1 3267432612) := ⟨
  SliceCertificate.finish (SliceCertificate.join line101x16p0.down line101x16p65.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x17 : PLift (LevelCertificate entry101 grid101 17 1 948725499) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x18 : PLift (LevelCertificate entry101 grid101 18 1 284378941) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x19 : PLift (LevelCertificate entry101 grid101 19 1 42978194) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x20 : PLift (LevelCertificate entry101 grid101 20 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x21 : PLift (LevelCertificate entry101 grid101 21 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x22 : PLift (LevelCertificate entry101 grid101 22 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line101x24 : PLift (LevelCertificate entry101 grid101 24 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid101 : Paid ⟨1,54,55,225,3004491102909,33339,334⟩ 11912757357162 :=
  LevelCertificate.finish (r := entry101) (m := grid101) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line101x0.down (LevelCertificate.join line101x1.down line101x2.down)) (LevelCertificate.join line101x3.down (LevelCertificate.join line101x4.down line101x5.down))) (LevelCertificate.join (LevelCertificate.join line101x6.down (LevelCertificate.join line101x7.down line101x8.down)) (LevelCertificate.join line101x9.down (LevelCertificate.join line101x10.down line101x11.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line101x12.down (LevelCertificate.join line101x13.down line101x14.down)) (LevelCertificate.join line101x15.down (LevelCertificate.join line101x16.down line101x17.down))) (LevelCertificate.join (LevelCertificate.join line101x18.down (LevelCertificate.join line101x19.down line101x20.down)) (LevelCertificate.join line101x21.down (LevelCertificate.join line101x22.down line101x24.down))))) (by decide) (by decide)

private def entry49 : Row := ⟨3,69,70,225,584587527896,33056,344⟩
private def grid49 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line49x0 : PLift (LevelCertificate entry49 grid49 0 5 1454647436491) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line49x5 : PLift (LevelCertificate entry49 grid49 5 5 1204716158390) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line49x10 : PLift (LevelCertificate entry49 grid49 10 5 493739627319) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line49x15 : PLift (LevelCertificate entry49 grid49 15 5 63392996283) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line49x20 : PLift (LevelCertificate entry49 grid49 20 9 2184700691) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line49x29 : PLift (LevelCertificate entry49 grid49 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid49 : Paid ⟨3,69,70,225,584587527896,33056,344⟩ 3218680919174 :=
  LevelCertificate.finish (r := entry49) (m := grid49) (LevelCertificate.join (LevelCertificate.join line49x0.down (LevelCertificate.join line49x5.down line49x10.down)) (LevelCertificate.join line49x15.down (LevelCertificate.join line49x20.down line49x29.down))) (by decide) (by decide)

private def entry35 : Row := ⟨3,55,56,225,480046377632,32735,344⟩
private def grid35 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line35x0 : PLift (LevelCertificate entry35 grid35 0 5 1921318065639) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line35x5 : PLift (LevelCertificate entry35 grid35 5 5 890730705265) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line35x10 : PLift (LevelCertificate entry35 grid35 10 6 144266132135) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line35x16 : PLift (LevelCertificate entry35 grid35 16 9 2874716797) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid35 : Paid ⟨3,55,56,225,480046377632,32735,344⟩ 2959189619836 :=
  LevelCertificate.finish (r := entry35) (m := grid35) (LevelCertificate.join (LevelCertificate.join line35x0.down line35x5.down) (LevelCertificate.join line35x10.down line35x16.down)) (by decide) (by decide)

private def entry81 : Row := ⟨0,64,65,225,7275348522610,33021,334⟩
private def grid81 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line81x0 : PLift (LevelCertificate entry81 grid81 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid81 : Paid ⟨0,64,65,225,7275348522610,33021,334⟩ 0 :=
  LevelCertificate.finish (r := entry81) (m := grid81) line81x0.down (by decide) (by decide)

private def entry76 : Row := ⟨0,59,60,225,5641248706683,33076,334⟩
private def grid76 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line76x0 : PLift (LevelCertificate entry76 grid76 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid76 : Paid ⟨0,59,60,225,5641248706683,33076,334⟩ 0 :=
  LevelCertificate.finish (r := entry76) (m := grid76) line76x0.down (by decide) (by decide)

private def entry61 : Row := ⟨0,41,42,210,1084878753632,34443,333⟩
private def grid61 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line61x0 : PLift (LevelCertificate entry61 grid61 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid61 : Paid ⟨0,41,42,210,1084878753632,34443,333⟩ 0 :=
  LevelCertificate.finish (r := entry61) (m := grid61) line61x0.down (by decide) (by decide)

private def entry73 : Row := ⟨0,56,57,225,4699872819972,33129,334⟩
private def grid73 : Mesh := ⟨10,100,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line73x0 : PLift (LevelCertificate entry73 grid73 0 10 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid73 : Paid ⟨0,56,57,225,4699872819972,33129,334⟩ 0 :=
  LevelCertificate.finish (r := entry73) (m := grid73) line73x0.down (by decide) (by decide)

end Tri.Price.Checked
