import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry129 : Row := ⟨2,45,46,225,1165501711274,32709,334⟩
private def grid129 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x0p0 : PLift (SliceCertificate entry129 grid129 0 0 63 1225293605303) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x0p63 : PLift (SliceCertificate entry129 grid129 0 63 5 5615970361) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x0 : PLift (LevelCertificate entry129 grid129 0 1 1230909575664) := ⟨
  SliceCertificate.finish (SliceCertificate.join line129x0p0.down line129x0p63.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x1p0 : PLift (SliceCertificate entry129 grid129 1 0 64 1141495671867) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x1p64 : PLift (SliceCertificate entry129 grid129 1 64 4 2051026271) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x1 : PLift (LevelCertificate entry129 grid129 1 1 1143546698138) := ⟨
  SliceCertificate.finish (SliceCertificate.join line129x1p0.down line129x1p64.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x2p0 : PLift (SliceCertificate entry129 grid129 2 0 64 973793774884) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x2p64 : PLift (SliceCertificate entry129 grid129 2 64 4 575442478) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x2 : PLift (LevelCertificate entry129 grid129 2 1 974369217362) := ⟨
  SliceCertificate.finish (SliceCertificate.join line129x2p0.down line129x2p64.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x3p0 : PLift (SliceCertificate entry129 grid129 3 0 67 777024577513) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x3p67 : PLift (SliceCertificate entry129 grid129 3 67 1 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x3 : PLift (LevelCertificate entry129 grid129 3 1 777024577513) := ⟨
  SliceCertificate.finish (SliceCertificate.join line129x3p0.down line129x3p67.down) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x4 : PLift (LevelCertificate entry129 grid129 4 1 590251389259) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x5 : PLift (LevelCertificate entry129 grid129 5 1 427190777674) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x6 : PLift (LevelCertificate entry129 grid129 6 1 290105141896) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x7 : PLift (LevelCertificate entry129 grid129 7 1 186257807990) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x8 : PLift (LevelCertificate entry129 grid129 8 1 109062690703) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x9 : PLift (LevelCertificate entry129 grid129 9 1 57835476024) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x10 : PLift (LevelCertificate entry129 grid129 10 1 30464469042) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x11 : PLift (LevelCertificate entry129 grid129 11 1 15053719372) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x12 : PLift (LevelCertificate entry129 grid129 12 1 6847926530) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x13 : PLift (LevelCertificate entry129 grid129 13 1 3364977455) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x14 : PLift (LevelCertificate entry129 grid129 14 1 2159194961) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x15 : PLift (LevelCertificate entry129 grid129 15 1 479175843) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x16 : PLift (LevelCertificate entry129 grid129 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x18 : PLift (LevelCertificate entry129 grid129 18 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line129x21 : PLift (LevelCertificate entry129 grid129 21 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid129 : Paid ⟨2,45,46,225,1165501711274,32709,334⟩ 5844922815426 :=
  LevelCertificate.finish (r := entry129) (m := grid129) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line129x0.down line129x1.down) (LevelCertificate.join line129x2.down line129x3.down)) (LevelCertificate.join (LevelCertificate.join line129x4.down line129x5.down) (LevelCertificate.join line129x6.down (LevelCertificate.join line129x7.down line129x8.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line129x9.down line129x10.down) (LevelCertificate.join line129x11.down (LevelCertificate.join line129x12.down line129x13.down))) (LevelCertificate.join (LevelCertificate.join line129x14.down line129x15.down) (LevelCertificate.join line129x16.down (LevelCertificate.join line129x18.down line129x21.down))))) (by decide) (by decide)

private def entry156 : Row := ⟨2,72,73,225,1013374643369,32764,334⟩
private def grid156 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x0 : PLift (LevelCertificate entry156 grid156 0 1 576812822963) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x1 : PLift (LevelCertificate entry156 grid156 1 1 581184277888) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x2 : PLift (LevelCertificate entry156 grid156 2 1 538977515195) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x3 : PLift (LevelCertificate entry156 grid156 3 1 461605280710) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x4 : PLift (LevelCertificate entry156 grid156 4 1 363757037300) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x5 : PLift (LevelCertificate entry156 grid156 5 1 259617347070) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x6 : PLift (LevelCertificate entry156 grid156 6 1 164740569293) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x7 : PLift (LevelCertificate entry156 grid156 7 1 91819870261) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x8 : PLift (LevelCertificate entry156 grid156 8 1 44306954596) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x9 : PLift (LevelCertificate entry156 grid156 9 1 19272766618) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x10 : PLift (LevelCertificate entry156 grid156 10 1 7610842517) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x11 : PLift (LevelCertificate entry156 grid156 11 1 2585573851) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x12 : PLift (LevelCertificate entry156 grid156 12 2 598446049) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x14 : PLift (LevelCertificate entry156 grid156 14 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x16 : PLift (LevelCertificate entry156 grid156 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x18 : PLift (LevelCertificate entry156 grid156 18 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line156x22 : PLift (LevelCertificate entry156 grid156 22 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid156 : Paid ⟨2,72,73,225,1013374643369,32764,334⟩ 3112889304311 :=
  LevelCertificate.finish (r := entry156) (m := grid156) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line156x0.down line156x1.down) (LevelCertificate.join line156x2.down line156x3.down)) (LevelCertificate.join (LevelCertificate.join line156x4.down line156x5.down) (LevelCertificate.join line156x6.down line156x7.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line156x8.down line156x9.down) (LevelCertificate.join line156x10.down line156x11.down)) (LevelCertificate.join (LevelCertificate.join line156x12.down line156x14.down) (LevelCertificate.join line156x16.down (LevelCertificate.join line156x18.down line156x22.down))))) (by decide) (by decide)

private def entry124 : Row := ⟨2,37,38,210,163493857487,37061,326⟩
private def grid124 : Mesh := ⟨24,288,240⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line124x0 : PLift (LevelCertificate entry124 grid124 0 3 595087344491) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line124x3 : PLift (LevelCertificate entry124 grid124 3 3 376049939159) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line124x6 : PLift (LevelCertificate entry124 grid124 6 4 143990408085) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line124x10 : PLift (LevelCertificate entry124 grid124 10 5 11487917385) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line124x15 : PLift (LevelCertificate entry124 grid124 15 9 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid124 : Paid ⟨2,37,38,210,163493857487,37061,326⟩ 1126615609120 :=
  LevelCertificate.finish (r := entry124) (m := grid124) (LevelCertificate.join (LevelCertificate.join line124x0.down line124x3.down) (LevelCertificate.join line124x6.down (LevelCertificate.join line124x10.down line124x15.down))) (by decide) (by decide)

private def entry53 : Row := ⟨3,73,74,225,761908647470,33199,344⟩
private def grid53 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line53x0 : PLift (LevelCertificate entry53 grid53 0 5 1753592826229) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line53x5 : PLift (LevelCertificate entry53 grid53 5 5 1444548235142) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line53x10 : PLift (LevelCertificate entry53 grid53 10 5 537265402038) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line53x15 : PLift (LevelCertificate entry53 grid53 15 5 54759245520) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line53x20 : PLift (LevelCertificate entry53 grid53 20 9 811706443) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line53x29 : PLift (LevelCertificate entry53 grid53 29 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid53 : Paid ⟨3,73,74,225,761908647470,33199,344⟩ 3790977415372 :=
  LevelCertificate.finish (r := entry53) (m := grid53) (LevelCertificate.join (LevelCertificate.join line53x0.down (LevelCertificate.join line53x5.down line53x10.down)) (LevelCertificate.join line53x15.down (LevelCertificate.join line53x20.down line53x29.down))) (by decide) (by decide)

private def entry42 : Row := ⟨3,62,63,225,476118756436,32817,344⟩
private def grid42 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line42x0 : PLift (LevelCertificate entry42 grid42 0 6 1961799124962) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line42x6 : PLift (LevelCertificate entry42 grid42 6 6 717392880607) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line42x12 : PLift (LevelCertificate entry42 grid42 12 8 57605557347) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line42x20 : PLift (LevelCertificate entry42 grid42 20 5 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid42 : Paid ⟨3,62,63,225,476118756436,32817,344⟩ 2736797562916 :=
  LevelCertificate.finish (r := entry42) (m := grid42) (LevelCertificate.join (LevelCertificate.join line42x0.down line42x6.down) (LevelCertificate.join line42x12.down line42x20.down)) (by decide) (by decide)

end Tri.Price.Checked
