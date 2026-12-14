import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceReceipt

namespace Tri.Price.Checked

private def entry128 : Row := ⟨2,41,42,210,1084878753632,34443,333⟩
private def grid128 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x0 : PLift (LevelCertificate entry128 grid128 0 1 1189085671988) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x1 : PLift (LevelCertificate entry128 grid128 1 1 1121454451164) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x2 : PLift (LevelCertificate entry128 grid128 2 1 966174085516) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x3 : PLift (LevelCertificate entry128 grid128 3 1 792738053486) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x4 : PLift (LevelCertificate entry128 grid128 4 1 609072007201) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x5 : PLift (LevelCertificate entry128 grid128 5 1 446383088784) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x6 : PLift (LevelCertificate entry128 grid128 6 1 304607235461) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x7 : PLift (LevelCertificate entry128 grid128 7 1 192691313204) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x8 : PLift (LevelCertificate entry128 grid128 8 1 111369497246) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x9 : PLift (LevelCertificate entry128 grid128 9 1 56203471632) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x10 : PLift (LevelCertificate entry128 grid128 10 1 28491041826) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x11 : PLift (LevelCertificate entry128 grid128 11 1 13821970707) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x12 : PLift (LevelCertificate entry128 grid128 12 1 6493178163) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x13 : PLift (LevelCertificate entry128 grid128 13 1 3508403550) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x14 : PLift (LevelCertificate entry128 grid128 14 1 2520682915) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x15 : PLift (LevelCertificate entry128 grid128 15 1 630549966) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x16 : PLift (LevelCertificate entry128 grid128 16 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x18 : PLift (LevelCertificate entry128 grid128 18 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line128x21 : PLift (LevelCertificate entry128 grid128 21 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid128 : Paid ⟨2,41,42,210,1084878753632,34443,333⟩ 5845244702809 :=
  LevelCertificate.finish (r := entry128) (m := grid128) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line128x0.down line128x1.down) (LevelCertificate.join line128x2.down line128x3.down)) (LevelCertificate.join (LevelCertificate.join line128x4.down line128x5.down) (LevelCertificate.join line128x6.down (LevelCertificate.join line128x7.down line128x8.down)))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line128x9.down line128x10.down) (LevelCertificate.join line128x11.down (LevelCertificate.join line128x12.down line128x13.down))) (LevelCertificate.join (LevelCertificate.join line128x14.down line128x15.down) (LevelCertificate.join line128x16.down (LevelCertificate.join line128x18.down line128x21.down))))) (by decide) (by decide)

private def entry153 : Row := ⟨2,69,70,225,1016723817436,32760,334⟩
private def grid153 : Mesh := ⟨24,408,312⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x0 : PLift (LevelCertificate entry153 grid153 0 1 617752053251) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x1 : PLift (LevelCertificate entry153 grid153 1 1 617110855851) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x2 : PLift (LevelCertificate entry153 grid153 2 1 563539567185) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x3 : PLift (LevelCertificate entry153 grid153 3 1 474889150521) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x4 : PLift (LevelCertificate entry153 grid153 4 1 369060425330) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x5 : PLift (LevelCertificate entry153 grid153 5 1 261561807442) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x6 : PLift (LevelCertificate entry153 grid153 6 1 167661877397) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x7 : PLift (LevelCertificate entry153 grid153 7 1 97628780825) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x8 : PLift (LevelCertificate entry153 grid153 8 1 51561331497) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x9 : PLift (LevelCertificate entry153 grid153 9 1 24646388470) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x10 : PLift (LevelCertificate entry153 grid153 10 1 11394210079) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x11 : PLift (LevelCertificate entry153 grid153 11 1 4808401262) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x12 : PLift (LevelCertificate entry153 grid153 12 1 1782282059) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x13 : PLift (LevelCertificate entry153 grid153 13 2 229502523) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x15 : PLift (LevelCertificate entry153 grid153 15 2 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x17 : PLift (LevelCertificate entry153 grid153 17 3 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line153x20 : PLift (LevelCertificate entry153 grid153 20 4 0) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid153 : Paid ⟨2,69,70,225,1016723817436,32760,334⟩ 3263626633692 :=
  LevelCertificate.finish (r := entry153) (m := grid153) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line153x0.down line153x1.down) (LevelCertificate.join line153x2.down line153x3.down)) (LevelCertificate.join (LevelCertificate.join line153x4.down line153x5.down) (LevelCertificate.join line153x6.down line153x7.down))) (LevelCertificate.join (LevelCertificate.join (LevelCertificate.join line153x8.down line153x9.down) (LevelCertificate.join line153x10.down line153x11.down)) (LevelCertificate.join (LevelCertificate.join line153x12.down line153x13.down) (LevelCertificate.join line153x15.down (LevelCertificate.join line153x17.down line153x20.down))))) (by decide) (by decide)

private def entry24 : Row := ⟨3,41,42,210,485249783666,32880,344⟩
private def grid24 : Mesh := ⟨32,480,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x0 : PLift (LevelCertificate entry24 grid24 0 3 1229471457161) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x3 : PLift (LevelCertificate entry24 grid24 3 3 1105527433269) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x6 : PLift (LevelCertificate entry24 grid24 6 3 716107978379) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x9 : PLift (LevelCertificate entry24 grid24 9 4 403135342663) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x13 : PLift (LevelCertificate entry24 grid24 13 4 109420142172) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x17 : PLift (LevelCertificate entry24 grid24 17 5 15162832330) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line24x22 : PLift (LevelCertificate entry24 grid24 22 10 126349996) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid24 : Paid ⟨3,41,42,210,485249783666,32880,344⟩ 3578951535970 :=
  LevelCertificate.finish (r := entry24) (m := grid24) (LevelCertificate.join (LevelCertificate.join line24x0.down (LevelCertificate.join line24x3.down line24x6.down)) (LevelCertificate.join (LevelCertificate.join line24x9.down line24x13.down) (LevelCertificate.join line24x17.down line24x22.down))) (by decide) (by decide)

private def entry26 : Row := ⟨3,46,47,225,473274462147,32862,344⟩
private def grid26 : Mesh := ⟨25,375,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line26x0 : PLift (LevelCertificate entry26 grid26 0 4 1902710825668) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line26x4 : PLift (LevelCertificate entry26 grid26 4 5 1224932024464) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line26x9 : PLift (LevelCertificate entry26 grid26 9 5 208584603235) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line26x14 : PLift (LevelCertificate entry26 grid26 14 11 10815414595) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid26 : Paid ⟨3,46,47,225,473274462147,32862,344⟩ 3347042867962 :=
  LevelCertificate.finish (r := entry26) (m := grid26) (LevelCertificate.join (LevelCertificate.join line26x0.down line26x4.down) (LevelCertificate.join line26x9.down line26x14.down)) (by decide) (by decide)

private def entry123 : Row := ⟨2,36,37,210,60455979196,39769,312⟩
private def grid123 : Mesh := ⟨20,240,100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line123x0 : PLift (LevelCertificate entry123 grid123 0 7 444305222539) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private def line123x7 : PLift (LevelCertificate entry123 grid123 7 13 18794242344) := ⟨⟨by decide +kernel⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem paid123 : Paid ⟨2,36,37,210,60455979196,39769,312⟩ 463099464883 :=
  LevelCertificate.finish (r := entry123) (m := grid123) (LevelCertificate.join line123x0.down line123x7.down) (by decide) (by decide)

end Tri.Price.Checked
