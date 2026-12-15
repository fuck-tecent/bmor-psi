import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Join
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part0
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part1
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part2
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part3
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part4
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part5
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part6
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part7
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part8
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check0Part9
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem checkRange_0 : checkRangeFast zTreeLit wTreeLit fullRayMask 0 4 = true := by
  refine assemble 0 3 3 2043 rfl rfl ?_ rfl
  refine combine 3 2045 1872 173 2044 1352 rfl rfl piece_3_0 ?_
  refine combine 3 1872 1834 38 1352 1200 rfl rfl piece_3_1 ?_
  refine combine 3 1834 1816 18 1200 1128 rfl rfl piece_3_2 ?_
  refine combine 3 1816 1806 10 1128 1088 rfl rfl piece_3_3 ?_
  refine combine 3 1806 1798 8 1088 1056 rfl rfl piece_3_4 ?_
  refine combine 3 1798 1794 4 1056 1040 rfl rfl piece_3_5 ?_
  refine combine 3 1794 1790 4 1040 1024 rfl rfl piece_3_6 ?_
  refine combine 3 1790 1734 56 1024 800 rfl rfl piece_3_7 ?_
  refine combine 3 1734 1710 24 800 704 rfl rfl piece_3_8 ?_
  refine combine 3 1710 1694 16 704 640 rfl rfl piece_3_9 ?_
  refine combine 3 1694 1678 16 640 576 rfl rfl piece_3_10 ?_
  refine combine 3 1678 1668 10 576 536 rfl rfl piece_3_11 ?_
  refine combine 3 1668 1664 4 536 520 rfl rfl piece_3_12 ?_
  refine combine 3 1664 1656 8 520 488 rfl rfl piece_3_13 ?_
  refine combine 3 1656 1630 26 488 384 rfl rfl piece_3_14 ?_
  refine combine 3 1630 1614 16 384 320 rfl rfl piece_3_15 ?_
  refine combine 3 1614 1604 10 320 280 rfl rfl piece_3_16 ?_
  refine combine 3 1604 1600 4 280 264 rfl rfl piece_3_17 ?_
  refine combine 3 1600 1588 12 264 216 rfl rfl piece_3_18 ?_
  refine combine 3 1588 1574 14 216 160 rfl rfl piece_3_19 ?_
  refine combine 3 1574 1568 6 160 136 rfl rfl piece_3_20 ?_
  refine combine 3 1568 1558 10 136 96 rfl rfl piece_3_21 ?_
  refine combine 3 1558 1552 6 96 72 rfl rfl piece_3_22 ?_
  refine combine 3 1552 1544 8 72 40 rfl rfl piece_3_23 ?_
  refine combine 3 1544 1540 4 40 24 rfl rfl piece_3_24 ?_
  refine combine 3 1540 1538 2 24 16 rfl rfl piece_3_25 ?_
  refine combine 3 1538 1536 2 16 8 rfl rfl piece_3_26 ?_
  refine combine 3 1536 1534 2 8 0 rfl rfl piece_3_27 ?_
  rfl

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
