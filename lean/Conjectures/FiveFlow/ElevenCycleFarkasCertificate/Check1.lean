import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Join
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part0
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part1
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part2
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part3
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part4
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part5
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check1Part6
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem checkRange_1 : checkRangeFast zTreeLit wTreeLit fullRayMask 4 2 = true := by
  refine assemble 4 1 5 2041 rfl rfl ?_ rfl
  refine combine 5 2043 1852 191 2042 1280 rfl rfl piece_5_0 ?_
  refine combine 5 1852 1814 38 1280 1128 rfl rfl piece_5_1 ?_
  refine combine 5 1814 1798 16 1128 1064 rfl rfl piece_5_2 ?_
  refine combine 5 1798 1790 8 1064 1032 rfl rfl piece_5_3 ?_
  refine combine 5 1790 1788 2 1032 1024 rfl rfl piece_5_4 ?_
  refine combine 5 1788 1728 60 1024 784 rfl rfl piece_5_5 ?_
  refine combine 5 1728 1700 28 784 672 rfl rfl piece_5_6 ?_
  refine combine 5 1700 1680 20 672 592 rfl rfl piece_5_7 ?_
  refine combine 5 1680 1668 12 592 544 rfl rfl piece_5_8 ?_
  refine combine 5 1668 1660 8 544 512 rfl rfl piece_5_9 ?_
  refine combine 5 1660 1628 32 512 384 rfl rfl piece_5_10 ?_
  refine combine 5 1628 1608 20 384 304 rfl rfl piece_5_11 ?_
  refine combine 5 1608 1598 10 304 264 rfl rfl piece_5_12 ?_
  refine combine 5 1598 1596 2 264 256 rfl rfl piece_5_13 ?_
  refine combine 5 1596 1570 26 256 152 rfl rfl piece_5_14 ?_
  refine combine 5 1570 1564 6 152 128 rfl rfl piece_5_15 ?_
  refine combine 5 1564 1548 16 128 64 rfl rfl piece_5_16 ?_
  refine combine 5 1548 1536 12 64 16 rfl rfl piece_5_17 ?_
  refine combine 5 1536 1532 4 16 0 rfl rfl piece_5_18 ?_
  rfl

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
