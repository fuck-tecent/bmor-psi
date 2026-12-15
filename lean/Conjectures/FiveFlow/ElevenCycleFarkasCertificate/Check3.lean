import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Join
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check3Part0
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check3Part1
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check3Part2
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Check3Part3
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem checkRange_3 : checkRangeFast zTreeLit wTreeLit fullRayMask 8 2 = true := by
  refine assemble 8 1 9 2037 rfl rfl ?_ rfl
  refine combine 9 2039 1850 189 2038 1284 rfl rfl piece_9_0 ?_
  refine combine 9 1850 1816 34 1284 1152 rfl rfl piece_9_1 ?_
  refine combine 9 1816 1792 24 1152 1056 rfl rfl piece_9_2 ?_
  refine combine 9 1792 1742 50 1056 852 rfl rfl piece_9_3 ?_
  refine combine 9 1742 1696 46 852 672 rfl rfl piece_9_4 ?_
  refine combine 9 1696 1672 24 672 576 rfl rfl piece_9_5 ?_
  refine combine 9 1672 1656 16 576 512 rfl rfl piece_9_6 ?_
  refine combine 9 1656 1624 32 512 384 rfl rfl piece_9_7 ?_
  refine combine 9 1624 1600 24 384 288 rfl rfl piece_9_8 ?_
  refine combine 9 1600 1592 8 288 256 rfl rfl piece_9_9 ?_
  refine combine 9 1592 1560 32 256 128 rfl rfl piece_9_10 ?_
  refine combine 9 1560 1528 32 128 0 rfl rfl piece_9_11 ?_
  rfl

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
