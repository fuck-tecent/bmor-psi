import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Lit
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem checkRange_26 : checkRangeFast zTreeLit wTreeLit fullRayMask 500 1548 = true := rfl

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
