import Conjectures.FiveFlow.TenCycleFarkasCertificate.Lit

namespace Conjectures.FiveFlow.TenCycleFarkasCertificateAux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem checkRange_4 : checkRangeFast zTreeLit wTreeLit fullRayMask 10 2 = true := rfl

end Conjectures.FiveFlow.TenCycleFarkasCertificateAux
