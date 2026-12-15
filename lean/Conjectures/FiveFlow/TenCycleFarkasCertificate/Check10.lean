import Conjectures.FiveFlow.TenCycleFarkasCertificate.Lit

namespace Conjectures.FiveFlow.TenCycleFarkasCertificateAux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem checkRange_10 : checkRangeFast zTreeLit wTreeLit fullRayMask 24 4 = true := rfl

end Conjectures.FiveFlow.TenCycleFarkasCertificateAux
