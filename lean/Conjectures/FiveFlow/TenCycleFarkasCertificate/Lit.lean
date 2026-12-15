import Conjectures.FiveFlow.TenCycleFarkasCertificate.Z0
import Conjectures.FiveFlow.TenCycleFarkasCertificate.Z1
import Conjectures.FiveFlow.TenCycleFarkasCertificate.W0

namespace Conjectures.FiveFlow.TenCycleFarkasCertificateAux

def zTreeLit : ZTree := (.node zSub0 zSub1)
def wTreeLit : QTree := wSub0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem zTreeLit_eq : zTreeLit = zTree := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem wTreeLit_eq : wTreeLit = wTree := rfl

end Conjectures.FiveFlow.TenCycleFarkasCertificateAux
