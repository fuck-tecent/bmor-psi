import Conjectures.FiveFlow.NineCycleFarkasCertificate.Z0
import Conjectures.FiveFlow.NineCycleFarkasCertificate.W0

namespace Conjectures.FiveFlow.NineCycleFarkasCertificateAux

def zTreeLit : ZTree := zSub0
def wTreeLit : QTree := wSub0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem zTreeLit_eq : zTreeLit = zTree := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem wTreeLit_eq : wTreeLit = wTree := rfl

end Conjectures.FiveFlow.NineCycleFarkasCertificateAux
