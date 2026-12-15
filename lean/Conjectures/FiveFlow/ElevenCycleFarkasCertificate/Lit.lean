import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z0
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z1
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z2
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z3
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z4
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z5
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z6
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z7
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z8
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z9
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z10
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z11
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z12
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z13
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z14
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Z15
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W0
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W1
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W2
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W3
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W4
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W5
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W6
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.W7
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
def zTreeLit : ZTree := (.node (.node (.node (.node zSub0 zSub8) (.node zSub4 zSub12)) (.node (.node zSub2 zSub10) (.node zSub6 zSub14))) (.node (.node (.node zSub1 zSub9) (.node zSub5 zSub13)) (.node (.node zSub3 zSub11) (.node zSub7 zSub15))))
def wTreeLit : QTree := (.node 1024 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137215 (.node 256 115792089237316195423570985008687907853269984665640564039457584007913129639935 wSub0 wSub1 wSub2 wSub3) (.node 256 115792089237316195423570985008687907853269984665640564039457584007913129639935 wSub4 wSub5 wSub6 wSub7) .empty .empty)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem zTreeLit_eq : zTreeLit = zTree := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem wTreeLit_eq : wTreeLit = wTree := rfl

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
