import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Pieces
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_3_18 : runPiece 3 12 264 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_3_19 : runPiece 3 14 216 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_3_20 : runPiece 3 6 160 = true := rfl


end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
