import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Pieces
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_3_0 : runPiece 3 173 2044 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_3_1 : runPiece 3 38 1352 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_3_2 : runPiece 3 18 1200 = true := rfl


end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
