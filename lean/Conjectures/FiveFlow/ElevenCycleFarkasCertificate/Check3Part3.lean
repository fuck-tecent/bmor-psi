import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Pieces
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_9_9 : runPiece 9 8 288 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_9_10 : runPiece 9 32 256 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_9_11 : runPiece 9 32 128 = true := rfl


end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
