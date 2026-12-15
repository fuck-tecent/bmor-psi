import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Pieces
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_5_0 : runPiece 5 191 2042 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_5_1 : runPiece 5 38 1280 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_5_2 : runPiece 5 16 1128 = true := rfl


end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
