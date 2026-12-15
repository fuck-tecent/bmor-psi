import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Pieces
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_5_3 : runPiece 5 8 1064 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_5_4 : runPiece 5 2 1032 = true := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem piece_5_5 : runPiece 5 60 1024 = true := rfl


end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
