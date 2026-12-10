import Conjectures.Goldbach.R32S0LeFour.Sound

namespace FourPrime.Raw

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem spread_data_sound : spreadData = spread (slimSource 8388608 4096) := by
  decide +kernel

end FourPrime.Raw
