import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Coefs104

open Finset
open SieveCertificate (everyBelow_spec)
namespace FineCert

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 64000 in
theorem all_segments (b : ℕ) (hb : b < 43) : segmentTest b = true := by
  interval_cases b <;> decide +kernel

end FineCert
