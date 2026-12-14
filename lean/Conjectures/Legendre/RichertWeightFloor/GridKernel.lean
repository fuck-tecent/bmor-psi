import Conjectures.Legendre.RichertWeightFloor.GridPacked
import Conjectures.Legendre.RichertWeightFloor.GridFinalCore

namespace LegendreFloor.Grid
open Pack Sieve

def roots (u : ℕ) := u &&& maskLo H

def finished (u : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => finished u k && decide (digit 64 u (K/8+k) < top K)

def testRun (z : ℕ × ℕ) : Bool :=
  let u := roots z.1
  gridCheck K S (fun i => digit 64 u i) (digit 64 z.2 0) &&
    finished u (K/2-K/8)

set_option maxRecDepth 600000 in
set_option maxHeartbeats 1000000000 in
theorem testRun_ok : testRun (vRun seed 208) = true := by decide +kernel

end LegendreFloor.Grid
