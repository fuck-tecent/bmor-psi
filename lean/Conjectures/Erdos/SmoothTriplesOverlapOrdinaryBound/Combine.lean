import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Bounds
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Finite
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Limit

namespace Ordinary
open Filter Topology

theorem combine (hp : Tendsto P atTop (𝓝 (1/576 + 1/(49*12))))
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, 27/2458624 - ε ≤ Q X) :
    ∀ᶠ X : ℝ in atTop, |R X| < 3/500 := by
  refine limit hp hq fun X hx => ?_
  have hb := pointwise X (by linarith)
  exact normalized X hx (fun n hn hnX => (hb n hn hnX).1) (finite_est X hx hb)

end Ordinary
