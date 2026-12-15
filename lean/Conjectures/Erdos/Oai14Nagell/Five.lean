import Conjectures.Erdos.Oai14Nagell.FifthCase
import Conjectures.Erdos.Oai14Nagell.Finite
import Conjectures.Erdos.Oai14Nagell.Actual
import Conjectures.Erdos.Oai14Nagell.FifthCase

namespace NagellProof

open NagellHeight OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem no_five {x y p : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : p.Prime) (h3 : 3 ≤ p) (he : (∑ i ∈ Finset.range 5, x^i)=y^p) : False := by
  have hi := five_bound (global_of_spectral @Spectral.inequality localBridge) hx hy he
  apply NagellFive.realize False
  intro R _ _ _ _ F
  exact F.in_ring hx hp h3 hi he

end NagellProof
