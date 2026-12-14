import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenClose
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxSplit
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHigh
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCoverSymm
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPoolCore
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionTotals
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise
import Main

/-!
# An ordinary Chen lower bound on the full prime window

Start with the verified S1 estimate. Raise the sieve threshold from
exponent 9/100 to 1/10 and apply the finite inequality to the survivors.
The ordered triple remainder is estimated by switching to prime boxes.
-/
namespace ChenMass
open Filter

theorem ordinary_lower :
    ∀ᶠ N : ℕ in atTop, Even N → (2027/1000:ℝ) * WangSieve.H N ≤ ((ordinary N).card:ℝ) := by
  have upper := ChenBox.upper LFunction_eq_zero_re
    (fun J => ChenBox.high LFunction_eq_zero_re J 21)
  exact count_lower Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise
    Grid.first_sum_sharp Grid.second_sum_sharp
    (switched_bound_symm_of_upper upper pool_bound_sharp)

end ChenMass
