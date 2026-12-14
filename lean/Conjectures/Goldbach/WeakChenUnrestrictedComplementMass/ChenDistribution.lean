import Main
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionMarked
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Error
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Estimate
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Transform

/-!
Based on the proof of PortWangSieveS7ThirdBandSingleMarkUpper and its
Distribution module in CGandGameEngineLearner/goldbach-proofs,
commit c6a5a42cd0b842eec733443a0beacaa839792dba (Apache-2.0).
Here the estimate is asymptotic for any one admissible interval and
has a variable roughness threshold. Each of the main term and the
distribution error receives half of the requested tolerance.
-/
noncomputable section
namespace ChenMass
open Filter

variable {z x y d t : ℝ}

/-- An asymptotic upper bound for the number of marks in one cell,
with the normalized main term evaluated at zero tolerance. -/
theorem single_mark (h : Cell z x y d t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      markCount N z x y ≤ (rate0 z x y t + ε) * WangSieve.H N := by
  have hh := WangS1.distribution_of_good565
    (WangS1.Pay565.good (WeakChenS1.Geo.complete_of_single WeakChenS1.Geo.single_input))
  exact Compare.from_target (h.pos.trans h.low.le)
    (weighted_cell h LFunction_eq_zero_re hh) ε hε

end ChenMass
end
