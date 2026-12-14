import Conjectures.Goldbach.Ogp12FactorWeighted.FwALine
import Conjectures.Goldbach.Ogp12FiWeighted.Partition
import Conjectures.Goldbach.Ogp12FiWeighted.Discard

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
noncomputable section

def FwNarrow (X α G L : ℝ) (Q : Finset ℕ) (W : Finset (ℤ × ℤ)) (c : ℕ)
    (η : ℕ → ℂ) (d : ℕ → ℕ) : Prop :=
  ∀ Q' ⊆ Q, ∀ W' ⊆ W,
    (∀ r ∈ Q'.image d, ∀ t ∈ Q'.image d, bin G r = bin G t) →
    (∀ w ∈ W', ∀ v ∈ W', bin (G^24) (rad w) = bin (G^24) (rad v)) →
    ∃ p : ℤ → ℂ,
      (∀ r ∈ Q'.image d, ∀ w ∈ W', Kernel X r w p) ∧
      (∑ r ∈ Q'.image d, ∑ w ∈ W',
        fwEnergy r w p (fwGrouped X α Q' c η (fun _ => d) r w)) ≤
        8*G^2*(X/L) + 2*(∑ q ∈ Q', ∑ t ∈ Q', ∑ w ∈ W',
          ((dropped X (G^24) (q.lcm t) c w).card:ℝ))

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
