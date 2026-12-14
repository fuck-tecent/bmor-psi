import Conjectures.Goldbach.KcOmegaNestedSieveBound.Combine
import Conjectures.Goldbach.KcOmegaNestedSieveBound.HarmonicMass
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SharpPair

namespace KcNestedSieve

open Filter Finset
open scoped BigOperators Classical

theorem nested_bound (b σ : ℤ) (r K : ℕ) (η C ε : ℝ)
    (hb : b ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hK : 7 ≤ K)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, (b.natAbs : ℝ) ≤ x →
      ∀ (W Wp : ℕ → Finset ℕ) (v : ℕ → ℝ),
        WindowHyp b K x C W Wp v → evenShiftFactor b ≤ r →
        ∀ Y : ℝ, η * x ≤ Y → Y ≤ 3 * x →
          nestedCount r K b σ Y W Wp ≤
            (4 * (1 - beta (r - evenShiftFactor b) K v) + ε) *
              massScale b (r - evenShiftFactor b) x Y := by
  exact nested_from_bounds b σ r K η C ε hb hσ hK hη hε
    (sharp_pair_bound b hb)
    (fun hr _ hρ => harmonic_mass_bound b r K hb hr hK hC hρ)

end KcNestedSieve

