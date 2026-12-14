import Mathlib
import Conjectures.Erdos.SmoothTriplesTrianglePrimeTail.Assemble
import Conjectures.Erdos.SmoothTriplesTrianglePrimeTail.Decay
import Conjectures.Erdos.SmoothTriplesTrianglePrimeTail.Pair

theorem Conjectures.Erdos.SmoothTriplesTrianglePrimeTail : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let x := fun (X : ℝ) (m : ℕ) =>
      1 - Real.log ((m.primeFactors.sup id : ℕ) : ℝ) / Real.log X
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
      27/2458624 - ε ≤ (∑ n ∈ Finset.Icc 2 (N X - 1),
        (max 0 (3/28 - x X n - x X (n+1)))^2) / X) := by
  exact TriTail.conclude (TriTail.pair TriTail.decay)
