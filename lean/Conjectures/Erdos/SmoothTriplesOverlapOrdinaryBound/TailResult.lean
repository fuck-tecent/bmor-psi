import Mathlib
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailAssemble
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailDecay
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailPair

theorem Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailResult : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let x := fun (X : ℝ) (m : ℕ) =>
      1 - Real.log ((m.primeFactors.sup id : ℕ) : ℝ) / Real.log X
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
      27/2458624 - ε ≤ (∑ n ∈ Finset.Icc 2 (N X - 1),
        (max 0 (3/28 - x X n - x X (n+1)))^2) / X) := by
  exact OrdinaryTailInput.conclude (OrdinaryTailInput.pair OrdinaryTailInput.decay)
