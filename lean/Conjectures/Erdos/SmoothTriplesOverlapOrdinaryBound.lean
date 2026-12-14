import Mathlib
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Combine
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomResult
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailResult

theorem Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let u := fun (X : ℝ) (p : ℕ) => Real.log (p : ℝ) / Real.log X
    let Z := fun (X : ℝ) (n : ℕ) =>
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (u X p) ^ 2) - 1 / 2
    ∀ᶠ X : ℝ in Filter.atTop,
      |(∑ n ∈ Finset.Icc 2 (N X), Z X (n-1) * Z X n * Z X (n+1)) / X| < 3/500) := by
  exact Ordinary.combine Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomResult
    Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailResult
