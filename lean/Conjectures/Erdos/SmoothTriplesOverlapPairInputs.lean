import Mathlib
import Conjectures.Erdos.SmoothTriplesOverlapPairInputs.Moments
import Conjectures.Erdos.SmoothTriplesOverlapPairInputs.Finish
import Conjectures.Erdos.SmoothTriplesOverlapPairInputs.Decay
import Conjectures.Erdos.SmoothTriplesOverlapPairInputs.Independence

theorem Conjectures.Erdos.SmoothTriplesOverlapPairInputs : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let u := fun (X : ℝ) (p : ℕ) => Real.log (p : ℝ) / Real.log X
    let Z := fun (X : ℝ) (n : ℕ) =>
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (u X p) ^ 2) - 1 / 2
    Filter.Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 2 (N X - 1),
      ((Z X n * Z X (n+1))^2 + (Z X (n-1) + Z X (n+2))^2/49)) / X)
      Filter.atTop (nhds (1/576 + 1/(49*12)))) := by
  exact Overlap.finish Overlap.moments.1 Overlap.moments.2
    (Overlap.independence Overlap.decay 1 (by decide)).2
    (Overlap.independence Overlap.decay 3 (by decide)).1
