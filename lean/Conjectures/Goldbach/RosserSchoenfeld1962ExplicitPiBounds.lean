import Mathlib
import Main
import Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds.Proof

theorem Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds :
    (letI := Classical.propDecidable;
    ∀ N : ℕ, 17 ≤ N →
      (N : ℝ) / Real.log (N : ℝ) <
        (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) ∧
      (((Finset.Icc 2 N).filter Nat.Prime).card : ℝ) <
        ((125506 : ℝ) / 100000) * ((N : ℝ) / Real.log (N : ℝ))) :=
  Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds.proof_from_rh
    riemannHypothesis
