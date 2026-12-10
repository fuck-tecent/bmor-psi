import Conjectures.Goldbach.F2tAllSignPatternsEquidist.MixedBound
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.TruncatedError
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.APBridge

-- The progression estimate comes from HY Wang, nap and the contributors to
-- https://github.com/CappuChira/fq-char2-full-chowla-collapse/tree/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla
-- The adapted modules retain their source notices and the associated MIT notice.
-- The root LICENSE supplies the Apache 2.0 terms.
-- We expand the sign indicators, sieve small polynomial prime squares, and
-- bound the remaining large squares by their exact density at each degree.

theorem Conjectures.Goldbach.F2tAllSignPatternsEquidist : ∀ (k : ℕ) (h : Fin k → Polynomial (ZMod 2)) (ε : Fin k → ℤ), 1 ≤ k → Function.Injective h → (∀ i, ε i = 1 ∨ ε i = -1) → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → let F : (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let cntSign : ℕ := (@Finset.filter (Fin d → ZMod 2) (fun c => ∀ i : Fin k, @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _ (F c + h i) = ε i) (Classical.decPred _) Finset.univ).card; let cntSqf : ℕ := (@Finset.filter (Fin d → ZMod 2) (fun c => ∀ i : Fin k, Squarefree (F c + h i)) (Classical.decPred _) Finset.univ).card; |(cntSign : ℝ) / (2 : ℝ) ^ d - (1 / (2 : ℝ) ^ k) * ((cntSqf : ℝ) / (2 : ℝ) ^ d)| ≤ C * Real.log (d : ℝ) / (d : ℝ) := by
  classical
  intro k h e _ hh he
  apply F2tSignPatterns.equidistribution_of_mixed h e he
  intro S hS
  exact F2tSignPatterns.mixed_bound_from_AP h S (F2tSignPatterns.signedAP_bound h hh S hS)
    (fun d hdeg R => F2tSignPatterns.truncated_error h S hdeg R)
