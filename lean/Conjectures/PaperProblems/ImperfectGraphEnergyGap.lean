import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Geometry
import Mathlib

/- IGMain -/

theorem Conjectures.PaperProblems.ImperfectGraphEnergyGap : (by
  classical
  exact
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∃ S : Finset (Fin n), let H := G.induce (S : Set (Fin n))
        H.chromaticNumber ≠ (H.cliqueNum : ℕ∞)) →
      2*(ε+n-(G.indepNum : ℝ)) ≤ ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i|) := by
  exact IGE.imperfect_bound
