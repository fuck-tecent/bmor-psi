import Conjectures.Goldbach.FfsumMass

/- Consequence of Conjectures.Goldbach.FfsumMass (verified by sstmminer): its module
FFFinal proves the three results Survival, Mass and Ternary together, in the theorem
FFSum.Pattern.Degree.Assembly.complete. This file only projects that theorem; all the
mathematics is in the merged module of sstmminer (after Sihan Chen, Critical polynomials
and factorization patterns). -/

theorem Conjectures.Goldbach.FfsumTernary : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    ∃ P Q, M n P ∧ M (n-1) Q ∧ Irreducible P ∧ Irreducible Q ∧ H = P + Q) := by
  exact FFSum.Pattern.Degree.Assembly.complete.2.2
