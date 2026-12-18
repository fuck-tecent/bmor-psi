import Conjectures.Goldbach.FfsumMass.FFFinal

theorem Conjectures.Goldbach.FfsumMass : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    let R := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      {Q | M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)}
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    c * 3^(n-1) ≤ (n:ℝ)^2 * (R n H).ncard) := by
  exact FFSum.Pattern.Degree.Assembly.complete.2.1
