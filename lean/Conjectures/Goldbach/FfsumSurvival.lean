import Conjectures.Goldbach.FfsumMass

/- Consequence of Conjectures.Goldbach.FfsumMass (verified by sstmminer): its module
FFFinal proves the three results Survival, Mass and Ternary together, in the theorem
FFSum.Pattern.Degree.Assembly.complete. This file only projects that theorem; all the
mathematics is in the merged module of sstmminer (after Sihan Chen, Critical polynomials
and factorization patterns). -/

theorem Conjectures.Goldbach.FfsumSurvival : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    let R := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      {Q | M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)}
    let D := fun (j : ℕ) => {P | ∃ i ≤ j / 2, M i P ∧ Irreducible P}
    let W := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      ∏ P ∈ (((Finset.univ : Finset (Fin (n+1) → ZMod 3)).image (fun a => ∑ i : Fin (n+1), Polynomial.monomial i.val (a i))).filter (fun P => P ∈ D n)), (1 - (if P ∣ H ∨ P ∉ D (n-1) then 1 else 2 : ℝ) / 3^P.natDegree)
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    δ * 3^(n-1) * W n H ≤ ((R n H).ncard : ℝ)) := by
  exact FFSum.Pattern.Degree.Assembly.complete.1
