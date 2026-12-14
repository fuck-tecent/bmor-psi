import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

theorem Conjectures.Goldbach.ErdosGinzburgZiv1961ZeroSumSubsequence : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n →
  ∀ a : Fin (2 * n - 1) → ℤ,
    ∃ I : Finset (Fin (2 * n - 1)),
      I.card = n ∧ (n : ℤ) ∣ Finset.sum I a) := by
  classical
  intro n _ a
  obtain ⟨I, _, hcard, hsum⟩ :=
    Int.erdos_ginzburg_ziv (n := n) (s := Finset.univ) a (by simp)
  exact ⟨I, hcard, hsum⟩
