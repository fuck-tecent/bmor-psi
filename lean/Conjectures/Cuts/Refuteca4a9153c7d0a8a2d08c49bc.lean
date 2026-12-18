import Conjectures.Cuts.Refuteca4a9153c7d0a8a2d08c49bc.Counterexample

theorem Conjectures.Cuts.Refuteca4a9153c7d0a8a2d08c49bc : ¬ (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      ∑ s ∈ Finset.Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0
    (∀ n : ℕ, 1 < n → 5 * a n ≥ Nat.primeCounting n) ∧
        Nat.primeCounting 2 = a 2 ∧
        Nat.primeCounting 10 = a 10 ∧
        5 * a 12 = Nat.primeCounting 12) := by
  intro h
  obtain ⟨n, hn, hlt⟩ := A069004Cutoff.exists_explicit_row
  exact (Nat.not_le_of_lt hlt) (h.1 n hn)
