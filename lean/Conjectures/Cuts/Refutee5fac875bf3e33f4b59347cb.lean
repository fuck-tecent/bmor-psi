import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part034

/- Adapted from Elias, Conjectures.io, result 32552def-0230-4397-b8ad-a0ea6a0fa66c.
Formal Conjectures, Erdős 789, b95b16ced8e2afdb809f0f4ce26f54d78ed680e5. -/

theorem Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb : ¬ ((
letI := Classical.propDecidable;
let Sep (n m : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n → ∃ B : Finset ℤ, B ⊆ A ∧ m ≤ B.card ∧
    ∀ T : Finset ℤ, T ⊆ B → ∀ S : Finset ℤ, S ⊆ B →
      S.Nonempty → T.Nonempty → (∑ a ∈ T, a) = (∑ b ∈ S, b) → T.card = S.card;
let h (n : ℕ) : ℕ := sSup {m : ℕ | Sep n m};
Asymptotics.IsTheta Filter.atTop (fun n : ℕ ↦ (h n : ℝ)) (fun n : ℕ ↦ Real.sqrt (n : ℝ))
)) := by
  exact sqMNegative
