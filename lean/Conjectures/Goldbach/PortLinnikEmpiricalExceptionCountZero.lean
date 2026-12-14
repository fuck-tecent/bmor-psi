import Mathlib

theorem Conjectures.Goldbach.PortLinnikEmpiricalExceptionCountZero : (by
  classical
  exact
    let goldbach : ℕ → Prop := fun N =>
        Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
    let empirical : Prop :=
      ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → goldbach N
    let exceptional : ℝ → ℕ := fun X =>
      ((Finset.range (Nat.floor X + 1)).filter
        (fun N => 4 ≤ N ∧ Even N ∧ ¬ goldbach N)).card
    show Prop from empirical →
      ∀ X : ℝ, X ≤ ((4 * 10 ^ 18 : ℕ) : ℝ) → exceptional X = 0) := by
  classical
  dsimp only
  intro h X hX
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hr, h₄, he, hbad⟩ := Finset.mem_filter.mp hn
  have hf := Nat.floor_mono hX
  rw [Nat.floor_natCast] at hf
  exact hbad (h n h₄ ((Nat.le_of_lt_succ (Finset.mem_range.mp hr)).trans hf) he)
