import Conjectures.Goldbach.Anon13Eventual.ApDefs

namespace AP

theorem rec_exists (c v : List ℤ) : ∃ u : ℕ → ℤ, Rec c v u := by
  let step (n : ℕ) (past : ∀ m, m < n → ℤ) : ℤ :=
    if h : n < c.length then v.getD n 0 else
      ∑ i : Fin c.length, c.getD i.val 0 * past (n - c.length + i.val) (by omega)
  let u : ℕ → ℤ := fun n => Nat.strongRecOn n step
  refine ⟨u, ?_, ?_⟩
  · intro i hi
    unfold u
    rw [Nat.strongRecOn_eq step i]
    simp only [step, dite_eq_left hi]
  · intro n
    unfold u
    rw [Nat.strongRecOn_eq step (n + c.length), ← Fin.sum_univ_eq_sum_range]
    simp only [step, dite_eq_right (show ¬ n + c.length < c.length by omega), Nat.add_sub_cancel]

end AP
