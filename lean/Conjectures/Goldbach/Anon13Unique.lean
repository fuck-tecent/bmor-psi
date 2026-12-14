import Mathlib

theorem Conjectures.Goldbach.Anon13Unique : (by
  classical
  exact
    let R := fun (c v : List ℤ) (u : ℕ → ℤ) =>
    (∀ i < c.length, u i = List.getD v i 0) ∧
    (∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, (List.getD c i 0) * u (n+i))
    ∀ (c v : List ℤ) (u w : ℕ → ℤ), 0 < c.length → R c v u → R c v w → u = w) := by
  intro R c v u w _ hu hw
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < c.length
    · exact (hu.1 k hk).trans (hw.1 k hk).symm
    · let n := k - c.length
      have hn : n + c.length = k := Nat.sub_add_cancel (Nat.le_of_not_gt hk)
      rw [← hn, hu.2 n, hw.2 n]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih (n + i) (by omega)]
