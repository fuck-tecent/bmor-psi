import Mathlib

theorem Conjectures.Cuts.Refute93b44f0a570302ca3daac3cc : ¬ (by
    classical
    exact ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : K),
      (Finset.univ.filter (fun t : K × K × K =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = a)).card =
        if a = 0 then (Fintype.card K - 1) * (Fintype.card K - 2)
        else Fintype.card K ^ 2 - 3 * Fintype.card K + 3) := by
  intro h
  have key := h (ZMod 2) (1 : ZMod 2)
  have hcard :
      (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × ZMod 2 =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = (1 : ZMod 2))).card = 1 := by
    decide
  rw [hcard] at key
  simp at key
-- retry after proxy change
-- retry after migration completion
