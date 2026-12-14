import Mathlib

theorem Conjectures.Goldbach.C2portLocal : (by
  classical
  exact
    let surv := fun (x : ℝ) (b : Prop) => 1-(if b then 1 else 2)/x
    ∀ (k : Type) [Field k] [Fintype k] (a b : k), (((Finset.univ \ ({a,b} : Finset k)).card : ℝ) / Fintype.card k) = surv (Fintype.card k) (a=b)) := by
  intro surv k _ _ a b
  classical
  have hpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast (Fintype.card_pos (α := k))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  by_cases hab : a = b
  · have hc : ({a,b} : Finset k).card = 1 := by simp [hab]
    rw [hc, Nat.cast_sub (by have := Fintype.card_pos (α := k); omega : 1 ≤ Fintype.card k)]
    simp [hab, surv]
    field_simp
  · have hc : ({a,b} : Finset k).card = 2 := Finset.card_pair hab
    rw [hc, Nat.cast_sub (by have := Fintype.one_lt_card (α := k); omega : 2 ≤ Fintype.card k)]
    simp [hab, surv]
    field_simp
