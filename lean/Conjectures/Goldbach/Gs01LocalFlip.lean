import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs01LocalFlip : (by
  classical
  exact
    ∀ A : Finset ℕ, ∀ x ∉ A,
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      (R (insert x A)).card + (if x+1 ∈ A then 1 else 0) + (if 0 < x ∧ x-1 ∈ A then 1 else 0) = (R A).card + 1) := by
  classical
  intro A x hx R
  have same : (R (insert x A)).erase x = (R A).erase (x+1) := by
    ext y
    by_cases h : y = x
    · subst y
      simp [R, hx]
    by_cases k : y = x+1
    · subst y
      simp [R]
    by_cases z : y = 0
    · subst y
      simp [R, h]
    have p : y-1 ≠ x := by omega
    simp [R, h, k, p]
  have right : x+1 ∈ R A ↔ x+1 ∈ A := by
    simp [R, hx]
  have left : x ∈ R (insert x A) ↔ ¬ (0 < x ∧ x-1 ∈ A) := by
    by_cases z : x = 0
    · subst x
      simp [R]
    have p : x-1 ≠ x := by omega
    have q : 0 < x := by omega
    simp [R, z, p, q]
  have count (S : Finset ℕ) (a : ℕ) :
      (S.erase a).card + (if a ∈ S then 1 else 0) = S.card := by
    by_cases ha : a ∈ S
    · rw [if_pos ha, Finset.card_erase_add_one ha]
    · rw [if_neg ha, Finset.erase_eq_of_notMem ha, Nat.add_zero]
  have hn := count (R (insert x A)) x
  have ho := count (R A) (x+1)
  rw [same, if_congr left rfl rfl] at hn
  rw [if_congr right rfl rfl] at ho
  by_cases h : 0 < x ∧ x-1 ∈ A
  · rw [if_neg (not_not.mpr h)] at hn
    rw [if_pos h]
    omega
  · rw [if_pos h] at hn
    rw [if_neg h]
    omega
