import Mathlib

theorem Conjectures.Goldbach.TgfqtMonics : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    ∀ n : ℕ, Set.ncard {f | M n f} = Fintype.card K ^ n) := by
  intro K _ _ q M n
  have e := (Polynomial.monicEquivDegreeLT (R := K) n).trans
    (Polynomial.degreeLTEquiv K n).toEquiv
  exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card, Fintype.card_fun])
