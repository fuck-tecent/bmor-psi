import Mathlib.Data.Nat.Digits.Lemmas

theorem Conjectures.Goldbach.AnfoDigitalTernaryParityVsDecimalCarryLock : (by
  classical
  exact
    (∀ a : ℕ, (Nat.digits 3 a).sum % 2 = a % 2) ∧
    (∀ r a b : ℕ, 1 ≤ r → ¬ (10 ∣ a) → ¬ (10 ∣ b) → a + b = 2 * 10 ^ (2 * r + 1) →
      Odd ((Nat.digits 10 a).sum + (Nat.digits 10 b).sum))) := by
  constructor
  · intro a
    exact (Nat.modEq_digits_sum 2 3 (by decide) a).symm
  have ds (a : ℕ) : (Nat.digits 10 a).sum = a % 10 + (Nat.digits 10 (a/10)).sum := by
    by_cases ha : a = 0
    · simp [ha]
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero ha), List.sum_cons]
  have go (m a b : ℕ) (e : a+b+1 = 2*10^m) :
      (Nat.digits 10 a).sum + (Nat.digits 10 b).sum = 1+9*m := by
    induction m generalizing a b with
    | zero =>
      norm_num at e
      rw [ds a, ds b, show a/10 = 0 by omega, show b/10 = 0 by omega]
      simp only [Nat.digits_zero, List.sum_nil]
      omega
    | succ m ih =>
      rw [pow_succ] at e
      have ht := ih (a/10) (b/10) (by omega)
      rw [ds a, ds b]
      omega
  intro r a b _ ha _ e
  rw [pow_succ] at e
  have t := go (2*r) (a/10) (b/10) (by omega)
  rw [ds a, ds b]
  exact ⟨9*r+5,by omega⟩
