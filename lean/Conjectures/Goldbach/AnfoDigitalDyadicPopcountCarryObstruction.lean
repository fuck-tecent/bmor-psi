import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Digits.Lemmas

theorem Conjectures.Goldbach.AnfoDigitalDyadicPopcountCarryObstruction : (by
  classical
  exact
    (∀ m a b : ℕ, 2 ≤ m → Odd a → Odd b → a + b = 2 ^ m →
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum = m + 1) ∧
    (∀ k a b : ℕ, 1 ≤ k → Odd a → Odd b → a + b = 2 ^ (2 * k + 1) →
      ¬ (Even (Nat.digits 2 a).sum ∧ Odd (Nat.digits 2 b).sum)) ∧
    (∀ k a b : ℕ, 1 ≤ k → Odd a → Odd b → a + b = 2 ^ (2 * k) →
      ¬ (Even (Nat.digits 2 a).sum ∧ Even (Nat.digits 2 b).sum) ∧
      ¬ (3 ≤ (Nat.digits 2 a).sum ∧ ((Nat.digits 2 a).sum).Prime ∧
         3 ≤ (Nat.digits 2 b).sum ∧ ((Nat.digits 2 b).sum).Prime))) := by
  have ds (a : ℕ) : (Nat.digits 2 a).sum = a % 2 + (Nat.digits 2 (a/2)).sum := by
    by_cases ha : a = 0
    · simp [ha]
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero ha), List.sum_cons]
  have go (m a b : ℕ) (e : a+b+1 = 2^m) :
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum = m := by
    induction m generalizing a b with
    | zero =>
      rw [pow_zero] at e
      simp [show a = 0 by omega,show b = 0 by omega]
    | succ m ih =>
      rw [pow_succ] at e
      have ht := ih (a/2) (b/2) (by omega)
      rw [ds a, ds b]
      omega
  have aux (m a b : ℕ) (hm : 2 ≤ m) (ha : Odd a) (hb : Odd b) (e : a+b = 2^m) :
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum = m+1 := by
    obtain ⟨a',ha⟩ := ha
    obtain ⟨b',hb⟩ := hb
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ] at e
      have t := go m (a/2) (b/2) (by omega)
      rw [ds a,ds b]
      omega
  refine ⟨aux,?_,?_⟩
  · intro k a b hk ha hb e
    have h := aux (2*k+1) a b (by omega) ha hb e
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    omega
  · intro k a b hk ha hb e
    have h := aux (2*k) a b (by omega) ha hb e
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      omega
    · rintro ⟨hx,px,hy,py⟩
      obtain ⟨x,ex⟩ := px.odd_of_ne_two (by omega)
      obtain ⟨y,ey⟩ := py.odd_of_ne_two (by omega)
      omega
