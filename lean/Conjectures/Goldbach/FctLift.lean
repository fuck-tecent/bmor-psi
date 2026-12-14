import Mathlib

theorem Conjectures.Goldbach.FctLift : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    (∀ k : ℕ, ((7 ≤ k ∧ Nat.Prime k) ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 15 ∨ k = 25) → cut 3 k) → ∀ n : ℕ, 7 ≤ n → cut 3 n) := by
  intro cut base n hn
  let good := fun k : ℕ =>
    (7 ≤ k ∧ Nat.Prime k) ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 15 ∨ k = 25
  have small : ∀ m : Fin 37, 7 ≤ m.val → ∃ k : Fin 37, k.val ∣ m.val ∧ good k.val := by
    unfold good
    decide +kernel
  have find : ∀ m : ℕ, 7 ≤ m → ∃ k, k ∣ m ∧ good k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hp : Nat.Prime m
      · exact ⟨m, dvd_refl m, Or.inl ⟨hm, hp⟩⟩
      obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      by_cases h : 7 ≤ a
      · obtain ⟨k, hk, hg⟩ := ih a ha h
        exact ⟨k, dvd_trans hk (hab ▸ Nat.dvd_mul_right a b), hg⟩
      by_cases h' : 7 ≤ b
      · obtain ⟨k, hk, hg⟩ := ih b hb h'
        exact ⟨k, dvd_trans hk (hab ▸ Nat.dvd_mul_left b a), hg⟩
      have h36 : m ≤ 36 := hab ▸ Nat.mul_le_mul (show a ≤ 6 by omega) (show b ≤ 6 by omega)
      obtain ⟨k, hk, hg⟩ := small ⟨m, by omega⟩ hm
      exact ⟨k.val, hk, hg⟩
  obtain ⟨k, ⟨d, hd⟩, hk⟩ := find n hn
  have hpos : d ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  intro x y z hx hy hz hxy hxz hyz he
  rw [hd, Nat.mul_comm k d, pow_mul] at he ⊢
  exact base k hk x y (z^d) hx hy (Nat.one_lt_pow hpos hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) he
