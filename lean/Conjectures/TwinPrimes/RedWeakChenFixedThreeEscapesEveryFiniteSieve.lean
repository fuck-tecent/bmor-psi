import Mathlib

theorem Conjectures.TwinPrimes.RedWeakChenFixedThreeEscapesEveryFiniteSieve : (∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
  ∃ A M : ℕ, 3 ≤ A ∧ 0 < M ∧ ∀ k : ℕ,
    let q := A+k*M
    (¬ q.Prime) ∧ (¬ (3*q-2).Prime) ∧ (∀ l ∈ S, (¬ l ∣ q) ∧ (¬ l ∣ 3*q-2))) := by
  intro S hS
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ∏ l ∈ S, l := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    exact Finset.prod_pos fun l hl => (hS l hl).pos
  have hlB : ∀ l ∈ S, l ∣ B := fun l hl => by
    rw [hB]
    exact Finset.dvd_prod_of_mem _ hl
  have hP : 0 < B * (B + 1) * (3 * B + 1) := by positivity
  refine ⟨B + 1 + B * (B + 1) * (3 * B + 1), B * (B + 1) * (3 * B + 1), by omega, hP, ?_⟩
  intro k
  dsimp only
  have e1 : B + 1 + B * (B + 1) * (3 * B + 1) + k * (B * (B + 1) * (3 * B + 1)) =
      (B + 1) * (1 + (k + 1) * (B * (3 * B + 1))) := by ring
  have e2 : B + 1 + B * (B + 1) * (3 * B + 1) + k * (B * (B + 1) * (3 * B + 1)) =
      B * (1 + (k + 1) * ((B + 1) * (3 * B + 1))) + 1 := by ring
  have e3 : 3 * (B + 1 + B * (B + 1) * (3 * B + 1) + k * (B * (B + 1) * (3 * B + 1))) - 2 =
      (3 * B + 1) * (1 + 3 * (k + 1) * (B * (B + 1))) := by
    rw [Nat.sub_eq_iff_eq_add (by omega)]
    ring
  have e4 : 3 * (B + 1 + B * (B + 1) * (3 * B + 1) + k * (B * (B + 1) * (3 * B + 1))) - 2 =
      B * (3 + 3 * (k + 1) * ((B + 1) * (3 * B + 1))) + 1 := by
    rw [e3]
    ring
  have hpos1 : 0 < (k + 1) * (B * (3 * B + 1)) := by positivity
  have hpos2 : 0 < 3 * (k + 1) * (B * (B + 1)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [e3]
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro l hl
    have hlp := hS l hl
    have hl1 : ¬ l ∣ 1 := fun h => hlp.one_lt.ne' (Nat.dvd_one.mp h)
    constructor
    · rw [e2]
      intro h
      exact hl1 ((Nat.dvd_add_right (dvd_mul_of_dvd_left (hlB l hl) _)).mp h)
    · rw [e4]
      intro h
      exact hl1 ((Nat.dvd_add_right (dvd_mul_of_dvd_left (hlB l hl) _)).mp h)
