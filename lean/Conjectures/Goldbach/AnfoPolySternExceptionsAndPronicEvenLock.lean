import Mathlib

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem Conjectures.Goldbach.AnfoPolySternExceptionsAndPronicEvenLock : (by
  classical
  exact
    (¬ ∃ p m : ℕ, p.Prime ∧ p + 2 * m ^ 2 = 5777) ∧
    (¬ ∃ p m : ℕ, p.Prime ∧ p + 2 * m ^ 2 = 5993) ∧
    (∀ k p m : ℕ, 2 ≤ k → p.Prime → p + m * (m + 1) ≠ k * (k + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, m, hp, he⟩
    have hm : m < 55 := by
      by_contra! h
      nlinarith
    have ht : ∀ i : Fin 55, ¬ Nat.Prime (5777 - 2 * i.val ^ 2) := by
      intro i
      fin_cases i <;> norm_num
    apply ht ⟨m, hm⟩
    change Nat.Prime (5777 - 2 * m ^ 2)
    rw [← he, Nat.add_sub_cancel]
    exact hp
  · rintro ⟨p, m, hp, he⟩
    have hm : m < 55 := by
      by_contra! h
      nlinarith
    have ht : ∀ i : Fin 55, ¬ Nat.Prime (5993 - 2 * i.val ^ 2) := by
      intro i
      fin_cases i <;> norm_num
    apply ht ⟨m, hm⟩
    change Nat.Prime (5993 - 2 * m ^ 2)
    rw [← he, Nat.add_sub_cancel]
    exact hp
  · intro k p m hk hp he
    have hmk : m < k := by
      by_contra! h
      nlinarith [hp.pos]
    have h2 : 2 ∣ p := by
      have ev (n : ℕ) : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with h | h
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
        · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
      have hh := ev k
      rw [← he] at hh
      exact (Nat.dvd_add_iff_left (ev m)).mpr hh
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    nlinarith [Nat.mul_le_mul hmk hmk]
