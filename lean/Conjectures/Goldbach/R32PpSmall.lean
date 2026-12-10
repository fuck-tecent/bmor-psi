import Mathlib

theorem Conjectures.Goldbach.R32PpSmall : (by
    classical
    exact (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = 2) ∧
      (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = 4) ∧
      (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = 8) ∧
      ¬ (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = 1) ∧
      ¬ (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = 6)) := by
  refine ⟨⟨2, 1, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 2, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨p, k, hp, hk, hpk⟩
    have h1 : 1 < p ^ k := one_lt_pow' hp.one_lt (by omega : k ≠ 0)
    omega
  · rintro ⟨p, k, hp, hk, hpk⟩
    have h2 : (2 : ℕ) ∣ p :=
      Nat.Prime.dvd_of_dvd_pow (by norm_num) (by rw [hpk]; norm_num)
    have h3 : (3 : ℕ) ∣ p :=
      Nat.Prime.dvd_of_dvd_pow (by norm_num) (by rw [hpk]; norm_num)
    have e2 : p = 2 := (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp h2
    have e3 : p = 3 := (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp h3
    omega
