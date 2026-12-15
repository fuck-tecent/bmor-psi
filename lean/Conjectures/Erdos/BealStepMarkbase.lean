import Mathlib

theorem Conjectures.Erdos.BealStepMarkbase : ((let mark := fun n : ℕ => n = 4 ∨ (Nat.Prime n ∧ 3 ≤ n); ∀ x a : ℕ, 1 < x → 3 ≤ a → ∃ u d : ℕ, 1 < u ∧ mark d ∧ d ∣ a ∧ u^d = x^a ∧ u.primeFactors = x.primeFactors)) := by
  intro mark x a hx ha
  have hex : ∃ d : ℕ, mark d ∧ d ∣ a := by
    by_cases hodd : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ a
    · rcases hodd with ⟨p, hp, hp3, hpa⟩
      exact ⟨p, Or.inr ⟨hp, hp3⟩, hpa⟩
    · refine ⟨4, Or.inl rfl, ?_⟩
      by_contra h4
      have h2dvd : 2 ∣ a := by
        have hp := Nat.minFac_prime (by omega : a ≠ 1)
        have hdvd := Nat.minFac_dvd a
        by_contra h2
        have hge3 : 3 ≤ a.minFac := by
          have := hp.two_le
          have hne2 : a.minFac ≠ 2 := fun he => h2 (he ▸ hdvd)
          omega
        exact hodd ⟨a.minFac, hp, hge3, hdvd⟩
      rcases h2dvd with ⟨m, rfl⟩
      have hm_ge2 : 2 ≤ m := by omega
      have hmp := Nat.minFac_prime (by omega : m ≠ 1)
      have hmdvd := Nat.minFac_dvd m
      have hne2 : m.minFac ≠ 2 := by
        intro he
        have h2m : 2 ∣ m := he ▸ hmdvd
        rcases h2m with ⟨t, rfl⟩
        exact h4 ⟨t, by ring⟩
      have hge3 : 3 ≤ m.minFac := by
        have := hmp.two_le
        omega
      exact hodd ⟨m.minFac, hmp, hge3, dvd_mul_of_dvd_right hmdvd 2⟩
  rcases hex with ⟨d, hmd, hda⟩
  rcases hda with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  refine ⟨x ^ q, d, ?_, hmd, ⟨q, hq⟩, ?_, ?_⟩
  · exact one_lt_pow₀ hx (Nat.ne_of_gt hq_pos)
  · rw [← Nat.pow_mul, Nat.mul_comm, ← hq]
  · exact Nat.primeFactors_pow x (Nat.ne_of_gt hq_pos)
