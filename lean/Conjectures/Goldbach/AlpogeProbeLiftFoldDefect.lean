import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftFoldDefect : (by
  classical
  exact
    ∀ N k : ℕ, 1 ≤ k →
      ((Finset.range (2^k)).filter fun x => (2*x) % (2^k) = N % (2^k) ∧ Odd x).card =
        if k = 1 then (if Even N then 1 else 0) else (if N % 4 = 2 then 2 else 0)) := by
  classical
  intro N k hk
  by_cases hk1 : k = 1
  · subst hk1
    simp only [↓reduceIte]
    have hset : (Finset.range (2 ^ 1)).filter (fun x => (2 * x) % (2 ^ 1) = N % (2 ^ 1) ∧ Odd x) =
        if Even N then {1} else ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, pow_one]
      split_ifs with hN
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hx, _, hodd⟩; rcases hodd with ⟨m, rfl⟩; omega
        · rintro rfl
          refine ⟨by omega, ?_, ⟨0, by omega⟩⟩
          rcases hN with ⟨m, rfl⟩; omega
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hx, hmod, hodd⟩
        have hNodd : N % 2 = 1 := by
          by_contra h
          exact hN ⟨N / 2, by omega⟩
        omega
    rw [hset]
    split_ifs <;> simp
  · simp only [hk1, ↓reduceIte]
    have hk2 : 2 ≤ k := by omega
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h4dvd : 4 ∣ 2 ^ k := by
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
        ring
      exact ⟨2 ^ (k - 2), this⟩
    have hpos : 0 < 2 ^ (k - 1) := by positivity
    have h2div : 2 ∣ 2 ^ (k - 1) := by
      have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        ring
      exact ⟨2 ^ (k - 2), this⟩
    by_cases hN4 : N % 4 = 2
    · simp only [hN4, ↓reduceIte]
      let r : ℕ := (N % 2 ^ k) / 2
      have hNmod_even : (N % 2 ^ k) % 2 = 0 := by
        have h1 : (N % 2 ^ k) % 4 = N % 4 := Nat.mod_mod_of_dvd N h4dvd
        omega
      have hr_lt : r < 2 ^ (k - 1) := by
        have hlt : N % 2 ^ k < 2 ^ k := Nat.mod_lt N (by positivity)
        dsimp only [r]; omega
      have hr_odd : Odd r := by
        have h1 : (N % 2 ^ k) % 4 = N % 4 := Nat.mod_mod_of_dvd N h4dvd
        exact ⟨r / 2, by dsimp only [r]; omega⟩
      have hset : (Finset.range (2 ^ k)).filter (fun x => (2 * x) % (2 ^ k) = N % (2 ^ k) ∧ Odd x) =
          {r, r + 2 ^ (k - 1)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hmod, _⟩
          by_cases hlt : x < 2 ^ (k - 1)
          · left
            have : (2 * x) % (2 ^ k) = 2 * x := Nat.mod_eq_of_lt (by omega)
            dsimp only [r]; omega
          · right
            have : 2 * x = (2 * (x - 2 ^ (k - 1))) + 2 ^ k := by omega
            have h2 : (2 * x) % (2 ^ k) = 2 * (x - 2 ^ (k - 1)) := by
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [r]; omega
        · rintro (rfl | rfl)
          · refine ⟨by omega, ?_, hr_odd⟩
            rw [Nat.mod_eq_of_lt (by omega)]
            dsimp only [r]; omega
          · refine ⟨by omega, ?_, ?_⟩
            · have : 2 * (r + 2 ^ (k - 1)) = 2 * r + 2 ^ k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              dsimp only [r]; omega
            · rcases hr_odd with ⟨a, ha⟩
              rcases h2div with ⟨b, hb⟩
              exact ⟨a + b, by omega⟩
      rw [hset, Finset.card_pair (by omega)]
    · simp only [hN4, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hcond
      rcases hcond with ⟨hmod, ⟨m, rfl⟩⟩
      have h1 : ((2 * (2 * m + 1)) % 2 ^ k) % 4 = (2 * (2 * m + 1)) % 4 :=
        Nat.mod_mod_of_dvd _ h4dvd
      have h2 : (N % 2 ^ k) % 4 = N % 4 := Nat.mod_mod_of_dvd N h4dvd
      omega
