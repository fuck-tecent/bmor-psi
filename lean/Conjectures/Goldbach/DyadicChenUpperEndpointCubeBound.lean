import Mathlib

theorem Conjectures.Goldbach.DyadicChenUpperEndpointCubeBound : (by
  classical
  exact
    ∀ k : ℕ, 6≤k →
      let H : ℕ := 2^k
      let z := ⌈Real.rpow (H : ℝ) (1/3 : ℝ)⌉₊
      let u := if 3∣k then z+1 else z
      H<u^3 ∧
        ∀ m a : ℕ,
          m.primeFactors.filter (fun p => a≤p ∧ p<u) =
          m.primeFactors.filter (fun p => a≤p ∧ p<z)) := by
  classical
  intro k hk
  dsimp only
  -- ceiling of a cube root of an exact cube
  have hceil : ∀ j : ℕ, ⌈(((2^(3*j) : ℕ)) : ℝ) ^ (1/3:ℝ)⌉₊ = 2^j := by
    intro j
    have hxnat : (2:ℕ)^(3*j) = (2^j)^3 := by
      rw [mul_comm 3 j, pow_mul]
    have hx : (((2^(3*j) : ℕ)) : ℝ) = ((2^j : ℕ) : ℝ)^3 := by
      rw [hxnat]
      push_cast
      ring
    rw [hx]
    have hstep : ((((2^j:ℕ):ℝ)^3) ^ (1/3:ℝ))^3 = ((2^j:ℕ):ℝ)^3 := by
      have h := Real.rpow_inv_natCast_pow (x := ((2^j:ℕ):ℝ)^3) (n := 3)
        (by positivity) (by norm_num)
      simpa [one_div] using h
    have hval : (((2^j:ℕ):ℝ)^3) ^ (1/3:ℝ) = ((2^j:ℕ):ℝ) :=
      (pow_left_inj₀ (Real.rpow_nonneg (by positivity) _) (by positivity)
        (by norm_num : (3:ℕ) ≠ 0)).mp hstep
    rw [hval]
    exact Nat.ceil_natCast _
  set z : ℕ := ⌈(((2^k : ℕ)) : ℝ) ^ (1/3:ℝ)⌉₊ with hzdef
  have hle : (((2^k : ℕ)) : ℝ) ^ (1/3:ℝ) ≤ (z:ℝ) := by
    rw [hzdef]
    exact Nat.le_ceil _
  have hcube : ((2^k : ℕ) : ℝ) ≤ (z:ℝ)^3 := by
    have h3 : ((((2^k:ℕ)):ℝ) ^ (1/3:ℝ))^3 = (((2^k:ℕ)):ℝ) := by
      have h := Real.rpow_inv_natCast_pow (x := (((2^k:ℕ)):ℝ)) (n := 3)
        (by positivity) (by norm_num)
      simpa [one_div] using h
    calc ((2^k:ℕ) : ℝ) = ((((2^k:ℕ)):ℝ) ^ (1/3:ℝ))^3 := h3.symm
      _ ≤ (z:ℝ)^3 := pow_le_pow_left₀ (by positivity) hle 3
  have hnat : 2^k ≤ z^3 := by
    exact_mod_cast hcube
  constructor
  · by_cases h3 : 3 ∣ k
    · simp only [if_pos h3]
      have hlt : z^3 < (z+1)^3 := Nat.pow_lt_pow_left (Nat.lt_succ_self z) (by norm_num)
      exact lt_of_le_of_lt hnat hlt
    · simp only [if_neg h3]
      rcases Nat.lt_or_ge (2^k) (z^3) with h | h
      · exact h
      · exfalso
        have heq : z^3 = 2^k := le_antisymm h hnat
        have h1 : (z^3).factorization 2 = 3 * z.factorization 2 := by
          rw [Nat.factorization_pow]
          simp [Finsupp.smul_apply, smul_eq_mul]
        have h2 : (2^k).factorization 2 = k := by
          rw [Nat.factorization_pow, Nat.Prime.factorization (by norm_num : Nat.Prime 2)]
          simp [Finsupp.smul_apply, smul_eq_mul]
        have hk3 : 3 ∣ k := by
          refine ⟨z.factorization 2, ?_⟩
          calc k = (2^k).factorization 2 := h2.symm
            _ = (z^3).factorization 2 := by rw [heq]
            _ = 3 * z.factorization 2 := h1
        exact h3 hk3
  · intro m a
    by_cases h3 : 3 ∣ k
    · have hkm : 3 * (k/3) = k := by omega
      have hzv : z = 2^(k/3) := by
        have h := hceil (k/3)
        rw [hkm] at h
        rw [hzdef]
        exact h
      have hzp : ¬ Nat.Prime z := by
        rw [hzv]
        intro hp
        have hd : 2 ∣ 2^(k/3) := dvd_pow_self 2 (by omega)
        have h2eq : 2^(k/3) = 2 := (hp.dvd_iff_eq (by norm_num : (2:ℕ) ≠ 1)).mp hd
        have h4 : (2:ℕ)^2 ≤ 2^(k/3) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hge : 4 ≤ 2^(k/3) := by simpa using h4
        omega
      simp only [if_pos h3]
      apply Finset.filter_congr
      intro p hp
      have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      constructor
      · rintro ⟨h1, h2⟩
        have hle' : p ≤ z := Nat.lt_succ_iff.mp h2
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact ⟨h1, hlt⟩
        · exact absurd (heq ▸ hpp) hzp
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    · simp only [if_neg h3]
