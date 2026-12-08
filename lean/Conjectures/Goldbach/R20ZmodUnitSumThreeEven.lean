import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitSumThreeEven : (by
    classical
    exact ∀ (n : ℕ) [NeZero n], Even n → ∀ c : ZMod n,
      (∃ a b d : ZMod n, IsUnit a ∧ IsUnit b ∧ IsUnit d ∧ a + b + d = c) ↔ ¬ Even c) := by
  have zo : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have key0 : ∀ z : ZMod 2, 1 + z * (z - 1) ≠ 0 ∧ (z + z) - (1 + z * (z - 1)) ≠ 0 := by
    decide
  have zz : ∀ z : ZMod 2, z + z = 0 := by decide
  have one2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  intro n _ hn c₀
  have ep : ∀ c : ZMod n, (∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c) ↔ Even c := by
    intro c
    have crit : ∀ x : ZMod n, IsUnit x ↔
        ∀ p : ℕ, p.Prime → ∀ hp : p ∣ n, ZMod.castHom hp (ZMod p) x ≠ 0 := by
      intro x
      constructor
      · intro hx p hpp hp h0
        have : Fact p.Prime := ⟨hpp⟩
        have := hx.map (ZMod.castHom hp (ZMod p))
        rw [h0] at this
        exact not_isUnit_zero this
      · intro h
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
        by_contra hc
        obtain ⟨p, hpp, hpv, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        apply h p hpp hpn
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
        exact hpv
    have h2 : 2 ∣ n := even_iff_two_dvd.mp hn
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have one2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
      have fa := (crit a).mp ha 2 Nat.prime_two h2
      have fb := (crit b).mp hb 2 Nat.prime_two h2
      have hc := congrArg (ZMod.castHom h2 (ZMod 2)) hab
      rw [map_add, one2 _ fa, one2 _ fb] at hc
      have hc0 : ZMod.castHom h2 (ZMod 2) c = 0 := by rw [← hc]; decide
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc0
      obtain ⟨j, hj⟩ := hc0
      refine ⟨(j : ZMod n), ?_⟩
      rw [← ZMod.natCast_zmod_val c, hj]
      push_cast; ring
    · rintro ⟨k, rfl⟩
      set K := n.factorial with hK
      have hKpos : 0 < K := Nat.factorial_pos n
      refine ⟨1 + k ^ K * (k - 1), (k + k) - (1 + k ^ K * (k - 1)), ?_, ?_, by ring⟩
      all_goals
        rw [crit]
        intro p hpp hp
        have : Fact p.Prime := ⟨hpp⟩
        set f := ZMod.castHom hp (ZMod p)
        by_cases hp2 : p = 2
        · subst hp2
          have key : ∀ y : ZMod 2, 1 + y ^ K * (y - 1) ≠ 0 ∧
              (y + y) - (1 + y ^ K * (y - 1)) ≠ 0 := by
            intro y
            obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
            have hy : y ^ (K' + 1) = y := by
              rcases zo y with rfl | rfl <;> simp
            rw [hK', hy]
            exact key0 y
          simp only [map_sub, map_add, map_mul, map_one, map_pow]
          first | exact (key (f k)).1 | exact (key (f k)).2
        · have hdiv : p - 1 ∣ K := by
            have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hp
            exact Nat.dvd_factorial (by have := hpp.two_le; omega) (by omega)
          by_cases hy : f k = 0
          · simp only [map_sub, map_add, map_mul, map_one, map_pow, hy, zero_pow hKpos.ne']
            norm_num
          · have hpow : f k ^ K = 1 := by
              obtain ⟨t, ht⟩ := hdiv
              rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hy, one_pow]
            simp only [map_sub, map_add, map_mul, map_one, map_pow, hpow]
            ring_nf
            exact hy
  have h2 : 2 ∣ n := even_iff_two_dvd.mp hn
  set f := ZMod.castHom h2 (ZMod 2) with hf
  have evc : ∀ x : ZMod n, Even x ↔ f x = 0 := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      rw [map_add]
      exact zz (f j)
    · intro hx
      rw [hf, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨j, hj⟩ := hx
      refine ⟨(j : ZMod n), ?_⟩
      rw [← ZMod.natCast_zmod_val x, hj]
      push_cast; ring
  have unit1 : ∀ x : ZMod n, IsUnit x → f x = 1 := by
    intro x hx
    apply one2
    intro h0
    have := hx.map f
    rw [h0] at this
    exact not_isUnit_zero this
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, rfl⟩ hev
    rw [evc, map_add, map_add, unit1 a ha, unit1 b hb, unit1 d hd] at hev
    exact absurd hev (by decide)
  · intro hne
    rw [evc] at hne
    have hc1 : Even (c₀ - 1) := by
      rw [evc, map_sub, map_one, one2 _ hne]
      decide
    obtain ⟨a, b, ha, hb, hab⟩ := (ep (c₀ - 1)).mpr hc1
    exact ⟨a, b, 1, ha, hb, isUnit_one, by rw [hab]; ring⟩
