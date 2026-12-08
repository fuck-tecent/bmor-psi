import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitSumCompleteIffOdd : (by
    classical
    exact ∀ (n : ℕ) [NeZero n],
      (∀ c : ZMod n, ∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c) ↔ Odd n) := by
  intro n _
  -- A class is a unit iff it is nonzero modulo every prime divisor of n.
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
  constructor
  · intro H
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    have h2 : 2 ∣ n := even_iff_two_dvd.mp hodd
    obtain ⟨a, b, ha, hb, hab⟩ := H 1
    have one2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    have fa := (crit a).mp ha 2 Nat.prime_two h2
    have fb := (crit b).mp hb 2 Nat.prime_two h2
    have := congrArg (ZMod.castHom h2 (ZMod 2)) hab
    rw [map_add, map_one, one2 _ fa, one2 _ fb] at this
    exact absurd this (by decide)
  · intro hodd c
    obtain ⟨m, hm⟩ := hodd
    set h : ZMod n := ((m + 1 : ℕ) : ZMod n) with hh
    have h2 : h * 2 = 1 := by
      have : ((m + 1 : ℕ) * 2 : ℕ) = n + 1 := by omega
      have := congrArg (fun k : ℕ => (k : ZMod n)) this
      simpa [hh, ZMod.natCast_self] using this
    set K := n.factorial with hK
    refine ⟨c * h + 1 - c ^ K, c - (c * h + 1 - c ^ K), ?_, ?_, by ring⟩
    all_goals
      rw [crit]
      intro p hpp hp
      have : Fact p.Prime := ⟨hpp⟩
      set f := ZMod.castHom hp (ZMod p)
      have hp2 : p ≠ 2 := by
        rintro rfl
        omega
      have hη : f h * 2 = 1 := by
        have := congrArg f h2
        rwa [map_mul, map_one, map_ofNat] at this
      have hη0 : f h ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hη; exact zero_ne_one hη
      have hη1 : 1 - f h ≠ 0 := by
        intro h1
        have : f h = 1 := by linear_combination -h1
        rw [this, one_mul] at hη
        have h21 : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hη
        rw [ZMod.natCast_eq_natCast_iff'] at h21
        have hp3 : 3 ≤ p := by
          have := hpp.two_le; omega
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h21
        omega
      have hKpos : 0 < K := Nat.factorial_pos n
      have hdiv : p - 1 ∣ K := by
        have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hp
        exact Nat.dvd_factorial (by have := hpp.two_le; omega) (by omega)
      by_cases hy : f c = 0
      · simp only [map_sub, map_add, map_mul, map_one, map_pow, hy, zero_pow hKpos.ne']
        norm_num
      · have hpow : f c ^ K = 1 := by
          obtain ⟨t, ht⟩ := hdiv
          rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hy, one_pow]
        simp only [map_sub, map_add, map_mul, map_one, map_pow, hpow]
        · first
          | (ring_nf; exact mul_ne_zero hy hη0)
          | (have : f c - (f c * f h + 1 - 1) = f c * (1 - f h) := by ring
             rw [this]; exact mul_ne_zero hy hη1)
