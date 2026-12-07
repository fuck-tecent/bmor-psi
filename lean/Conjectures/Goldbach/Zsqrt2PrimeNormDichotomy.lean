import Mathlib

theorem Conjectures.Goldbach.Zsqrt2PrimeNormDichotomy : (by
    classical
    exact ∀ z : Zsqrtd 2, Prime z →
      z.norm.natAbs.Prime ∨ ∃ p : ℕ, p.Prime ∧ z.norm.natAbs = p ^ 2) := by
  intro z hz
  -- Two is not the square of an integer, so only zero has norm zero.
  have hns : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
    intro n h
    have h1 : -2 < n := by nlinarith
    have h2 : n < 2 := by nlinarith
    interval_cases n <;> norm_num at h
  have hn0 : z.norm.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    intro h
    exact hz.ne_zero ((Zsqrtd.norm_eq_zero hns z).mp h)
  -- z divides the absolute value of its norm.
  have hzdvd : z ∣ ((z.norm.natAbs : ℕ) : Zsqrtd 2) := by
    have h1 : z ∣ ((z.norm : ℤ) : Zsqrtd 2) := ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩
    have h2 : z.norm ∣ ((z.norm.natAbs : ℕ) : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have h3 := map_dvd (Int.castRingHom (Zsqrtd 2)) h2
    simp only [eq_intCast, Int.cast_natCast] at h3
    exact h1.trans h3
  -- A prime element dividing a nonzero natural number divides a rational prime.
  have hfind : ∀ m : ℕ, m ≠ 0 → z ∣ (m : Zsqrtd 2) →
      ∃ p : ℕ, p.Prime ∧ z ∣ (p : Zsqrtd 2) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih hm hzm
    by_cases h1 : m = 1
    · subst h1
      rw [Nat.cast_one] at hzm
      exact absurd (isUnit_of_dvd_one hzm) hz.not_isUnit
    · have hp := Nat.minFac_prime h1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hk
        exact hm hk
      have hklt : k < m := by
        have h2 := hp.two_le
        have h3 : 0 < k := Nat.pos_of_ne_zero hk0
        nlinarith
      rw [hk, Nat.cast_mul] at hzm
      rcases hz.dvd_or_dvd hzm with h | h
      · exact ⟨_, hp, h⟩
      · exact ih k hklt hk0 h
  obtain ⟨p, hp, w, hw⟩ := hfind _ hn0 hzdvd
  -- Taking norms in p = z * w gives |N z| * |N w| = p ^ 2.
  have hnorm : z.norm * w.norm = (p : ℤ) * p := by
    have h1 := Zsqrtd.norm_natCast (d := 2) p
    rw [hw, Zsqrtd.norm_mul] at h1
    exact h1
  have hnat : z.norm.natAbs * w.norm.natAbs = p ^ 2 := by
    have h1 := congrArg Int.natAbs hnorm
    simpa [Int.natAbs_mul, sq] using h1
  obtain ⟨m, hm, hmeq⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, hnat.symm⟩
  interval_cases m
  · rw [pow_zero] at hmeq
    exact absurd (Zsqrtd.norm_eq_one_iff.mp hmeq) hz.not_isUnit
  · left
    rw [hmeq, pow_one]
    exact hp
  · right
    exact ⟨p, hp, hmeq⟩
