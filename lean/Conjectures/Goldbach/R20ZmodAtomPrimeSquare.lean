import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units

theorem Conjectures.Goldbach.R20ZmodAtomPrimeSquare : (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime] (a : ZMod (p ^ 2)),
      Irreducible a ↔ a ≠ 0 ∧ (p : ZMod (p ^ 2)) ∣ a) := by
  intro p hp a
  have hpp : p.Prime := hp.out
  have hnotu : ¬ IsUnit (p : ZMod (p ^ 2)) :=
    ZMod.prime_natCast_not_isUnit_pow hpp (by omega)
  have hchar : ∀ x : ZMod (p ^ 2), ¬ IsUnit x ↔ (p : ZMod (p ^ 2)) ∣ x := by
    intro x
    constructor
    · intro hnx
      obtain ⟨d, hd, u, hu, rfl⟩ := ZMod.eq_unit_mul_divisor x
      rw [Nat.dvd_prime_pow hpp] at hd
      rcases hd with ⟨k, hk, rfl⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exfalso
        apply hnx
        simpa using hu
      · refine ⟨u, ?_⟩
        simp [mul_comm]
      · simp
    · rintro ⟨y, rfl⟩ hxy
      exact hnotu (isUnit_of_mul_isUnit_left hxy)
  constructor
  · intro ha
    refine ⟨?_, (hchar a).mp ha.not_isUnit⟩
    intro ha0
    subst ha0
    have hmul : (0 : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      have hp2 : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        rw [← sq]
        exact ZMod.natCast_self (p ^ 2)
      simpa [Nat.cast_mul] using hp2.symm
    rcases ha.isUnit_or_isUnit hmul with h | h <;> exact hnotu h
  · rintro ⟨ha0, hpa⟩
    refine ⟨(hchar a).mpr hpa, ?_⟩
    intro b c hbc
    by_contra! hnon
    obtain ⟨b', hb'⟩ := (hchar b).mp hnon.1
    obtain ⟨c', hc'⟩ := (hchar c).mp hnon.2
    apply ha0
    rw [hbc, hb', hc']
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      have h : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        rw [← sq]
        exact ZMod.natCast_self (p ^ 2)
      simpa [Nat.cast_mul] using h
    calc
      (p : ZMod (p ^ 2)) * b' * ((p : ZMod (p ^ 2)) * c')
          = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (b' * c') := by ring
      _ = 0 := by rw [hp2, zero_mul]
