import Mathlib

theorem Conjectures.Goldbach.OaiDec12A02CongrProbe : (by
  classical
  exact
    ∀ {p s : ℕ} [NeZero s] {x y : ℤ}
        (h : (y : ZMod (p ^ s)) = x), (p : NumberField.RingOfIntegers ℚ) ∣ x - (y : NumberField.RingOfIntegers ℚ)) := by
  intro p s hs x y h
  have h0 : ((x - y : ℤ) : ZMod (p ^ s)) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact h.symm
  have hn : (p ^ s : ℤ) ∣ x - y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hp : (p : ℤ) ∣ p ^ s := by
    have h1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
    have h2 : (p : ℤ) ^ 1 ∣ (p : ℤ) ^ s := pow_dvd_pow (p : ℤ) h1
    simpa using h2
  have hpx : (p : ℤ) ∣ x - y := dvd_trans hp hn
  have hcast : ((p : ℤ) : NumberField.RingOfIntegers ℚ) ∣ ((x - y : ℤ) : NumberField.RingOfIntegers ℚ) :=
    map_dvd (Int.castRingHom (NumberField.RingOfIntegers ℚ)) hpx
  simpa using hcast
