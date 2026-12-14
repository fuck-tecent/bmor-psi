import Mathlib

theorem Conjectures.Goldbach.OaiDec12A01CongrDvd : (by
  classical
  exact
    ∀ {p s : ℕ} {x y : ℤ}
        (h : (y : ZMod (p ^ s)) = x), (p : ℤ) ^ s ∣ x - y) := by
  intro p s x y h
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
