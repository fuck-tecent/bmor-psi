import Mathlib

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
BlueLinnikSubpowerTripleVariance.CycleCellsPrelim (Apache-2.0).
Odd representatives modulo twice the base modulus.
-/

noncomputable section
namespace GBLin.Fiber

variable {Q : ℕ}

def rep (r : ZMod Q) : ℕ := (Q + 2*r.val) % (2*Q)

theorem rep_odd (ho : Odd Q) (r : ZMod Q) : Odd (rep r) := by
  rw [Nat.odd_iff, rep, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 Q)]
  rw [Nat.odd_iff] at ho
  omega

theorem rep_pos (ho : Odd Q) (r : ZMod Q) : 0 < rep r := by
  have h := Nat.odd_iff.mp (rep_odd ho r)
  omega

variable [NeZero Q]

theorem rep_lt (r : ZMod Q) : rep r < 2*Q := by
  have h := NeZero.pos Q
  exact Nat.mod_lt _ (by positivity)

theorem rep_cast (r : ZMod Q) : (rep r : ZMod Q) = 2*r := by
  have h : (Q + 2*r.val) % (2*Q) ≡ Q + 2*r.val [MOD Q] :=
    Nat.mod_mod_of_dvd _ (dvd_mul_left Q 2)
  rw [rep, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_add, ZMod.natCast_self,
    zero_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]

theorem rep_coprime (ho : Odd Q) (r : ZMod Q) :
    (rep r).Coprime (2*Q) ↔ IsUnit r := by
  have h : IsUnit (2 : ZMod Q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr ho)
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, and_iff_right (rep_odd ho r),
    ← ZMod.isUnit_iff_coprime, rep_cast, IsUnit.mul_iff, and_iff_right h]

end GBLin.Fiber
