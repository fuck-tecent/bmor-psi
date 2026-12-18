import Conjectures.Goldbach.FctCube25.SieveDefs

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards
namespace CubeTwentyFive.Sieve

lemma cast_coeff {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ((a % (q:ℤ)).toNat : ZMod q) = (a : ZMod q) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (q:ℤ) ≠ 0)),
      ZMod.intCast_mod]

set_option maxHeartbeats 1200000 in
lemma cast_value {q : ℕ} (hq : 0 < q) (v : Form ℤ) (m n : ℕ) :
    (value (coeff (v.map fun a => (a % (q:ℤ)).toNat) (n % q))
      (m % q + (q - bias % q)) : ZMod q) =
    ((v.eval ((m:ℤ)-bias) n).1 : ZMod q) := by
  have h := congrArg Prod.fst ((intCast_preserves (ZMod q)).eval v ((m:ℤ)-bias) n)
  change ((v.eval ((m:ℤ)-bias) n).1 : ZMod q) =
    ((v.map (Int.cast : ℤ → ZMod q)).eval (((m:ℤ)-bias : ℤ) : ZMod q) n).1 at h
  rw [h]
  simp only [value, coeff, Form.eval, Form.hor10, Form.map,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt bias hq).le, Nat.cast_pow,
    Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_self, Int.cast_sub, Int.cast_natCast,
    cast_coeff hq, nsmul_eq_mul]
  ring

lemma residue_ok {q d : ℕ} (hq : 0 < q) (e : ℤ) (hd : (d : ZMod q) = (e : ZMod q)^5) :
    (residues q).testBit (d % q) := by
  let i := (e % (q:ℤ)).toNat
  have hi : i < q := by
    have := Int.emod_lt_of_pos e (by omega : 0 < (q:ℤ))
    dsimp [i]
    omega
  have he : d % q = i^5 % q := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast q (i^5), Nat.cast_pow, hd]
    rw [show (i : ZMod q) = e from cast_coeff hq _]
  unfold residues
  apply Pair.unionBit hi
  rw [he]
  change (1 <<< (i^5 % q)).testBit _ = true
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

lemma cell_ok {q t n : ℕ} {v : Form ℤ} {c : ℤ} (hq : 0 < q)
    (hc : (v.eval ((t:ℤ)-bias) n).1 = c^5) :
    (cell v q (n % q) (t % q)).testBit (t % q) := by
  let d := value (coeff (v.map fun a => (a % (q:ℤ)).toNat) (n % q))
    (t % q + (q - bias % q))
  have h : (d : ZMod q) = (c : ZMod q)^5 := by
    rw [show (d : ZMod q) = _ from cast_value hq v t n, hc, Int.cast_pow]
  have hd := residue_ok hq c h
  change (((residues q >>> (d % q)) &&& 1) <<< (t % q)).testBit (t % q) = true
  rw [Nat.testBit_shiftLeft, Nat.sub_self, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.add_zero, hd]
  simp

lemma strip_ok {q t n : ℕ} {v : Form ℤ} {c : ℤ} (hq : 0 < q) (ht : t < width)
    (hc : (v.eval ((t:ℤ)-bias) n).1 = c^5) :
    (strip v n q).testBit t := by
  have hw : word v q n < 2^q := by
    have hlo : word v q n ≤ Pair.low q := Nat.and_le_right
    rw [Pair.low_eq] at hlo
    have := Nat.two_pow_pos q
    omega
  have hh : t < q * (width / q + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div width q
    have := Nat.mod_lt width hq
    omega
  rw [strip, Pair.copies_bit hq hw hh]
  change ((grid v q >>> (q*(n % q))) &&& Pair.low q).testBit (t % q) = true
  rw [Nat.testBit_and, Pair.testBit_low (Nat.mod_lt t hq), Bool.and_true, Nat.testBit_shiftRight]
  apply Pair.unionBit (Nat.mod_lt n hq)
  apply Pair.shift_test
  apply Pair.unionBit (Nat.mod_lt t hq)
  exact cell_ok hq hc

end CubeTwentyFive.Sieve
