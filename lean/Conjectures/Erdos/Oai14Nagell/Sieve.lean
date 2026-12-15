import Conjectures.Erdos.Oai14Nagell.Response
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NagellSieve

def value (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => value x n * x + 1

lemma value_succ (x n : ℕ) : value x (n+1) = value x n * x + 1 := rfl

lemma value_eq (x n : ℕ) : value x n = ∑ i ∈ Finset.range n, x ^ i := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_succ, ih, Finset.sum_mul, Finset.sum_range_succ']
    simp_rw [pow_succ, pow_zero]

lemma value_mod (x d n : ℕ) : Nat.ModEq d (value (x % d) n) (value x n) := by
  induction n with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    rw [value_succ, value_succ]
    exact (ih.mul (show Nat.ModEq d (x % d) x from Nat.mod_mod x d)).add (Nat.ModEq.refl 1)

def review (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => review f n && f n

lemma review_at {f : ℕ → Bool} {d n : ℕ} (h : review f d) (le : n < d) : f n := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [review, Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ le) with a|a
    · exact ih h.1 a
    · exact a.symm ▸ h.2

def row (n p d a b : ℕ) : Bool :=
  review (fun z => a.testBit (z^p % d)) d &&
  review (fun z => !a.testBit (value z n % d) || b.testBit z) d

def tile (d b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 =>
    let v := tile d b k
    v ||| (v * 2^(d*2^k))

lemma shift (a n i : ℕ) : (a*2^n).testBit (i+n) = a.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add]
  rw [Nat.mul_div_mul_right _ _ (by positivity)]

lemma tile_at {x d b k : ℕ} (lt : x < d * 2^k) (hit : b.testBit (x % d)) :
    (tile d b k).testBit x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, mul_one] at lt
    rw [Nat.mod_eq_of_lt lt] at hit
    exact hit
  | succ k ih =>
    rw [tile, Nat.testBit_lor, Bool.or_eq_true]
    by_cases h : x < d * 2^k
    · exact .inl (ih h hit)
    right
    let v := d * 2^k
    obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (show v ≤ x from by omega)
    have hi : i < v := by
      rw [pow_succ, ← mul_assoc] at lt
      change x < v * 2 at lt
      omega
    have m : x % d = i % d := by
      rw [e, add_comm]
      exact Nat.add_mul_mod_self_left i d (2^k)
    rw [m] at hit
    rw [e, add_comm, shift]
    exact ih hi hit

lemma row_at {x n y p : ℕ} (d a b k : ℕ) (pos : 0 < d) (size : 16384 ≤ d*2^k)
    (eqn : (∑ i ∈ Finset.range n, x ^ i) = y ^ p) (lt : x < 16384)
    (cert : row n p d a b) : (tile d b k).testBit x := by
  rw [row, Bool.and_eq_true] at cert
  have h1 := review_at cert.1 (Nat.mod_lt y pos)
  have h2 := review_at cert.2 (Nat.mod_lt x pos)
  have hev : Nat.ModEq d (value (x % d) n) ((y % d)^p) := by
    apply (value_mod x d n).trans
    rw [value_eq, eqn]
    exact ((show Nat.ModEq d (y % d) y from Nat.mod_mod y d).pow p).symm
  change a.testBit ((y % d)^p % d) at h1
  change (!a.testBit (value (x % d) n % d) || b.testBit (x % d)) = true at h2
  rw [show value (x % d) n % d = (y % d)^p % d from hev,h1] at h2
  exact tile_at (lt.trans_le size) h2

lemma both {i x y : ℕ} (a : x.testBit i) (b : y.testBit i) : (x &&& y).testBit i := by
  rw [Nat.testBit_land, a, b]; rfl

lemma impossible {x m : ℕ} (hx : 1 < x) (h : m.testBit x) (sm : m < 4) : False := by
  have e := Nat.testBit_eq_false_of_lt
    (sm.trans_le (show 4 ≤ 2^x from Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ x from hx)))
  rw [e] at h
  contradiction

end NagellSieve
