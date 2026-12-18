import Mathlib

namespace GoldbachBoard

open Finset

def hitMask (e : ℕ) : ℕ :=
  ((1 <<< (32 * 2 ^ e)) - 1) / (2 ^ 32 - 1)

def hits (e x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j total => total + (((x >>> j) &&& hitMask e) % (2 ^ 32 - 1))) 32

private def laneMask : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 2 ^ 32 * laneMask n

private theorem laneMask_mul (n : ℕ) :
    (2 ^ 32 - 1) * laneMask n + 1 = 2 ^ (32 * n) := by
  induction n with
  | zero => simp [laneMask]
  | succ n ih =>
    rw [laneMask, Nat.mul_succ, pow_add, ← ih]
    change 4294967295 * (1 + 4294967296 * laneMask n) + 1 =
      (4294967295 * laneMask n + 1) * 4294967296
    ring

private theorem hitMask_eq (e : ℕ) : hitMask e = laneMask (2 ^ e) := by
  rw [hitMask, Nat.shiftLeft_eq, one_mul, ← laneMask_mul, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide)]

private theorem lane_split (n x : ℕ) :
    x &&& laneMask (n + 1) =
      (x.testBit 0).toNat + 2 ^ 32 * (x / 2 ^ 32 &&& laneMask n) := by
  have hdiv : laneMask (n + 1) / 2 ^ 32 = laneMask n := by
    rw [laneMask, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide), zero_add]
  have hmod : laneMask (n + 1) % 2 ^ 32 = 1 := by
    rw [laneMask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
  have h := Nat.mod_add_div (x &&& laneMask (n + 1)) (2 ^ 32)
  rw [Nat.and_mod_two_pow, hmod, Nat.and_one_is_mod, Nat.mod_mod_of_dvd x (by decide),
    Nat.and_div_two_pow, hdiv] at h
  rw [Nat.toNat_testBit, pow_zero, Nat.div_one]
  exact h.symm

private theorem lane_mod (n x : ℕ) :
    (x &&& laneMask n) ≡ (∑ i ∈ range n, (x.testBit (32 * i)).toNat) [MOD 2 ^ 32 - 1] := by
  induction n generalizing x with
  | zero => simp [laneMask, Nat.ModEq]
  | succ n ih =>
    rw [lane_split, sum_range_succ', add_comm (∑ i ∈ range n, _)]
    have hpow : 2 ^ 32 ≡ 1 [MOD 2 ^ 32 - 1] := by decide
    have h := (hpow.mul (ih (x / 2 ^ 32))).add_left (x.testBit 0).toNat
    simpa only [one_mul, Nat.testBit_div_two_pow, Nat.mul_zero, Nat.mul_succ] using h

private theorem sum_rec_hits (n : ℕ) (f : ℕ → ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun j total => total + f j) n =
      ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]

private theorem hit_lanes_sum (n x : ℕ) :
    (∑ j ∈ range 32, ∑ i ∈ range n, (x.testBit (j + 32 * i)).toNat) =
      ∑ i ∈ range (32 * n), (x.testBit i).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [sum_range_succ (n := n), sum_add_distrib, ih]
    simp_rw [Nat.add_comm _ (32 * n)]

theorem hits_le (e x : ℕ) : hits e x ≤
    ((Finset.range (32 * 2 ^ e)).filter (fun i => x.testBit i = true)).card := by
  have hbool (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  have hcount : (∑ i ∈ range (32 * 2 ^ e), (x.testBit i).toNat) =
      ((range (32 * 2 ^ e)).filter (fun i => x.testBit i = true)).card := by
    simp only [hbool, sum_boole, Nat.cast_id]
  rw [← hcount, ← hit_lanes_sum, hits, hitMask_eq,
    sum_rec_hits 32 (fun j => ((x >>> j) &&& laneMask (2 ^ e)) % (2 ^ 32 - 1))]
  apply sum_le_sum
  intro j _
  have h := lane_mod (2 ^ e) (x >>> j)
  simp only [Nat.testBit_shiftRight] at h
  exact le_trans (le_of_eq h) (Nat.mod_le _ _)

end GoldbachBoard
