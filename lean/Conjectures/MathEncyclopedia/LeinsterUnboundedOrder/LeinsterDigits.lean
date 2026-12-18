import Mathlib

namespace SelectionLeinster

open BigOperators

def positionDigit (b x k : ℕ) : ℕ := x / b^k % b

theorem positionDigit_lt {b : ℕ} (hb : 0 < b) (x k : ℕ) :
    positionDigit b x k < b := Nat.mod_lt _ hb

theorem sum_position_digits (b n x : ℕ) (hx : x < b^n) :
    (∑ k ∈ Finset.range n, b^k * positionDigit b x k) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ n ih =>
    have hb : 0 < b := by
      by_contra! h
      have hz : b = 0 := by omega
      simp [hz] at hx
    have hq : x/b < b^n := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [pow_succ] using hx)
    have he (i : ℕ) : positionDigit b x (i+1) = positionDigit b (x/b) i := by
      simp [positionDigit, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [Finset.sum_range_succ']
    have hterm (i : ℕ) : b^(i+1)*positionDigit b x (i+1) =
        b*(b^i*positionDigit b (x/b) i) := by rw [pow_succ,he]; ac_rfl
    simp_rw [hterm]
    rw [← Finset.mul_sum, ih _ hq]
    simp only [positionDigit, pow_zero, Nat.div_one, one_mul]
    simpa only [add_comm] using Nat.mod_add_div x b

def binaryDigit (x t : ℕ) : Bool := decide (positionDigit 2 x t = 1)

theorem binaryDigit_value (x t : ℕ) :
    (if binaryDigit x t then 1 else 0 : ℕ) = positionDigit 2 x t := by
  have h := positionDigit_lt (by decide : 0 < 2) x t
  rcases (show positionDigit 2 x t = 0 ∨ positionDigit 2 x t = 1 by omega) with h0|h1
  · simp [binaryDigit, h0]
  · simp [binaryDigit, h1]

theorem digit_bit_expansion {R T I x : ℕ} (hR : 0 < R) (hB : R ≤ 2^T)
    (hx : x < R^(I+1)) :
    x = ∑ i ∈ Finset.range (I+1), R^i *
      (∑ t ∈ Finset.range T, 2^t * (if binaryDigit (positionDigit R x i) t then 1 else 0)) := by
  simp_rw [binaryDigit_value]
  have h (i : ℕ) : (∑ t ∈ Finset.range T, 2^t * positionDigit 2 (positionDigit R x i) t) =
      positionDigit R x i := sum_position_digits 2 T _ ((positionDigit_lt hR x i).trans_le hB)
  simp_rw [h]
  exact (sum_position_digits R (I+1) x hx).symm

theorem inclusion_switches {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℤ) (u : ι → ℤ) :
    (∑ bits : ι → Bool, ∏ i, if bits i then 1+p*u i else -1) =
      p^(Fintype.card ι) * ∏ i, u i := by
  have hh := Fintype.prod_sum (fun i (b : Bool) => if b then 1+p*u i else -1)
  rw [← hh]
  have h (i : ι) : (∑ b : Bool, if b then 1+p*u i else -1) = p*u i := by
    simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

@[simp] theorem binary_flip_difference (b v w : Bool) :
    (if b ^^ v then 1 else 0 : ℤ) - (if b ^^ w then 1 else 0 : ℤ) =
      (if b then -1 else 1) * ((if v then 1 else 0 : ℤ) - (if w then 1 else 0 : ℤ)) := by
  cases b <;> cases v <;> cases w <;> decide +kernel

end SelectionLeinster
