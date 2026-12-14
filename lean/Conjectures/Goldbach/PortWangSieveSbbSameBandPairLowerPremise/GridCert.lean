import Mathlib

/- GridFeeInts -/
section

/-! Integer grid for the loss from rejected depth-two prefixes.
Marked primes use units of a millionth. The inner coordinate uses
units of one part in 288 million. A zero width denotes an empty range. -/

namespace BB.Fee

def s (i : ℕ) : ℕ := 155000 + 900 * i
def T (i j : ℕ) : ℕ := 288 * (594955 - s i - s j)
def c (i : ℕ) : ℕ := 192 * (245995 - s i)
def dy (i j : ℕ) : ℕ := (T i j / 4 - c i) / 24
def y (i j r : ℕ) : ℕ := c i + r * dy i j
def F (i j r : ℕ) : ℕ := min (288 * (190105 - s i)) (T i j - 4 * y i j r) + 1
def low (i j r : ℕ) : ℕ :=
  max (y i j r) (288 * (403945 - s j) - 3 * (y i j r + dy i j))
def nu (i j r : ℕ) : ℕ :=
  (288*900+1)^2 * (dy i j+1) * F i j r * (2005*F i j r + 9*y i j r) * 288000000
def de (i j r : ℕ) : ℕ :=
  288^2 * s i * s j * (y i j r)^3 * low i j r * 2000

noncomputable def cell (i j r : ℕ) : ℝ :=
  if dy i j = 0 then 0 else (nu i j r : ℝ) / de i j r

end BB.Fee

end

/- GridFeeDefs -/
section

/-! Distribution and price use the moment bound and fee from
Wang2.Tail, restricted to the data needed by the pair grid. -/
open Finset
noncomputable section
namespace BB.Fee

structure Distribution (P : Finset ℕ) (X w : ℕ → ℝ) : Prop where
  nn : ∀ p ∈ P, 0 ≤ w p
  moment : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
    (∑ p ∈ P with a ≤ X p ∧ X p ≤ b, w p * X p) ≤ b - a + 1/10^10

def price (y d : ℝ) : ℝ := (4.01*(d/y)+0.009)/(2*y)

def Bad (s t d : ℝ) (P : Finset ℕ) (X w : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (u : Finset ℕ) : Prop :=
  u ⊆ P ∧ u.card = 2 ∧ 0.155 ≤ s ∧ s ≤ t ∧ t ≤ 0.1901 ∧ d ≤ 0.594955-s-t ∧
    ∃ p q, u = {p,q} ∧ 0.01 ≤ X q ∧ X q ≤ X p ∧
      0.246895 < s + 1.5*X q ∧ 0.404845-t-3*X q ≤ X p ∧
      0 ≤ d-X p-3*X q ∧ d-X p-3*X q ≤ 0.190105-s ∧
      f u ≤ w p * w q * price (X q) (d-X p-3*X q)

def markMem (i : ℕ) (a : ℝ) : Prop := (s i:ℝ)/10^6 ≤ a ∧ a ≤ ((s i:ℝ)+900)/10^6
def yMem (i j r : ℕ) (a : ℝ) : Prop :=
  (y i j r:ℝ)/288000000 ≤ a ∧ a ≤ ((y i j r:ℝ)+dy i j)/288000000

end BB.Fee
end

end

/- GridCert -/
section

/-!
Each active cell is rounded up in units of ten to the minus thirteen.
The two outer indices are ordered. The last sum runs through the
twenty-four equal subdivisions of the remaining interval.
-/

open Finset
namespace BB.Fee

private def up (n d : ℕ) := (10^13 * n + d - 1) / d

private def tick (i j r : ℕ) : ℕ :=
  if dy i j = 0 then 0 else up (nu i j r) (de i j r)

private lemma up_bound (n d : ℕ) : (n:ℝ) / d ≤ (up n d : ℝ) / 10^13 := by
  by_cases hd : d = 0
  · subst d; norm_num [up]
  have h := Nat.lt_mul_div_succ (10^13 * n + d - 1) (Nat.pos_of_ne_zero hd)
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' : 10^13 * n ≤ d * up n d := by unfold up; omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (d:ℝ)]
  exact_mod_cast h'

private lemma tick_bound (i j r : ℕ) :
    cell i j r ≤ (tick i j r : ℝ) / 10^13 := by
  unfold cell tick
  split
  · simp
  exact up_bound _ _

private def foldN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => foldN f n + f n

private lemma foldN_bound {n : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ}
    (h : ∀ i, f i ≤ (g i : ℝ) / 10^13) :
    (∑ i ∈ range n, f i) ≤ (foldN g n : ℝ) / 10^13 := by
  induction n with
  | zero => simp [foldN]
  | succ n ih =>
    rw [sum_range_succ, foldN, Nat.cast_add, add_div]
    exact add_le_add ih (h n)

private def total : ℕ :=
  foldN (fun i => foldN (fun j => foldN (tick i (i+j)) 24) (39-i)) 39

private theorem exact_total : total = 50234076810 := by decide +kernel

theorem grid_cert :
    (∑ i ∈ range 39, ∑ j ∈ Ico i 39, ∑ r ∈ range 24, cell i j r) ≤ 0.00505 := by
  simp_rw [sum_Ico_eq_sum_range]
  refine le_trans (b := (total : ℝ) / 10^13) ?_ ?_
  · exact foldN_bound fun i => foldN_bound fun j => foldN_bound (tick_bound i (i+j))
  · rw [exact_total]
    norm_num

end BB.Fee

end
