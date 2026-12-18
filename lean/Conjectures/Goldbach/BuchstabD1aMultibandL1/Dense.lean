import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold
/- Adapted from the Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold, Apache-2.0. -/
open Finset OC OC.Grid
namespace Wedge717.Pack.Dense
def S : ℕ := 1000000000
def base (d : ℕ) := (2^64 : ℕ) ^ (d+1)
def w (n j k : ℕ) := if bot n j ≤ k ∧ k*96000 < hi n j then S / k + 1 else 0
def lastW (d n j k : ℕ) :=
  if bot n j ≤ k ∧ (k-d)*96000 < hi n j then n*S / max (bot n j) (k-d) + 1 else 0

def tree (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => code b (fun i => f (a+i)) n
  | k+1, a, n =>
    if n ≤ 1 then if n = 0 then 0 else f a else
      tree b f k a (n/2) + tree b f k (a+n/2) (n-n/2) * b^(n/2)

theorem tree_sum (b : ℕ) (f : ℕ → ℕ) (k a n : ℕ) :
    tree b f k a n = ∑ i ∈ range n, f (a+i) * b^i := by
  induction k generalizing a n with
  | zero => rw [tree,code_spec]
  | succ k ih =>
    rw [tree]
    split
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rw [ih,ih,sum_mul]
    conv => rhs; arg 1; arg 1; rw [show n = n/2 + (n-n/2) by omega]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc,mul_assoc,← pow_add,add_comm i]

def block (d n j : ℕ) := tree (base d) (w n j) 16 0 n
def tailBlock (d n j : ℕ) := tree (base d) (lastW d n j) 16 0 (n+1)
def extract (d n p : ℕ) := (p / (base d)^n) % base d

variable {d : ℕ}
def packed (n : ℕ) (g : Fin (d+1) → ℕ) :=
  (∏ j : Fin d, block d n (g j.castSucc)) * tailBlock d n (g (Fin.last d))
def pay (n : ℕ) (g : Fin (d+1) → ℕ) (i : Fin d → ℕ) :=
  if indexSum i ≤ n then
    (∏ j, w n (g j.castSucc) (i j)) * lastW d n (g (Fin.last d)) (n-indexSum i)
  else 0

def raw (d n : ℕ) (v : List ℕ) :=
  (((List.range d).map fun i => fixed (block d n) ((slots v)[i]?.getD 0)).prod) *
    fixed (tailBlock d n) ((slots v)[d]?.getD 0)

def mesh (d : ℕ) := if d = 2 then 48000 else 2400

def fee (d : ℕ) (v : List ℕ) :=
  if coeff v = 0 then 0 else
    (coeff v * extract d (mesh d) (raw d (mesh d) v) * S /
      (S^(d+1) * (v.map Nat.factorial).prod)) + 1

def cost (d : ℕ) := ((comps 5 (d+1)).map (fee d)).sum

end Wedge717.Pack.Dense
