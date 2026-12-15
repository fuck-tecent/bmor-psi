import Mathlib

/-! Integer certificate for the initial three marks.
The two outer axes have step 1/1000. The inner axis has eight
subintervals of a variable band, with endpoints in units of 1/9600000.
False means the shortening band, true the switching band. -/

namespace Compressed.Price.Box
open Finset

def axis (x : ℕ) := 9600*x

def cap (x y : ℕ) := min (1200*(y+1)) (4*(62459-100*x))
def barrier (x y : ℕ) :=
  min (3*(99965-100*x-200*y)) (6*(99430-300*x-100*y))

def low (f : Bool) (x y : ℕ) :=
  if f then barrier (x+1) (y+1) else 6*(37506-100*(y+1))

def high (f : Bool) (x y : ℕ) :=
  if f then cap x y else min (cap x y) (barrier x y)

def divPt (f : Bool) (x y j : ℕ) :=
  (8-j)*low f x y + j*high f x y

def numer (f : Bool) (x y l u : ℕ) :=
  if f then
    3862*(5996064-axis x-axis y-l) - 4180*l
  else 4196*(axis (y+1)+2*u-3600576)

def denom (f : Bool) (x y l u : ℕ) :=
  if f then
    l * (5996064-axis x-axis y-l)
  else (5996064-axis (x+1)-axis (y+1)-u) * (9596640-axis (x+1)-2*axis (y+1)-3*u)

def invoice (f : Bool) (x y l u : ℕ) :=
  1 + 1000000000000*9600000*9601*9601*(u-l+1)*numer f x y l u /
    (1000*(axis x-1)*(axis y-1)*(l-1)*denom f x y l u)

def charge3 (f : Bool) (x y j : ℕ) :=
  invoice f x y (divPt f x y j) (divPt f x y (j+1))

def tally (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally q n + q n

def innerSum (f : Bool) (x y : ℕ) :=
  if low f x y ≤ high f x y then tally (charge3 f x y) 8 else 0

def column (x y : ℕ) :=
  if y ≤ x then
    if x+3*y ≤ 624 then innerSum false x y + innerSum true x y else 0
  else 0

def row (x : ℕ) := tally (fun j => column x (120+j)) 37

def block (x w : ℕ) := tally (fun j => row (x+j)) w

lemma tally_eq (q : ℕ → ℕ) (w : ℕ) : tally q w = ∑ i ∈ range w, q i := by
  induction w with
  | zero => rw [tally,range_zero,sum_empty]
  | succ n ih => rw [tally,ih,sum_range_succ]

lemma block_eq (x w : ℕ) : block x w = ∑ i ∈ Ico x (x+w), row i := by
  rw [block,tally_eq]
  simpa only [zero_add,Nat.Ico_zero_eq_range,add_comm x] using sum_Ico_add row 0 w x

lemma row_eq (x : ℕ) : row x = ∑ i ∈ Ico 120 157, column x i := by
  rw [row,tally_eq]
  simpa only [zero_add,Nat.Ico_zero_eq_range] using sum_Ico_add (column x) 0 37 120

end Compressed.Price.Box
