import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace FctNearEvenCheck
/- Adapted from quietsmile, FcxBelow, Goldbach proofs commit
   2a01f923031e6377f19dfe204117e544bdccc5ef.
   The new certificate excludes sums strictly above cutoff through 2^50.
   Each exponent has its own upper bound, including exponent 50. -/
def B : ℕ := 2^50
def cutoff : ℕ := 902576261010649

def limit (e : ℕ) : ℕ :=
  ([0, 0, 33554432, 104031, 5792, 1024, 322, 141, 76, 47, 32, 23, 17, 14, 11, 10, 8, 7, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[e]?.getD 0

def values (e : ℕ) : List ℕ :=
  ((List.range' 2 (limit e - 1)).map (fun t => t ^ e))

def pool (r : ℕ) : List ℕ :=
  1 :: (List.range' r (51 - r)).flatMap values

def yval (q i : ℕ) : ℕ :=
  if q == 8 then ((pool 8)[i]?.getD 0) else (i+1)^q

def width (q : ℕ) := if q == 8 then 297 else limit q

def powers (p m d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => powers p m d i ||| (1 <<< (i^p % m * d))

def build (q m d pat : ℕ) (minus : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let u := yval q i % m
    let t := if minus then m - u else u
    build q m d pat minus i ||| ((pat >>> (t*d)) <<< i)

def matrix (p q m : ℕ) (minus : Bool) : ℕ :=
  let d := if q == 8 then 297 else m
  let pow := powers p m d m
  build q m d (pow ||| (pow <<< (m*d))) minus d

def stripe (p q m z : ℕ) (minus neg : Bool) : ℕ :=
  let d := if q == 8 then 297 else m
  let a := if neg then (m - z % m) % m else z % m
  let block := (matrix p q m minus >>> (a*d)) % (1 <<< d)
  if q == 8 then block else
    block * (((1 <<< (d * (width q / d + 1))) - 1) / ((1 <<< d) - 1))

def mods (p : ℕ) : List ℕ :=
  if p == 2 then [64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107]
  else [9,7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163]

def sieve (p q z : ℕ) (minus neg : Bool) : List ℕ → ℕ
  | [] => (1 <<< width q) - 1
  | m::ms => stripe p q m z minus neg &&& sieve p q z minus neg ms

def bisect (p n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k+1, acc => let t := acc + (1 <<< k)
                bisect p n k (if t^p ≤ n then t else acc)

def nonpow (p n : ℕ) : Bool :=
  let t := bisect p n 26 0
  decide (t^p < n) && decide (n < (t+1)^p)

def cg : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, y => if y == 0 then x == 1 else cg k y (x % y)

def good (_x _y z : ℕ) : Bool :=
  decide (z ≤ cutoff)

def test (p y z : ℕ) (minus neg : Bool) : Bool :=
  if neg || minus then
    good (min y z) (max y z - min y z) (max y z) ||
    (y == z) || (!cg 90 y z) || nonpow p (max y z - min y z)
  else good y z (y+z) || (!cg 90 y z) || nonpow p (y+z)

def pick (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i => let j := i + (1 <<< k)
              pick n k (if (n >>> j) == 0 then i else j)

def scan (p q z : ℕ) (minus neg : Bool) : ℕ → ℕ → Bool
  | 0, n => n == 0
  | k+1, n =>
    if n == 0 then true else
    let i := pick n 17 0
    test p (yval q i) z minus neg && scan p q z minus neg k (n ^^^ (1 <<< i))

def row (p q z : ℕ) (minus neg : Bool) : Bool :=
  scan p q z minus neg 32 (sieve p q z minus neg (mods p))

def run (p q : ℕ) (minus neg : Bool) (xs : List ℕ) : Bool :=
  xs.all (fun z => row p q z minus neg)

theorem width_eight : width 8 = 297 := by decide

def need (q : ℕ) := if q = 3 then 7 else max 4 q

def minResult (p q : ℕ) := if p = 2 ∧ q = 3 then 7 else 4

def targets (p q : ℕ) := (pool (minResult p q)).filter (fun v => decide (cutoff < v))
