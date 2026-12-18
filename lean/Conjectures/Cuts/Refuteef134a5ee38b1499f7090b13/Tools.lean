import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Data
namespace Rev23

def on (d : Nat) : Bool :=
  decide (d ≤ 3 ∨ d % 3 ≠ 0) &&
  decide (d ≤ 5 ∨ d % 5 ≠ 0) &&
  decide (d ≤ 7 ∨ d % 7 ≠ 0) &&
  decide (d ≤ 11 ∨ d % 11 ≠ 0) &&
  decide (d ≤ 13 ∨ d % 13 ≠ 0) &&
  decide (d ≤ 17 ∨ d % 17 ≠ 0) &&
  decide (d ≤ 19 ∨ d % 19 ≠ 0) &&
  decide (d ≤ 23 ∨ d % 23 ≠ 0) &&
  decide (d ≤ 29 ∨ d % 29 ≠ 0) &&
  decide (d ≤ 31 ∨ d % 31 ≠ 0) &&
  decide (d ≤ 37 ∨ d % 37 ≠ 0) &&
  decide (d ≤ 41 ∨ d % 41 ≠ 0) &&
  decide (d ≤ 43 ∨ d % 43 ≠ 0) &&
  decide (d ≤ 47 ∨ d % 47 ≠ 0) &&
  decide (d ≤ 53 ∨ d % 53 ≠ 0)

def stages (d : Nat) : Nat :=
  if 1025 ≤ d then 11 else
  if 513 ≤ d then 12 else
  if 257 ≤ d then 13 else
  if 129 ≤ d then 14 else
  if 65 ≤ d then 15 else
  if 33 ≤ d then 16 else
  if 17 ≤ d then 17 else
  if 9 ≤ d then 18 else
  if 5 ≤ d then 19 else 20

def shift (b : Bool) (d : Nat) : Nat :=
  if b then ((8408675 + d) / 2) % d else (3*d-1)/2

def plane (b : Bool) (d : Nat) : Nat :=
  if on d then rep d (stages d) <<< shift b d else 0

def sieve (b : Bool) : Nat → Nat
  | 0 => if b then 0 else 1
  | i+1 => sieve b i ||| plane b (2*i+3)

def width := 2097290
def rect (b : Bool) := ((1 <<< width)-1) &&& sieve b 1450
def clear (b : Bool) := ((1 <<< width)-1) ^^^ rect b
end Rev23
