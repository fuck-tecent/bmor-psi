/-!
# Pure Computational Checkers for Golomb Ruler Nonexistence

Pure computational checkers (using structural recursion and kernel `Nat` bitmasks)
supporting the refutation of the Disjoint Golomb Rulers conjecture at `(i = 2, j = 9)`.
-/

namespace GolombRefute

/-- Minimum span `G(k)` of a `k`-mark Golomb ruler for `k ≤ 9`. -/
def gmin : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 11
  | 6 => 17
  | 7 => 25
  | 8 => 34
  | 9 => 44
  | _ => 55

def hasBit (m d : Nat) : Bool :=
  (m >>> d) &&& 1 == 1

def setBit (m d : Nat) : Nat :=
  m ||| (1 <<< d)

/-- Sum of the `cnt` smallest integers `≥ d` whose bit is unset in `used` (within `fuel` steps). -/
def sumUnused (used : Nat) : Nat → Nat → Nat → Nat → Nat
  | _, _, 0, acc => acc
  | 0, _, _ + 1, acc => acc + 100
  | fuel + 1, d, cnt + 1, acc =>
    if hasBit used d then sumUnused used fuel (d + 1) (cnt + 1) acc
    else sumUnused used fuel (d + 1) cnt (acc + d)

/-- Check `step x = true` for `fuel` consecutive natural numbers starting at `x`. -/
def loopRange (step : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, x => if step x then loopRange step fuel (x + 1) else false

/-- Reversed mark mask of the first 8 marks `[0, 1, 5, 12, 25, 27, 35, 41]` with offset 46. -/
def targetRevMask : Nat :=
  (1 <<< 46) ||| (1 <<< 45) ||| (1 <<< 41) ||| (1 <<< 34) |||
  (1 <<< 21) ||| (1 <<< 19) ||| (1 <<< 11) ||| (1 <<< 5)

/-- Allowed marks in `{1..46} \ {2, 3, 4, 8, 15, 28, 30, 38, 44}` as a bitmask. -/
def allowR1Mask : Nat :=
  let full := (1 <<< 47) - 2
  let forbid :=
    (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 8) |||
    (1 <<< 15) ||| (1 <<< 28) ||| (1 <<< 30) ||| (1 <<< 38) ||| (1 <<< 44)
  full - forbid

/--
Normalized left-to-right ruler exclusion checker (`y₀ = 0`, `y₁` fixed, final gap `> y₁`,
all marks `≤ maxL ≤ 46`), optionally skipping one explicit `(skipRev, skipX)` completion.
`rem` is `(number of remaining marks to place) - 1`.
-/
def noRuler (maxL y1 skipRev skipX : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, revMarks, used, lo, hi =>
    loopRange (fun x =>
      if revMarks == skipRev && x == skipX then true
      else
        let nd := revMarks >>> (46 - x)
        (used &&& nd) != 0) (hi + 1 - lo) lo
  | rem' + 1, revMarks, used, lo, hi =>
    loopRange (fun x =>
      let nd := revMarks >>> (46 - x)
      if (used &&& nd) != 0 then true
      else
        let used' := used ||| nd
        if x + gmin (rem' + 2) > maxL then true
        else if rem' >= 1 && x + sumUnused used' (maxL + 1) 1 (rem' + 1) 0 > maxL then true
        else
          let lo' := if rem' == 0 then x + y1 + 1 else x + 1
          let hi' :=
            if rem' == 0 then maxL
            else Nat.min (maxL - gmin (rem' + 1)) (maxL - (y1 + 1) - gmin rem')
          if lo' > hi' then true
          else noRuler maxL y1 skipRev skipX rem' (setBit revMarks (46 - x)) used' lo' hi')
      (hi + 1 - lo) lo

/-- Entry helper for a single `y1` value and `y2 ∈ [lo2, hi2]` in a `K`-mark search (`K ≥ 4`). -/
def checkSlice (K maxL y1 skipRev skipX lo2 hi2 : Nat) : Bool :=
  if lo2 > hi2 then true
  else noRuler maxL y1 skipRev skipX (K - 3) ((1 <<< 46) ||| (1 <<< (46 - y1))) (1 <<< y1) lo2 hi2

/-- Full check for all `y1 ∈ [lo1, hi1]` in a `K`-mark search (`K ≥ 4`). -/
def checkRangeY1 (K maxL lo1 hi1 : Nat) : Bool :=
  if lo1 > hi1 then true
  else
    loopRange (fun y1 =>
      let rem := K - 2
      let hi2 := Nat.min (maxL - gmin rem) (maxL - (y1 + 1) - gmin (rem - 1))
      checkSlice K maxL y1 0 0 (y1 + 1) hi2) (hi1 + 1 - lo1) lo1

/--
Fixed-endpoint checker for 9-mark rulers starting at `1` and ending at `46`, with all interior
marks required to lie in `allowR1Mask`. `remInt` is the number of remaining interior marks.
-/
def noRulerFixedEnd : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | rem' + 1, revMarks, used, lo, hi =>
    loopRange (fun x =>
      if !(hasBit allowR1Mask x) then true
      else
        let nd1 := revMarks >>> (46 - x)
        if hasBit nd1 (46 - x) then true
        else
          let nd := setBit nd1 (46 - x)
          if (used &&& nd) != 0 then true
          else
            let used' := used ||| nd
            if rem' == 0 then false
            else if x + gmin (rem' + 2) > 46 then true
            else if x + sumUnused used' 46 1 (rem' + 1) 0 > 46 then true
            else
              let lo' := x + 1
              let hi' := 46 - gmin (rem' + 1)
              if lo' > hi' then true
              else noRulerFixedEnd rem' (setBit revMarks (46 - x)) used' lo' hi')
      (hi + 1 - lo) lo

/-- Slice helper for fixed-endpoint Search 2 over `z1 ∈ [lo1, hi1]`. -/
def checkFixedSlice (lo1 hi1 : Nat) : Bool :=
  if lo1 > hi1 then true
  else noRulerFixedEnd 7 (1 <<< 45) (1 <<< 45) lo1 hi1

end GolombRefute
