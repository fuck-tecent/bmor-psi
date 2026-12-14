import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixChoiceDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixRowDefs

/-! Testing a single reserved coordinate, with or without the least coordinate.
An interval above the obstruction threshold contributes no further cost. -/

namespace Wang2.Tail.Six

def scan (a b : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ
  | _, [], c => c
  | done, x :: xs, c =>
    if c = 0 then 0 else
    let d := if 160200 ≤ c + 2*x.1 + 2*a then min c (choice a b x (done ++ xs)) else c
    scan a b (x::done) xs d

def bound (a b : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  let l := max a (580020 - hi xs - 3*b - (b-17200+1)/2)
  let u := min 161820 (580020 - lo xs - 3*a)
  if u < l then 0 else
  let c := min (2*(580020 - lo xs - l - 3*a)) (b-17200)
  scan a b [(l,u)] xs c

end Wang2.Tail.Six
