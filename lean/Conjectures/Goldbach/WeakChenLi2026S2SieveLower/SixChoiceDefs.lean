import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixReserve

/-! The two ways to use the selected interval, with and without reserving
a copy of the smallest label. Only the best available allocation for
each of these two cases needs the sorted interval test. -/

namespace Wang2.Tail.Six

def choice (a b : ℕ) (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  min (if 2*x.2 ≤ 177450 then protect a 2 xs [] [x] else protect a 2 xs [x] [])
    (if 162550 < x.2 + b then 160200
     else if 2*x.2 + 2*b ≤ 177450 then protect a 1 xs [] [x,(a,b)]
     else if 2*x.2 + b ≤ 177450 ∧ (a ≤ x.1 ∨ 177450 < x.2 + 2*b) then
       protect a 1 xs [(a,b)] [x]
     else if x.2 + 2*b ≤ 177450 then protect a 1 xs [x] [(a,b)]
     else protect a 1 xs [x,(a,b)] [])

end Wang2.Tail.Six
