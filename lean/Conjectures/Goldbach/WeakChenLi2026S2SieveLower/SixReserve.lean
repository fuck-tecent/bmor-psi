import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixSafe
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixDefs

/-! Integer lower and upper bounds for reserved labels. There are n copies
of the smallest entry outside the lists of labels and one further copy
available as slack for the greedy assignment. -/

namespace Wang2.Tail.Six

def lo (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.fst).sum

def hi (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.snd).sum

def protect (a n : ℕ) (xs bs cs : List (ℕ × ℕ)) : ℕ :=
  if hi bs + hi cs ≤ 162550 ∧ hi bs + 2 * hi cs ≤ 177450 ∧
      safe ((n+1)*a) (lo bs + lo cs) xs = true then
    160200 - (lo bs + 2 * lo cs)
  else 160200

end Wang2.Tail.Six
