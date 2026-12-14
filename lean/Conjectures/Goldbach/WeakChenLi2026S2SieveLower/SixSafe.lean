import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad

/-! An integer test for packing the unreserved labels. The two endpoint lists
are sorted separately. The running total starts at the guaranteed slack.
All endpoints are measured in millionths. -/

namespace Wang2.Tail.Six

def walk (r : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | a, l :: ls, u :: us =>
      (decide (u ≤ a) || decide (580020 ≤ a * (ls.length + 2) + r)) &&
        walk r (a + l) ls us

def safe (a r : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  walk r a ((xs.map Prod.fst).insertionSort (· ≤ ·))
    ((xs.map Prod.snd).insertionSort (· ≤ ·))

end Wang2.Tail.Six
