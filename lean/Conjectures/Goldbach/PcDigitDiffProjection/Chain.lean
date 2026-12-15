import Conjectures.Goldbach.PcDigitDiffProjection.Motor

namespace DigitCover.Ribbon


namespace Rig
def RangeTest (r : Rig) (i : ℕ) :=
    ∀ j < i, r.pass ((r.p.m-1+j) % r.p.b) = true

variable {r : Rig} {i k : ℕ}
theorem empty (r : Rig) : r.RangeTest 0 := by
  intro j hj
  omega

theorem concat (hi : r.RangeTest i) (ht : r.tasks i k = true) :
    r.RangeTest (i+k) := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [tasks,Bool.and_eq_true] at ht
    intro j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ i+k by omega) with h|rfl
    · exact ih ht.2 _ h
    simpa [Nat.add_assoc] using ht.1
end Rig

end DigitCover.Ribbon

