import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RShiftAverage
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RFiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RArcSteps
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ConditionalTests
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RCutToGrid

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.WheelCompare (Apache-2.0).
Only the sections used by the five-summand argument are included here. -/

/- FiberWrapGrowth -/
section

noncomputable section
open Finset Filter GBLin.ShiftSel LinnikK3Outside.SteppedVariance
namespace GBLin.Fiber.Wrap
theorem site_le {r M T : ℕ} [NeZero T] (hr : r < M) (t : ZMod T) :
    r + M*t.val ≤ M*T := by
  have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt t.val_lt)
  rw [Nat.mul_succ] at h
  omega

theorem mul_atTop {M : ℕ} (hM : 0 < M) :
    Tendsto (fun T : ℕ => M*T) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id

end GBLin.Fiber.Wrap

end

end
