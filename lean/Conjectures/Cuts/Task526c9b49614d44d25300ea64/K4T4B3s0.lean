import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B2s0

noncomputable section
namespace Ap2PowK4T4B3s0
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b3_raw : {xs : List (List ℕ) // xs = runStage3_pos 4 4 Ap2PowK4T4B1.b1_s0 Ap2PowK4T4B2s0.b2} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b3 : List (List ℕ) := b3_raw.1

theorem b3_sound : BlockStagePos 4 0 4 3 b3 := by
  rw [show b3 = b3_raw.1 from rfl, b3_raw.2]
  exact stage3Vec_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) Ap2PowK4T4B1.b1_s0_sound Ap2PowK4T4B2s0.b2_sound

theorem b3_emp : b3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b3_sound.1]; decide

end Ap2PowK4T4B3s0
end
