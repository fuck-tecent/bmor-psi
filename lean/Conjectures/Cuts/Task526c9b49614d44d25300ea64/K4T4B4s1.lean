import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B2s1

noncomputable section
namespace Ap2PowK4T4B4s1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b4_raw : {xs : List (List ℕ) // xs = runStage4_pos_trim 4 4 Ap2PowK4T4B2s1.b2} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b4 : List (List ℕ) := b4_raw.1

theorem b4_sound : BlockStagePos 4 1 4 4 b4 := by
  rw [show b4 = b4_raw.1 from rfl, b4_raw.2]
  exact stage4_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) Ap2PowK4T4B2s1.b2_sound

theorem b4_emp : b4.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b4_sound.1]; decide

end Ap2PowK4T4B4s1
end
