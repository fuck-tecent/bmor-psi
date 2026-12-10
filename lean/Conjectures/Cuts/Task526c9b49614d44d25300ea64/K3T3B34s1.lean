import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3B1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3B2s1

noncomputable section
namespace Ap2PowK3T3B34s1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b3_raw : {xs : List (List ℕ) // xs = runStage3_pos 3 3 Ap2PowK3T3B1.b1_s1 Ap2PowK3T3B2s1.b2} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b3 : List (List ℕ) := b3_raw.1

theorem b3_sound : BlockStagePos 3 1 3 3 b3 := by
  rw [show b3 = b3_raw.1 from rfl, b3_raw.2]
  exact stage3Vec_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) Ap2PowK3T3B1.b1_s1_sound Ap2PowK3T3B2s1.b2_sound

theorem b3_emp : b3.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b3_sound.1]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b4_raw : {xs : List (List ℕ) // xs = cond b3.isEmpty [] (runStage4_pos_trim 3 3 Ap2PowK3T3B2s1.b2)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b4 : List (List ℕ) := b4_raw.1

theorem b4_sound : BlockStagePos 3 1 3 4 b4 := by
  rw [show b4 = b4_raw.1 from rfl, b4_raw.2, b3_emp, cond_false_eq]
  exact stage4_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) Ap2PowK3T3B2s1.b2_sound

end Ap2PowK3T3B34s1
end
