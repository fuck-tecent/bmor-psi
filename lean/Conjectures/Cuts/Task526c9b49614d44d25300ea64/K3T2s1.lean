import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4

noncomputable section
namespace Ap2PowK3T2s1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b1_raw : {xs : List (List ℕ) // xs = mkB1_pos 3 1 2 c1_3.1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b1 : List (List ℕ) := b1_raw.1

theorem b1_sound : BlockStagePos 3 1 2 1 b1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_3_spec
  rw [show b1 = b1_raw.1 from rfl, b1_raw.2]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget

theorem b1_emp : b1.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b1_sound.1]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b2_raw : {xs : List (List ℕ) // xs = cond b1.isEmpty [] (runStage2_pos_trim 3 2 b1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b2 : List (List ℕ) := b2_raw.1

theorem b2_sound : BlockStagePos 3 1 2 2 b2 := by
  rw [show b2 = b2_raw.1 from rfl, b2_raw.2, b1_emp, cond_false_eq]
  exact stage2_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) b1_sound

theorem b2_emp : b2.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b2_sound.1]; decide

end Ap2PowK3T2s1
end
