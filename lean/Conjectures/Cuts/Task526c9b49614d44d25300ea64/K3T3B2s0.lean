import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3B1

noncomputable section
namespace Ap2PowK3T3B2s0
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowScalar4 Ap2PowSignedOps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def b2_raw : {xs : List (List ℕ) // xs = runStage2_pos_trim 3 3 Ap2PowK3T3B1.b1_s0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b2 : List (List ℕ) := b2_raw.1

theorem b2_sound : BlockStagePos 3 0 3 2 b2 := by
  rw [show b2 = b2_raw.1 from rfl, b2_raw.2]
  exact stage2_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) Ap2PowK3T3B1.b1_s0_sound

end Ap2PowK3T3B2s0
end
