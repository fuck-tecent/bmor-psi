import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34Base
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B1s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B2s1

noncomputable section
namespace Ap2PowK0S34
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s1_b3_mom_3_raw : {xs : List ℕ // xs = streamChunkMomLit 10485760 70464158 10947443 3 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 3 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s1.b2_pre) Ap2PowK0B1s1.b1 3))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b3_mom_3 : List ℕ := s1_b3_mom_3_raw.1

theorem s1_b3_mom_3_eq : s1_b3_mom_3 = streamChunk3Mom 0 3 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 3 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s1.b2_pre) Ap2PowK0B1s1.b1 3)) := by
  refine s1_b3_mom_3_raw.2.trans ?_
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s1_b3_mom_3_emp : s1_b3_mom_3.isEmpty = false := by
  rw [show s1_b3_mom_3 = s1_b3_mom_3_raw.1 from rfl, s1_b3_mom_3_raw.2]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s1_b3_mom_4_raw : {xs : List ℕ // xs = cond s1_b3_mom_3.isEmpty [] (streamChunkMomLit 10485760 70464158 10947443 4 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 4 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s1.b2_pre) Ap2PowK0B1s1.b1 4)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b3_mom_4 : List ℕ := s1_b3_mom_4_raw.1

theorem s1_b3_mom_4_eq : s1_b3_mom_4 = streamChunk3Mom 0 4 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 4 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s1.b2_pre) Ap2PowK0B1s1.b1 4)) := by
  refine s1_b3_mom_4_raw.2.trans ?_
  rw [s1_b3_mom_3_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s1_b3_mom_4_emp : s1_b3_mom_4.isEmpty = false := by
  rw [show s1_b3_mom_4 = s1_b3_mom_4_raw.1 from rfl, s1_b3_mom_4_raw.2, s1_b3_mom_3_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

end Ap2PowK0S34
end
