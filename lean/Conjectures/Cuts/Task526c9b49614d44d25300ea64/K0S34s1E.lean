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
noncomputable def s1_b3_mom_7_raw : {xs : List ℕ // xs = streamChunkMomLit 10485760 70464158 10947443 7 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 7 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s1.b2_pre) Ap2PowK0B1s1.b1 7))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b3_mom_7 : List ℕ := s1_b3_mom_7_raw.1

theorem s1_b3_mom_7_eq : s1_b3_mom_7 = streamChunk3Mom 0 7 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 7 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s1.b2_pre) Ap2PowK0B1s1.b1 7)) := by
  refine s1_b3_mom_7_raw.2.trans ?_
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s1_b3_mom_7_emp : s1_b3_mom_7.isEmpty = false := by
  rw [show s1_b3_mom_7 = s1_b3_mom_7_raw.1 from rfl, s1_b3_mom_7_raw.2]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s1_b4_bun_1_raw : {xs : List (List ℕ) // xs = cond s1_b3_mom_7.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 1)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 1 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 1 c4
 let c64 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 64) (limStage 0 7) 1 c16
 [streamChunkMomLit 10485760 55321245 10947444 1 row, [c4], [c16], [c64]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b4_bun_1 : List (List ℕ) := s1_b4_bun_1_raw.1

theorem s1_b4_bun_1_eq : s1_b4_bun_1 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 1)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 1 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 1 c4
 let c64 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 64) (limStage 0 7) 1 c16
 [streamChunk4Mom 0 1 row, [c4], [c16], [c64]]) := by
  refine s1_b4_bun_1_raw.2.trans ?_
  rw [s1_b3_mom_7_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide, show evalStageMom44PairSplitLen 0 4 = 10947444 by decide]

private theorem s1_b4_bun_1_emp : s1_b4_bun_1.isEmpty = false := by
  rw [show s1_b4_bun_1 = s1_b4_bun_1_raw.1 from rfl, s1_b4_bun_1_raw.2, s1_b3_mom_7_emp, cond_false_eq]; dsimp only; rfl

end Ap2PowK0S34
end
