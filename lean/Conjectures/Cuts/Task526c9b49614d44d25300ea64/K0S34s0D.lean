import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0S34Base
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B1s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B2s0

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
noncomputable def s0_b3_mom_6_raw : {xs : List ℕ // xs = streamChunkMomLit 10485760 70464158 10947443 6 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 6))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_b3_mom_6 : List ℕ := s0_b3_mom_6_raw.1

theorem s0_b3_mom_6_eq : s0_b3_mom_6 = streamChunk3Mom 0 6 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 6)) := by
  refine s0_b3_mom_6_raw.2.trans ?_
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s0_b3_mom_6_emp : s0_b3_mom_6.isEmpty = false := by
  rw [show s0_b3_mom_6 = s0_b3_mom_6_raw.1 from rfl, s0_b3_mom_6_raw.2]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s0_b4_bun_0_raw : {xs : List (List ℕ) // xs = cond s0_b3_mom_6.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 0 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 0 c4
 let c64 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 64) (limStage 0 7) 0 c16
 let c256 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 256) (limStage 0 8) 0 c64
 [streamChunkMomLit 10485760 55321245 10947444 0 row, [c4], [c16], [c64], [c256]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_b4_bun_0 : List (List ℕ) := s0_b4_bun_0_raw.1

theorem s0_b4_bun_0_eq : s0_b4_bun_0 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 0)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 0 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 0 c4
 let c64 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 64) (limStage 0 7) 0 c16
 let c256 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 256) (limStage 0 8) 0 c64
 [streamChunk4Mom 0 0 row, [c4], [c16], [c64], [c256]]) := by
  refine s0_b4_bun_0_raw.2.trans ?_
  rw [s0_b3_mom_6_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide, show evalStageMom44PairSplitLen 0 4 = 10947444 by decide]

private theorem s0_b4_bun_0_emp : s0_b4_bun_0.isEmpty = false := by
  rw [show s0_b4_bun_0 = s0_b4_bun_0_raw.1 from rfl, s0_b4_bun_0_raw.2, s0_b3_mom_6_emp, cond_false_eq]; dsimp only; rfl

end Ap2PowK0S34
end
