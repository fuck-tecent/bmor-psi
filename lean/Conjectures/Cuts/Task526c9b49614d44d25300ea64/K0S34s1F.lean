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
noncomputable def s1_b4_bun_2_raw : {xs : List (List ℕ) // xs = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 2)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 2 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 2 c4
 [streamChunkMomLit 10485760 55321245 10947444 2 row, [c4], [c16]])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b4_bun_2 : List (List ℕ) := s1_b4_bun_2_raw.1

theorem s1_b4_bun_2_eq : s1_b4_bun_2 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 2)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 2 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 2 c4
 [streamChunk4Mom 0 2 row, [c4], [c16]]) := by
  refine s1_b4_bun_2_raw.2.trans ?_
  unfold streamChunk4Mom
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide, show evalStageMom44PairSplitLen 0 4 = 10947444 by decide]

private theorem s1_b4_bun_2_emp : s1_b4_bun_2.isEmpty = false := by
  rw [show s1_b4_bun_2 = s1_b4_bun_2_raw.1 from rfl, s1_b4_bun_2_raw.2]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s1_b4_bun_3_raw : {xs : List (List ℕ) // xs = cond s1_b4_bun_2.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 3)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 3 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 3 c4
 [streamChunkMomLit 10485760 55321245 10947444 3 row, [c4], [c16]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b4_bun_3 : List (List ℕ) := s1_b4_bun_3_raw.1

theorem s1_b4_bun_3_eq : s1_b4_bun_3 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 3)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 3 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 0 / 16) (limStage 0 6) 3 c4
 [streamChunk4Mom 0 3 row, [c4], [c16]]) := by
  refine s1_b4_bun_3_raw.2.trans ?_
  rw [s1_b4_bun_2_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide, show evalStageMom44PairSplitLen 0 4 = 10947444 by decide]

private theorem s1_b4_bun_3_emp : s1_b4_bun_3.isEmpty = false := by
  rw [show s1_b4_bun_3 = s1_b4_bun_3_raw.1 from rfl, s1_b4_bun_3_raw.2, s1_b4_bun_2_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s1_b4_bun_4_raw : {xs : List (List ℕ) // xs = cond s1_b4_bun_3.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 4); [streamChunkMomLit 10485760 55321245 10947444 4 row, [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 4 row]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s1_b4_bun_4 : List (List ℕ) := s1_b4_bun_4_raw.1

theorem s1_b4_bun_4_eq : s1_b4_bun_4 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s1.b2_pre) 4); [streamChunk4Mom 0 4 row, [coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 4 row]]) := by
  refine s1_b4_bun_4_raw.2.trans ?_
  rw [s1_b4_bun_3_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide, show evalStageMom44PairSplitLen 0 4 = 10947444 by decide]

private theorem s1_b4_bun_4_emp : s1_b4_bun_4.isEmpty = false := by
  rw [show s1_b4_bun_4 = s1_b4_bun_4_raw.1 from rfl, s1_b4_bun_4_raw.2, s1_b4_bun_3_emp, cond_false_eq]; dsimp only; rfl

end Ap2PowK0S34
end
