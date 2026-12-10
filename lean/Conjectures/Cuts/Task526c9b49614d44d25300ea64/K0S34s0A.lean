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
noncomputable def s0_p1_part_raw : {xs : List (List ℕ) // xs = (List.range 7).map fun c => let pr := lowSumsChunk44 (Kchunk 0) (Ap2PowK0B1s0.b1.getD c 0); [pr.1, pr.2]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_p1_part : List (List ℕ) := s0_p1_part_raw.1

theorem s0_p1_part_eq : s0_p1_part = (List.range 7).map fun c => let pr := lowSumsChunk44 (Kchunk 0) (Ap2PowK0B1s0.b1.getD c 0); [pr.1, pr.2] := by
  exact s0_p1_part_raw.2

private theorem s0_p1_part_emp : s0_p1_part.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [s0_p1_part_eq]; simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s0_p2_part_raw : {xs : List (List ℕ) // xs = cond s0_p1_part.isEmpty [] ((List.range 8).map fun c => let pr := lowSumsChunk44 (Kchunk 0) (Ap2PowK0B2s0.b2_pre.getD c 0); [pr.1, pr.2])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_p2_part : List (List ℕ) := s0_p2_part_raw.1

theorem s0_p2_part_eq : s0_p2_part = (List.range 8).map fun c => let pr := lowSumsChunk44 (Kchunk 0) (Ap2PowK0B2s0.b2_pre.getD c 0); [pr.1, pr.2] := by
  refine s0_p2_part_raw.2.trans ?_
  rw [s0_p1_part_emp]; rfl

private theorem s0_p2_part_emp : s0_p2_part.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [s0_p2_part_eq]; simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s0_b3_bun_0_raw : {xs : List (List ℕ) // xs = cond s0_p2_part.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 0); [streamChunkMomLit 10485760 70464158 10947443 0 row, [coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 0 row]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_b3_bun_0 : List (List ℕ) := s0_b3_bun_0_raw.1

theorem s0_b3_bun_0_eq : s0_b3_bun_0 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 0); [streamChunk3Mom 0 0 row, [coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 0 row]]) := by
  refine s0_b3_bun_0_raw.2.trans ?_
  rw [s0_p2_part_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s0_b3_bun_0_emp : s0_b3_bun_0.isEmpty = false := by
  rw [show s0_b3_bun_0 = s0_b3_bun_0_raw.1 from rfl, s0_b3_bun_0_raw.2, s0_p2_part_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s0_b3_bun_1_raw : {xs : List (List ℕ) // xs = cond s0_b3_bun_0.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 1); [streamChunkMomLit 10485760 70464158 10947443 1 row, [coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 1 row]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_b3_bun_1 : List (List ℕ) := s0_b3_bun_1_raw.1

theorem s0_b3_bun_1_eq : s0_b3_bun_1 = (let row := truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 1); [streamChunk3Mom 0 1 row, [coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 1 row]]) := by
  refine s0_b3_bun_1_raw.2.trans ?_
  rw [s0_b3_bun_0_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s0_b3_bun_1_emp : s0_b3_bun_1.isEmpty = false := by
  rw [show s0_b3_bun_1 = s0_b3_bun_1_raw.1 from rfl, s0_b3_bun_1_raw.2, s0_b3_bun_0_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s0_b3_mom_2_raw : {xs : List ℕ // xs = cond s0_b3_bun_1.isEmpty [] (streamChunkMomLit 10485760 70464158 10947443 2 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 2 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 2)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_b3_mom_2 : List ℕ := s0_b3_mom_2_raw.1

theorem s0_b3_mom_2_eq : s0_b3_mom_2 = streamChunk3Mom 0 2 (truncChunkZ 44 (Kchunk 0) (limStage 0 3) 2 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) Ap2PowK0B2s0.b2_pre) Ap2PowK0B1s0.b1 2)) := by
  refine s0_b3_mom_2_raw.2.trans ?_
  rw [s0_b3_bun_1_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 0 3 = 10485760 by decide, show stageW0 0 3 false = 70464158 by decide, show evalStageMom44PairSplitLen 0 3 = 10947443 by decide]

private theorem s0_b3_mom_2_emp : s0_b3_mom_2.isEmpty = false := by
  rw [show s0_b3_mom_2 = s0_b3_mom_2_raw.1 from rfl, s0_b3_mom_2_raw.2, s0_b3_bun_1_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def s0_b4_mom_5_raw : {xs : List ℕ // xs = cond s0_b3_mom_2.isEmpty [] (streamChunkMomLit 10485760 55321245 10947444 5 (truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 5)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def s0_b4_mom_5 : List ℕ := s0_b4_mom_5_raw.1

theorem s0_b4_mom_5_eq : s0_b4_mom_5 = streamChunk4Mom 0 5 (truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) Ap2PowK0B2s0.b2_pre) 5)) := by
  refine s0_b4_mom_5_raw.2.trans ?_
  rw [s0_b3_mom_2_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 0 4 = 10485760 by decide, show stageW0 0 4 false = 55321245 by decide, show evalStageMom44PairSplitLen 0 4 = 10947444 by decide]

private theorem s0_b4_mom_5_emp : s0_b4_mom_5.isEmpty = false := by
  rw [show s0_b4_mom_5 = s0_b4_mom_5_raw.1 from rfl, s0_b4_mom_5_raw.2, s0_b3_mom_2_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

end Ap2PowK0S34
end
