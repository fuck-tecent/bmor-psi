import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1S34Base
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1B1T0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1B2T0

noncomputable section
namespace Ap2PowK1S34
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_p1_part_raw : {xs : List (List ℕ) // xs = (List.range 4).map fun c => let pr := lowSumsChunk44 (Kchunk 1) (Ap2PowK1B1T0.b1_s0.getD c 0); [pr.1, pr.2]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_p1_part : List (List ℕ) := t0_s0_p1_part_raw.1

theorem t0_s0_p1_part_eq : t0_s0_p1_part = (List.range 4).map fun c => let pr := lowSumsChunk44 (Kchunk 1) (Ap2PowK1B1T0.b1_s0.getD c 0); [pr.1, pr.2] := by
  exact t0_s0_p1_part_raw.2

private theorem t0_s0_p1_part_emp : t0_s0_p1_part.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [t0_s0_p1_part_eq]; simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_p2_part_raw : {xs : List (List ℕ) // xs = cond t0_s0_p1_part.isEmpty [] ((List.range 4).map fun c => let pr := lowSumsChunk44 (Kchunk 1) (Ap2PowK1B2T0.b2_pre_s0.getD c 0); [pr.1, pr.2])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_p2_part : List (List ℕ) := t0_s0_p2_part_raw.1

theorem t0_s0_p2_part_eq : t0_s0_p2_part = (List.range 4).map fun c => let pr := lowSumsChunk44 (Kchunk 1) (Ap2PowK1B2T0.b2_pre_s0.getD c 0); [pr.1, pr.2] := by
  refine t0_s0_p2_part_raw.2.trans ?_
  rw [t0_s0_p1_part_emp]; rfl

private theorem t0_s0_p2_part_emp : t0_s0_p2_part.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [t0_s0_p2_part_eq]; simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b3_bun_0_raw : {xs : List (List ℕ) // xs = cond t0_s0_p2_part.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 0); [streamChunkMomLit 10485760 35232078 5313555 0 row, [coarsenTruncChunkZ 6 44 (Kchunk 1 / 64) (limStage 1 7) 0 row]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b3_bun_0 : List (List ℕ) := t0_s0_b3_bun_0_raw.1

theorem t0_s0_b3_bun_0_eq : t0_s0_b3_bun_0 = (let row := truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 0); [streamChunk3Mom 1 0 row, [coarsenTruncChunkZ 6 44 (Kchunk 1 / 64) (limStage 1 7) 0 row]]) := by
  refine t0_s0_b3_bun_0_raw.2.trans ?_
  rw [t0_s0_p2_part_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 1 3 = 10485760 by decide, show stageW0 1 3 false = 35232078 by decide, show evalStageMom44PairSplitLen 1 3 = 5313555 by decide]

private theorem t0_s0_b3_bun_0_emp : t0_s0_b3_bun_0.isEmpty = false := by
  rw [show t0_s0_b3_bun_0 = t0_s0_b3_bun_0_raw.1 from rfl, t0_s0_b3_bun_0_raw.2, t0_s0_p2_part_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b3_mom_1_raw : {xs : List ℕ // xs = cond t0_s0_b3_bun_0.isEmpty [] (streamChunkMomLit 10485760 35232078 5313555 1 (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 1)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b3_mom_1 : List ℕ := t0_s0_b3_mom_1_raw.1

theorem t0_s0_b3_mom_1_eq : t0_s0_b3_mom_1 = streamChunk3Mom 1 1 (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 1)) := by
  refine t0_s0_b3_mom_1_raw.2.trans ?_
  rw [t0_s0_b3_bun_0_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 1 3 = 10485760 by decide, show stageW0 1 3 false = 35232078 by decide, show evalStageMom44PairSplitLen 1 3 = 5313555 by decide]

private theorem t0_s0_b3_mom_1_emp : t0_s0_b3_mom_1.isEmpty = false := by
  rw [show t0_s0_b3_mom_1 = t0_s0_b3_mom_1_raw.1 from rfl, t0_s0_b3_mom_1_raw.2, t0_s0_b3_bun_0_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b3_mom_2_raw : {xs : List ℕ // xs = cond t0_s0_b3_mom_1.isEmpty [] (streamChunkMomLit 10485760 35232078 5313555 2 (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 2)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b3_mom_2 : List ℕ := t0_s0_b3_mom_2_raw.1

theorem t0_s0_b3_mom_2_eq : t0_s0_b3_mom_2 = streamChunk3Mom 1 2 (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 2)) := by
  refine t0_s0_b3_mom_2_raw.2.trans ?_
  rw [t0_s0_b3_mom_1_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 1 3 = 10485760 by decide, show stageW0 1 3 false = 35232078 by decide, show evalStageMom44PairSplitLen 1 3 = 5313555 by decide]

private theorem t0_s0_b3_mom_2_emp : t0_s0_b3_mom_2.isEmpty = false := by
  rw [show t0_s0_b3_mom_2 = t0_s0_b3_mom_2_raw.1 from rfl, t0_s0_b3_mom_2_raw.2, t0_s0_b3_mom_1_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b3_mom_3_raw : {xs : List ℕ // xs = cond t0_s0_b3_mom_2.isEmpty [] (streamChunkMomLit 10485760 35232078 5313555 3 (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b3_mom_3 : List ℕ := t0_s0_b3_mom_3_raw.1

theorem t0_s0_b3_mom_3_eq : t0_s0_b3_mom_3 = streamChunk3Mom 1 3 (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3 (chunkMulAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 3) Ap2PowK1B2T0.b2_pre_s0) Ap2PowK1B1T0.b1_s0 3)) := by
  refine t0_s0_b3_mom_3_raw.2.trans ?_
  rw [t0_s0_b3_mom_2_emp, cond_false_eq]
  unfold streamChunk3Mom
  rw [show KStage 1 3 = 10485760 by decide, show stageW0 1 3 false = 35232078 by decide, show evalStageMom44PairSplitLen 1 3 = 5313555 by decide]

private theorem t0_s0_b3_mom_3_emp : t0_s0_b3_mom_3.isEmpty = false := by
  rw [show t0_s0_b3_mom_3 = t0_s0_b3_mom_3_raw.1 from rfl, t0_s0_b3_mom_3_raw.2, t0_s0_b3_mom_2_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b4_bun_0_raw : {xs : List (List ℕ) // xs = cond t0_s0_b3_mom_3.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 16) (limStage 1 6) 0 c4
 let c64 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 64) (limStage 1 7) 0 c16
 let c256 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 256) (limStage 1 8) 0 c64
 [streamChunkMomLit 10485760 27660621 5313556 0 row, [c4], [c16], [c64], [c256]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b4_bun_0 : List (List ℕ) := t0_s0_b4_bun_0_raw.1

theorem t0_s0_b4_bun_0_eq : t0_s0_b4_bun_0 = (let row := truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 0)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 16) (limStage 1 6) 0 c4
 let c64 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 64) (limStage 1 7) 0 c16
 let c256 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 256) (limStage 1 8) 0 c64
 [streamChunk4Mom 1 0 row, [c4], [c16], [c64], [c256]]) := by
  refine t0_s0_b4_bun_0_raw.2.trans ?_
  rw [t0_s0_b3_mom_3_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 1 4 = 10485760 by decide, show stageW0 1 4 false = 27660621 by decide, show evalStageMom44PairSplitLen 1 4 = 5313556 by decide]

private theorem t0_s0_b4_bun_0_emp : t0_s0_b4_bun_0.isEmpty = false := by
  rw [show t0_s0_b4_bun_0 = t0_s0_b4_bun_0_raw.1 from rfl, t0_s0_b4_bun_0_raw.2, t0_s0_b3_mom_3_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b4_bun_1_raw : {xs : List (List ℕ) // xs = cond t0_s0_b4_bun_0.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 16) (limStage 1 6) 1 c4
 [streamChunkMomLit 10485760 27660621 5313556 1 row, [c4], [c16]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b4_bun_1 : List (List ℕ) := t0_s0_b4_bun_1_raw.1

theorem t0_s0_b4_bun_1_eq : t0_s0_b4_bun_1 = (let row := truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 1)
 let c4 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 row
 let c16 := coarsenTruncChunkZ 2 44 (Kchunk 1 / 16) (limStage 1 6) 1 c4
 [streamChunk4Mom 1 1 row, [c4], [c16]]) := by
  refine t0_s0_b4_bun_1_raw.2.trans ?_
  rw [t0_s0_b4_bun_0_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 1 4 = 10485760 by decide, show stageW0 1 4 false = 27660621 by decide, show evalStageMom44PairSplitLen 1 4 = 5313556 by decide]

private theorem t0_s0_b4_bun_1_emp : t0_s0_b4_bun_1.isEmpty = false := by
  rw [show t0_s0_b4_bun_1 = t0_s0_b4_bun_1_raw.1 from rfl, t0_s0_b4_bun_1_raw.2, t0_s0_b4_bun_0_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b4_bun_2_raw : {xs : List (List ℕ) // xs = cond t0_s0_b4_bun_1.isEmpty [] ((let row := truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2); [streamChunkMomLit 10485760 27660621 5313556 2 row, [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 row]]))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b4_bun_2 : List (List ℕ) := t0_s0_b4_bun_2_raw.1

theorem t0_s0_b4_bun_2_eq : t0_s0_b4_bun_2 = (let row := truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 2); [streamChunk4Mom 1 2 row, [coarsenTruncChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 row]]) := by
  refine t0_s0_b4_bun_2_raw.2.trans ?_
  rw [t0_s0_b4_bun_1_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 1 4 = 10485760 by decide, show stageW0 1 4 false = 27660621 by decide, show evalStageMom44PairSplitLen 1 4 = 5313556 by decide]

private theorem t0_s0_b4_bun_2_emp : t0_s0_b4_bun_2.isEmpty = false := by
  rw [show t0_s0_b4_bun_2 = t0_s0_b4_bun_2_raw.1 from rfl, t0_s0_b4_bun_2_raw.2, t0_s0_b4_bun_1_emp, cond_false_eq]; dsimp only; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def t0_s0_b4_mom_3_raw : {xs : List ℕ // xs = cond t0_s0_b4_bun_2.isEmpty [] (streamChunkMomLit 10485760 27660621 5313556 3 (truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 3)))} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def t0_s0_b4_mom_3 : List ℕ := t0_s0_b4_mom_3_raw.1

theorem t0_s0_b4_mom_3_eq : t0_s0_b4_mom_3 = streamChunk4Mom 1 3 (truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3 (chunkSqAtZ 44 (Kchunk 1) (truncChunksZ 44 (Kchunk 1) (limStage 1 4) Ap2PowK1B2T0.b2_pre_s0) 3)) := by
  refine t0_s0_b4_mom_3_raw.2.trans ?_
  rw [t0_s0_b4_bun_2_emp, cond_false_eq]
  unfold streamChunk4Mom
  rw [show KStage 1 4 = 10485760 by decide, show stageW0 1 4 false = 27660621 by decide, show evalStageMom44PairSplitLen 1 4 = 5313556 by decide]

private theorem t0_s0_b4_mom_3_emp : t0_s0_b4_mom_3.isEmpty = false := by
  rw [show t0_s0_b4_mom_3 = t0_s0_b4_mom_3_raw.1 from rfl, t0_s0_b4_mom_3_raw.2, t0_s0_b4_bun_2_emp, cond_false_eq]; unfold streamChunkMomLit; rfl

end Ap2PowK1S34
end
