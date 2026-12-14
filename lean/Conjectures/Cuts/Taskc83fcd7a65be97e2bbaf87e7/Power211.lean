import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1A
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWideBias

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block211

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b1raw :
    {x : List (List ℕ) // x = mkB1_pos 2 1 1 Ap2PowC1A.c1_2.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b1 : List (List ℕ) := b1raw.1
theorem hb1 : BlockStagePos 2 1 1 1 b1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := Ap2PowC1A.c1_2_spec
  rw [b1, b1raw.2]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 2 (by decide)) hrow hfit hget

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2c0 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 2) 0 b1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 2) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2c1 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 2) 0 b1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 2) 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2c2 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 2) 0 b1 2).map (truncChunkZ 44 (Kchunk 2) (limStage 2 2) 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b2 : List (List ℕ) :=
  [b2c0.1, b2c1.1, b2c2.1]

theorem hb2 : BlockStagePos 2 1 1 2 b2 := by
  refine stage2Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    hb1 (by change 3 = nOutStage 2 2; decide) fun c hc => ?_
  have hn : nOutStage 2 2 = 3 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with
      rfl | rfl | rfl
  · exact b2c0.2
  · exact b2c1.2
  · exact b2c2.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c0 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 2) 0 (truncVecZ 44 (Kchunk 2) (limStage 2 3) b2) b1 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c1 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 2) 0 (truncVecZ 44 (Kchunk 2) (limStage 2 3) b2) b1 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 3) 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b3 : List (List ℕ) :=
  [b3c0.1, b3c1.1]

theorem hb3 : BlockStagePos 2 1 1 3 b3 := by
  refine stage3Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    hb1 hb2 (by change 2 = nOutStage 2 3; decide) fun c hc => ?_
  have hn : nOutStage 2 3 = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact b3c0.2
  · exact b3c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c0 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 2) 0 (truncVecZ 44 (Kchunk 2) (limStage 2 4) b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c1 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 2) 0 (truncVecZ 44 (Kchunk 2) (limStage 2 4) b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b4 : List (List ℕ) :=
  [b4c0.1, b4c1.1]

theorem hb4 : BlockStagePos 2 1 1 4 b4 := by
  refine stage4Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    hb2 (by change 2 = nOutStage 2 4; decide) fun c hc => ?_
  have hn : nOutStage 2 4 = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact b4c0.2
  · exact b4c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 (b1.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c1 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 (b1.getD 1 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_1 : List (List ℕ) :=
  [co5_1c0.1, co5_1c1.1]

private theorem co5_1_eq : co5_1 = coarsenTruncVecZ 2 44 (Kchunk 2 / 4) (limStage 2 5) b1 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb1.1]; decide)
    (by change 2 = nChunks (Kchunk 2 / 4) (limStage 2 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 2 / 4) (limStage 2 5) = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact co5_1c0.2
  · exact co5_1c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c1 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 (b4.getD 1 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_4 : List (List ℕ) :=
  [co5_4c0.1, co5_4c1.1]

private theorem co5_4_eq : co5_4 = coarsenTruncVecZ 2 44 (Kchunk 2 / 4) (limStage 2 5) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 2 = nChunks (Kchunk 2 / 4) (limStage 2 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 2 / 4) (limStage 2 5) = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact co5_4c0.2
  · exact co5_4c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b5raw :
    {x : List (List ℕ) // x = runStage5_pos_of_co 2 1 co5_1 co5_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b5 : List (List ℕ) := b5raw.1
theorem hb5 : BlockStagePos 2 1 1 5 b5 := by
  rw [b5, b5raw.2]
  exact stage5Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    hb1 hb4 co5_1_eq co5_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 2 / 16) (limStage 2 6) 0 (b2.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_2 : List (List ℕ) :=
  [co6_2c0.1]

private theorem co6_2_eq : co6_2 = coarsenTruncVecZ 4 44 (Kchunk 2 / 16) (limStage 2 6) b2 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb2.1]; decide)
    (by change 1 = nChunks (Kchunk 2 / 16) (limStage 2 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 2 / 16) (limStage 2 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_2c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 2 / 16) (limStage 2 6) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_4 : List (List ℕ) :=
  [co6_4c0.1]

private theorem co6_4_eq : co6_4 = coarsenTruncVecZ 4 44 (Kchunk 2 / 16) (limStage 2 6) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 2 / 16) (limStage 2 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 2 / 16) (limStage 2 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b6raw :
    {x : List (List ℕ) // x = runStage6_pos_of_co 2 1 co6_2 co6_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b6 : List (List ℕ) := b6raw.1
theorem hb6 : BlockStagePos 2 1 1 6 b6 := by
  rw [b6, b6raw.2]
  exact stage6Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    hb2 hb4 co6_2_eq co6_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 2 / 64) (limStage 2 7) 0 (b3.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_3 : List (List ℕ) :=
  [co7_3c0.1]

private theorem co7_3_eq : co7_3 = coarsenTruncVecZ 6 44 (Kchunk 2 / 64) (limStage 2 7) b3 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb3.1]; decide)
    (by change 1 = nChunks (Kchunk 2 / 64) (limStage 2 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 2 / 64) (limStage 2 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 2 / 64) (limStage 2 7) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_4 : List (List ℕ) :=
  [co7_4c0.1]

private theorem co7_4_eq : co7_4 = coarsenTruncVecZ 6 44 (Kchunk 2 / 64) (limStage 2 7) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 2 / 64) (limStage 2 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 2 / 64) (limStage 2 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b7raw :
    {x : List (List ℕ) // x = runStage7_pos_of_co 2 1 co7_3 co7_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b7 : List (List ℕ) := b7raw.1
theorem hb7 : BlockStagePos 2 1 1 7 b7 := by
  rw [b7, b7raw.2]
  exact stage7Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    hb3 hb4 co7_3_eq co7_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 2 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_0 : StageMomPosChSound 0 2 1 1 1 0 m01_0.1 := by
  rw [m01_0.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 2 (by decide) 1 (by decide))

private noncomputable def m01 : List (ℕ × ℕ) := [m01_0.1]

private theorem hm01 : StageMomPosSound 0 2 1 1 1 m01 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm01_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 2) (stageW0 0 2 2 false) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 18987327 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 0 2 2 false) (evalStageMom44PairSplitLen 0 2 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 18987327 1687233 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 2 false m02_0lo.1.1 m02_0lo.1.2 m02_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 2 true m02_0lo.1.1 m02_0lo.1.2 m02_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_0 : StageMomPosChSound 0 2 1 1 2 0 (m02_0false.1, m02_0true.1) := by
  rw [m02_0false.2, m02_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (2 : ℕ) ≠ 1) m02_0lo.2 m02_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 2 (by decide) 2 (by decide))

private noncomputable def m02 : List (ℕ × ℕ) := [(m02_0false.1, m02_0true.1)]

private theorem hm02 : StageMomPosSound 0 2 1 1 2 m02 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm02_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 3) (stageW0 0 2 3 false) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 15201598 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 3) (KStage 2 3) (stageW0 0 2 3 false) (evalStageMom44PairSplitLen 0 2 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 15201598 1687234 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 3 false m03_0lo.1.1 m03_0lo.1.2 m03_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 3 true m03_0lo.1.1 m03_0lo.1.2 m03_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_0 : StageMomPosChSound 0 2 1 1 3 0 (m03_0false.1, m03_0true.1) := by
  rw [m03_0false.2, m03_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (3 : ℕ) ≠ 1) m03_0lo.2 m03_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 2 (by decide) 3 (by decide))

private noncomputable def m03 : List (ℕ × ℕ) := [(m03_0false.1, m03_0true.1)]

private theorem hm03 : StageMomPosSound 0 2 1 1 3 m03 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm03_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 4) (stageW0 0 2 4 false) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 11415869 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 4) (KStage 2 4) (stageW0 0 2 4 false) (evalStageMom44PairSplitLen 0 2 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 11415869 1687235 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 4 false m04_0lo.1.1 m04_0lo.1.2 m04_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 4 true m04_0lo.1.1 m04_0lo.1.2 m04_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_0 : StageMomPosChSound 0 2 1 1 4 0 (m04_0false.1, m04_0true.1) := by
  rw [m04_0false.2, m04_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (4 : ℕ) ≠ 1) m04_0lo.2 m04_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 2 (by decide) 4 (by decide))

private noncomputable def m04 : List (ℕ × ℕ) := [(m04_0false.1, m04_0true.1)]

private theorem hm04 : StageMomPosSound 0 2 1 1 4 m04 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm04_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 5) (stageW0 0 2 5 false) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 1907534 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 5) (KStage 2 5) (stageW0 0 2 5 false) (evalStageMom44PairSplitLen 0 2 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 1907534 421810 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 5 false m05_0lo.1.1 m05_0lo.1.2 m05_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 5 true m05_0lo.1.1 m05_0lo.1.2 m05_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_0 : StageMomPosChSound 0 2 1 1 5 0 (m05_0false.1, m05_0true.1) := by
  rw [m05_0false.2, m05_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (5 : ℕ) ≠ 1) m05_0lo.2 m05_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 2 (by decide) 5 (by decide))

private noncomputable def m05 : List (ℕ × ℕ) := [(m05_0false.1, m05_0true.1)]

private theorem hm05 : StageMomPosSound 0 2 1 1 5 m05 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm05_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 6) (stageW0 0 2 6 false) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 240274 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 6) (KStage 2 6) (stageW0 0 2 6 false) (evalStageMom44PairSplitLen 0 2 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 20 655360 240274 105454 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 6 false m06_0lo.1.1 m06_0lo.1.2 m06_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 6 true m06_0lo.1.1 m06_0lo.1.2 m06_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_0 : StageMomPosChSound 0 2 1 1 6 0 (m06_0false.1, m06_0true.1) := by
  rw [m06_0false.2, m06_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (6 : ℕ) ≠ 1) m06_0lo.2 m06_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 2 (by decide) 6 (by decide))

private noncomputable def m06 : List (ℕ × ℕ) := [(m06_0false.1, m06_0true.1)]

private theorem hm06 : StageMomPosSound 0 2 1 1 6 m06 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm06_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 7) (stageW0 0 2 7 false) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 915 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 7) (KStage 2 7) (stageW0 0 2 7 false) (evalStageMom44PairSplitLen 0 2 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 18 163840 915 26365 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0false :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 7 false m07_0lo.1.1 m07_0lo.1.2 m07_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0true :
    {x : ℕ // x = evalStageMom44SideSplit 0 2 7 true m07_0lo.1.1 m07_0lo.1.2 m07_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_0 : StageMomPosChSound 0 2 1 1 7 0 (m07_0false.1, m07_0true.1) := by
  rw [m07_0false.2, m07_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 0 (by decide : (7 : ℕ) ≠ 1) m07_0lo.2 m07_0win.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 2 (by decide) 7 (by decide))

private noncomputable def m07 : List (ℕ × ℕ) := [(m07_0false.1, m07_0true.1)]

private theorem hm07 : StageMomPosSound 0 2 1 1 7 m07 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm07_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs0raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 1 bias20 m01 m02 m03 m04 m05 m06 m07} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs0 : List (ℕ × ℕ) := pairs0raw.1

theorem sound0 : PairSoundAt 0 2 1 1 pairs0 := by
  rw [pairs0, pairs0raw.2, bias20_eq]
  exact combineStageMomsPos_sound 0 (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide))
    hm01 hm02 hm03 hm04 hm05 hm06 hm07 (stageSmall 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 2 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_0 : StageMomPosChSound 1 2 1 1 1 0 m11_0.1 := by
  rw [m11_0.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 2 (by decide) 1 (by decide))

private noncomputable def m11 : List (ℕ × ℕ) := [m11_0.1]

private theorem hm11 : StageMomPosSound 1 2 1 1 1 m11 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 2) (stageW0 1 2 2 false) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 20674559 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 2) (KStage 2 2) (stageW0 1 2 2 false) (evalStageMom44PairSplitLen 1 2 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 20674559 727233 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 2 false m12_0lo.1.1 m12_0lo.1.2 m12_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 2 true m12_0lo.1.1 m12_0lo.1.2 m12_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_0 : StageMomPosChSound 1 2 1 1 2 0 (m12_0false.1, m12_0true.1) := by
  rw [m12_0false.2, m12_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (2 : ℕ) ≠ 1) m12_0lo.2 m12_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 2 (by decide) 2 (by decide))

private noncomputable def m12 : List (ℕ × ℕ) := [(m12_0false.1, m12_0true.1)]

private theorem hm12 : StageMomPosSound 1 2 1 1 2 m12 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 3) (stageW0 1 2 3 false) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 16888830 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 3) (KStage 2 3) (stageW0 1 2 3 false) (evalStageMom44PairSplitLen 1 2 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 16888830 727234 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 3 false m13_0lo.1.1 m13_0lo.1.2 m13_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 3 true m13_0lo.1.1 m13_0lo.1.2 m13_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_0 : StageMomPosChSound 1 2 1 1 3 0 (m13_0false.1, m13_0true.1) := by
  rw [m13_0false.2, m13_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (3 : ℕ) ≠ 1) m13_0lo.2 m13_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 2 (by decide) 3 (by decide))

private noncomputable def m13 : List (ℕ × ℕ) := [(m13_0false.1, m13_0true.1)]

private theorem hm13 : StageMomPosSound 1 2 1 1 3 m13 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 4) (stageW0 1 2 4 false) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 10485760 13103101 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 4) (KStage 2 4) (stageW0 1 2 4 false) (evalStageMom44PairSplitLen 1 2 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 24 10485760 13103101 727235 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 4 false m14_0lo.1.1 m14_0lo.1.2 m14_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 4 true m14_0lo.1.1 m14_0lo.1.2 m14_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_0 : StageMomPosChSound 1 2 1 1 4 0 (m14_0false.1, m14_0true.1) := by
  rw [m14_0false.2, m14_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (4 : ℕ) ≠ 1) m14_0lo.2 m14_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 2 (by decide) 4 (by decide))

private noncomputable def m14 : List (ℕ × ℕ) := [(m14_0false.1, m14_0true.1)]

private theorem hm14 : StageMomPosSound 1 2 1 1 4 m14 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 5) (stageW0 1 2 5 false) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 2621440 2329342 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 5) (KStage 2 5) (stageW0 1 2 5 false) (evalStageMom44PairSplitLen 1 2 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 22 2621440 2329342 181810 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 5 false m15_0lo.1.1 m15_0lo.1.2 m15_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 5 true m15_0lo.1.1 m15_0lo.1.2 m15_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_0 : StageMomPosChSound 1 2 1 1 5 0 (m15_0false.1, m15_0true.1) := by
  rw [m15_0false.2, m15_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (5 : ℕ) ≠ 1) m15_0lo.2 m15_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 2 (by decide) 5 (by decide))

private noncomputable def m15 : List (ℕ × ℕ) := [(m15_0false.1, m15_0true.1)]

private theorem hm15 : StageMomPosSound 1 2 1 1 5 m15 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 6) (stageW0 1 2 6 false) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 655360 345726 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 6) (KStage 2 6) (stageW0 1 2 6 false) (evalStageMom44PairSplitLen 1 2 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 20 655360 345726 45454 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 6 false m16_0lo.1.1 m16_0lo.1.2 m16_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 6 true m16_0lo.1.1 m16_0lo.1.2 m16_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_0 : StageMomPosChSound 1 2 1 1 6 0 (m16_0false.1, m16_0true.1) := by
  rw [m16_0false.2, m16_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (6 : ℕ) ≠ 1) m16_0lo.2 m16_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 2 (by decide) 6 (by decide))

private noncomputable def m16 : List (ℕ × ℕ) := [(m16_0false.1, m16_0true.1)]

private theorem hm16 : StageMomPosSound 1 2 1 1 6 m16 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0lo :
    {x : ℕ × ℕ // x = lowSumsRange44to30 (KStage 2 7) (stageW0 1 2 7 false) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = lowSumsRange44to30 163840 27278 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0win :
    {x : ℕ // x = extractWin44to30 (dChunk 2 7) (KStage 2 7) (stageW0 1 2 7 false) (evalStageMom44PairSplitLen 1 2 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ // x = extractWin44to30 18 163840 27278 11365 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0false :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 7 false m17_0lo.1.1 m17_0lo.1.2 m17_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0true :
    {x : ℕ // x = evalStageMom44SideSplit 1 2 7 true m17_0lo.1.1 m17_0lo.1.2 m17_0win.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_0 : StageMomPosChSound 1 2 1 1 7 0 (m17_0false.1, m17_0true.1) := by
  rw [m17_0false.2, m17_0true.2,
    evalStageMom44SideSplit_pair_pre_eq 1 (by decide : (7 : ℕ) ≠ 1) m17_0lo.2 m17_0win.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 2 (by decide) 7 (by decide))

private noncomputable def m17 : List (ℕ × ℕ) := [(m17_0false.1, m17_0true.1)]

private theorem hm17 : StageMomPosSound 1 2 1 1 7 m17 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs1raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 1 bias21 m11 m12 m13 m14 m15 m16 m17} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs1 : List (ℕ × ℕ) := pairs1raw.1

theorem sound1 : PairSoundAt 1 2 1 1 pairs1 := by
  rw [pairs1, pairs1raw.2, bias21_eq]
  exact combineStageMomsPos_sound 1 (by decide) (by decide) (by decide) (atom_logBin_supp 2 (by decide))
    hm11 hm12 hm13 hm14 hm15 hm16 hm17 (stageSmall 2 (by decide))

end Block211

end QuadAP.Power
