import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T3s0
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerBases

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block430

noncomputable def b1 : List (List ℕ) := Ap2PowK4T3s0.b1
theorem hb1 : BlockStagePos 4 0 3 1 b1 := Ap2PowK4T3s0.b1_sound

noncomputable def b2 : List (List ℕ) := Ap2PowK4T3s0.b2
theorem hb2 : BlockStagePos 4 0 3 2 b2 := Ap2PowK4T3s0.b2_sound

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c0 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 4) 2 (truncVecZ 44 (Kchunk 4) (limStage 4 3) b2) b1 0).map (truncChunkZ 44 (Kchunk 4) (limStage 4 3) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b3 : List (List ℕ) :=
  [b3c0.1]

theorem hb3 : BlockStagePos 4 0 3 3 b3 := by
  refine stage3Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide))
    hb1 hb2 (by change 1 = nOutStage 4 3; decide) fun c hc => ?_
  have hn : nOutStage 4 3 = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact b3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4raw :
    {x : List (List ℕ) // x = runStage4_pos_trim 4 3 b2} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b4 : List (List ℕ) := b4raw.1
theorem hb4 : BlockStagePos 4 0 3 4 b4 := by
  rw [b4, b4raw.2]
  exact stage4_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide)) hb2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 (b1.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_1 : List (List ℕ) :=
  [co5_1c0.1]

private theorem co5_1_eq : co5_1 = coarsenTruncVecZ 2 44 (Kchunk 4 / 4) (limStage 4 5) b1 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb1.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 4) (limStage 4 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 4 / 4) (limStage 4 5) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co5_1c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_4 : List (List ℕ) :=
  [co5_4c0.1]

private theorem co5_4_eq : co5_4 = coarsenTruncVecZ 2 44 (Kchunk 4 / 4) (limStage 4 5) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 4) (limStage 4 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 4 / 4) (limStage 4 5) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co5_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b5raw :
    {x : List (List ℕ) // x = runStage5_pos_of_co 4 3 co5_1 co5_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b5 : List (List ℕ) := b5raw.1
theorem hb5 : BlockStagePos 4 0 3 5 b5 := by
  rw [b5, b5raw.2]
  exact stage5Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide))
    hb1 hb4 co5_1_eq co5_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 (b2.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_2 : List (List ℕ) :=
  [co6_2c0.1]

private theorem co6_2_eq : co6_2 = coarsenTruncVecZ 4 44 (Kchunk 4 / 16) (limStage 4 6) b2 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb2.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 16) (limStage 4 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 4 / 16) (limStage 4 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_2c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_4 : List (List ℕ) :=
  [co6_4c0.1]

private theorem co6_4_eq : co6_4 = coarsenTruncVecZ 4 44 (Kchunk 4 / 16) (limStage 4 6) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 16) (limStage 4 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 4 / 16) (limStage 4 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b6raw :
    {x : List (List ℕ) // x = runStage6_pos_of_co 4 3 co6_2 co6_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b6 : List (List ℕ) := b6raw.1
theorem hb6 : BlockStagePos 4 0 3 6 b6 := by
  rw [b6, b6raw.2]
  exact stage6Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide))
    hb2 hb4 co6_2_eq co6_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 4 / 64) (limStage 4 7) 0 (b3.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_3 : List (List ℕ) :=
  [co7_3c0.1]

private theorem co7_3_eq : co7_3 = coarsenTruncVecZ 6 44 (Kchunk 4 / 64) (limStage 4 7) b3 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb3.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 64) (limStage 4 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 4 / 64) (limStage 4 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 4 / 64) (limStage 4 7) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_4 : List (List ℕ) :=
  [co7_4c0.1]

private theorem co7_4_eq : co7_4 = coarsenTruncVecZ 6 44 (Kchunk 4 / 64) (limStage 4 7) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 64) (limStage 4 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 4 / 64) (limStage 4 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b7raw :
    {x : List (List ℕ) // x = runStage7_pos_of_co 4 3 co7_3 co7_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b7 : List (List ℕ) := b7raw.1
theorem hb7 : BlockStagePos 4 0 3 7 b7 := by
  rw [b7, b7raw.2]
  exact stage7Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide))
    hb3 hb4 co7_3_eq co7_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 4 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_0 : StageMomPosChSound 0 4 0 3 1 0 m01_0.1 := by
  rw [m01_0.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_1 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 4 1 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_1 : StageMomPosChSound 0 4 0 3 1 1 m01_1.1 := by
  rw [m01_1.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_2 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 4 1 2 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_2 : StageMomPosChSound 0 4 0 3 1 2 m01_2.1 := by
  rw [m01_2.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_3 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 4 1 3 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_3 : StageMomPosChSound 0 4 0 3 1 3 m01_3.1 := by
  rw [m01_3.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

private noncomputable def m01 : List (ℕ × ℕ) := [m01_0.1, m01_1.1, m01_2.1, m01_3.1]

private theorem hm01 : StageMomPosSound 0 4 0 3 1 m01 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm01_0
  · exact hm01_1
  · exact hm01_2
  · exact hm01_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0 :
    {x : ℕ × ℕ // x = fixedPair 0 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 0 4 2 false) (evalStageMom44PairSplitLen 0 4 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 2 23 5242880 4746831 421809 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_0 : StageMomPosChSound 0 4 0 3 2 0 m02_0.1 := by
  rw [m02_0.2, fixedPair_eq 0 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_1 :
    {x : ℕ × ℕ // x = fixedPair 0 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 0 4 2 false) (evalStageMom44PairSplitLen 0 4 2) (b2.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 2 23 5242880 4746831 421809 (b2.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_1 : StageMomPosChSound 0 4 0 3 2 1 m02_1.1 := by
  rw [m02_1.2, fixedPair_eq 0 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_2 :
    {x : ℕ × ℕ // x = fixedPair 0 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 0 4 2 false) (evalStageMom44PairSplitLen 0 4 2) (b2.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 2 23 5242880 4746831 421809 (b2.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_2 : StageMomPosChSound 0 4 0 3 2 2 m02_2.1 := by
  rw [m02_2.2, fixedPair_eq 0 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_3 :
    {x : ℕ × ℕ // x = fixedPair 0 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 0 4 2 false) (evalStageMom44PairSplitLen 0 4 2) (b2.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 2 23 5242880 4746831 421809 (b2.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_3 : StageMomPosChSound 0 4 0 3 2 3 m02_3.1 := by
  rw [m02_3.2, fixedPair_eq 0 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

private noncomputable def m02 : List (ℕ × ℕ) := [m02_0.1, m02_1.1, m02_2.1, m02_3.1]

private theorem hm02 : StageMomPosSound 0 4 0 3 2 m02 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm02_0
  · exact hm02_1
  · exact hm02_2
  · exact hm02_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0 :
    {x : ℕ × ℕ // x = fixedPair 0 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 0 4 3 false) (evalStageMom44PairSplitLen 0 4 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 3 23 5242880 3800398 421810 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_0 : StageMomPosChSound 0 4 0 3 3 0 m03_0.1 := by
  rw [m03_0.2, fixedPair_eq 0 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_1 :
    {x : ℕ × ℕ // x = fixedPair 0 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 0 4 3 false) (evalStageMom44PairSplitLen 0 4 3) (b3.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 3 23 5242880 3800398 421810 (b3.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_1 : StageMomPosChSound 0 4 0 3 3 1 m03_1.1 := by
  rw [m03_1.2, fixedPair_eq 0 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_2 :
    {x : ℕ × ℕ // x = fixedPair 0 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 0 4 3 false) (evalStageMom44PairSplitLen 0 4 3) (b3.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 3 23 5242880 3800398 421810 (b3.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_2 : StageMomPosChSound 0 4 0 3 3 2 m03_2.1 := by
  rw [m03_2.2, fixedPair_eq 0 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_3 :
    {x : ℕ × ℕ // x = fixedPair 0 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 0 4 3 false) (evalStageMom44PairSplitLen 0 4 3) (b3.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 3 23 5242880 3800398 421810 (b3.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_3 : StageMomPosChSound 0 4 0 3 3 3 m03_3.1 := by
  rw [m03_3.2, fixedPair_eq 0 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

private noncomputable def m03 : List (ℕ × ℕ) := [m03_0.1, m03_1.1, m03_2.1, m03_3.1]

private theorem hm03 : StageMomPosSound 0 4 0 3 3 m03 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm03_0
  · exact hm03_1
  · exact hm03_2
  · exact hm03_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0 :
    {x : ℕ × ℕ // x = fixedPair 0 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 0 4 4 false) (evalStageMom44PairSplitLen 0 4 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 4 23 5242880 2853965 421811 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_0 : StageMomPosChSound 0 4 0 3 4 0 m04_0.1 := by
  rw [m04_0.2, fixedPair_eq 0 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_1 :
    {x : ℕ × ℕ // x = fixedPair 0 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 0 4 4 false) (evalStageMom44PairSplitLen 0 4 4) (b4.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 4 23 5242880 2853965 421811 (b4.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_1 : StageMomPosChSound 0 4 0 3 4 1 m04_1.1 := by
  rw [m04_1.2, fixedPair_eq 0 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_2 :
    {x : ℕ × ℕ // x = fixedPair 0 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 0 4 4 false) (evalStageMom44PairSplitLen 0 4 4) (b4.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 4 23 5242880 2853965 421811 (b4.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_2 : StageMomPosChSound 0 4 0 3 4 2 m04_2.1 := by
  rw [m04_2.2, fixedPair_eq 0 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_3 :
    {x : ℕ × ℕ // x = fixedPair 0 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 0 4 4 false) (evalStageMom44PairSplitLen 0 4 4) (b4.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 4 23 5242880 2853965 421811 (b4.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_3 : StageMomPosChSound 0 4 0 3 4 3 m04_3.1 := by
  rw [m04_3.2, fixedPair_eq 0 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

private noncomputable def m04 : List (ℕ × ℕ) := [m04_0.1, m04_1.1, m04_2.1, m04_3.1]

private theorem hm04 : StageMomPosSound 0 4 0 3 4 m04 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm04_0
  · exact hm04_1
  · exact hm04_2
  · exact hm04_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0 :
    {x : ℕ × ℕ // x = fixedPair 0 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 0 4 5 false) (evalStageMom44PairSplitLen 0 4 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 5 21 1310720 476882 105454 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_0 : StageMomPosChSound 0 4 0 3 5 0 m05_0.1 := by
  rw [m05_0.2, fixedPair_eq 0 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_1 :
    {x : ℕ × ℕ // x = fixedPair 0 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 0 4 5 false) (evalStageMom44PairSplitLen 0 4 5) (b5.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 5 21 1310720 476882 105454 (b5.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_1 : StageMomPosChSound 0 4 0 3 5 1 m05_1.1 := by
  rw [m05_1.2, fixedPair_eq 0 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_2 :
    {x : ℕ × ℕ // x = fixedPair 0 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 0 4 5 false) (evalStageMom44PairSplitLen 0 4 5) (b5.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 5 21 1310720 476882 105454 (b5.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_2 : StageMomPosChSound 0 4 0 3 5 2 m05_2.1 := by
  rw [m05_2.2, fixedPair_eq 0 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_3 :
    {x : ℕ × ℕ // x = fixedPair 0 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 0 4 5 false) (evalStageMom44PairSplitLen 0 4 5) (b5.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 5 21 1310720 476882 105454 (b5.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_3 : StageMomPosChSound 0 4 0 3 5 3 m05_3.1 := by
  rw [m05_3.2, fixedPair_eq 0 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

private noncomputable def m05 : List (ℕ × ℕ) := [m05_0.1, m05_1.1, m05_2.1, m05_3.1]

private theorem hm05 : StageMomPosSound 0 4 0 3 5 m05 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm05_0
  · exact hm05_1
  · exact hm05_2
  · exact hm05_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0 :
    {x : ℕ × ℕ // x = fixedPair 0 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 0 4 6 false) (evalStageMom44PairSplitLen 0 4 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 6 19 327680 60067 26365 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_0 : StageMomPosChSound 0 4 0 3 6 0 m06_0.1 := by
  rw [m06_0.2, fixedPair_eq 0 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_1 :
    {x : ℕ × ℕ // x = fixedPair 0 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 0 4 6 false) (evalStageMom44PairSplitLen 0 4 6) (b6.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 6 19 327680 60067 26365 (b6.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_1 : StageMomPosChSound 0 4 0 3 6 1 m06_1.1 := by
  rw [m06_1.2, fixedPair_eq 0 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_2 :
    {x : ℕ × ℕ // x = fixedPair 0 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 0 4 6 false) (evalStageMom44PairSplitLen 0 4 6) (b6.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 6 19 327680 60067 26365 (b6.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_2 : StageMomPosChSound 0 4 0 3 6 2 m06_2.1 := by
  rw [m06_2.2, fixedPair_eq 0 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_3 :
    {x : ℕ × ℕ // x = fixedPair 0 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 0 4 6 false) (evalStageMom44PairSplitLen 0 4 6) (b6.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 6 19 327680 60067 26365 (b6.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_3 : StageMomPosChSound 0 4 0 3 6 3 m06_3.1 := by
  rw [m06_3.2, fixedPair_eq 0 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

private noncomputable def m06 : List (ℕ × ℕ) := [m06_0.1, m06_1.1, m06_2.1, m06_3.1]

private theorem hm06 : StageMomPosSound 0 4 0 3 6 m06 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm06_0
  · exact hm06_1
  · exact hm06_2
  · exact hm06_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0 :
    {x : ℕ × ℕ // x = fixedPair 0 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 0 4 7 false) (evalStageMom44PairSplitLen 0 4 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 7 17 81920 228 6592 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_0 : StageMomPosChSound 0 4 0 3 7 0 m07_0.1 := by
  rw [m07_0.2, fixedPair_eq 0 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_1 :
    {x : ℕ × ℕ // x = fixedPair 0 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 0 4 7 false) (evalStageMom44PairSplitLen 0 4 7) (b7.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 7 17 81920 228 6592 (b7.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_1 : StageMomPosChSound 0 4 0 3 7 1 m07_1.1 := by
  rw [m07_1.2, fixedPair_eq 0 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_2 :
    {x : ℕ × ℕ // x = fixedPair 0 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 0 4 7 false) (evalStageMom44PairSplitLen 0 4 7) (b7.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 7 17 81920 228 6592 (b7.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_2 : StageMomPosChSound 0 4 0 3 7 2 m07_2.1 := by
  rw [m07_2.2, fixedPair_eq 0 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_3 :
    {x : ℕ × ℕ // x = fixedPair 0 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 0 4 7 false) (evalStageMom44PairSplitLen 0 4 7) (b7.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 4 7 17 81920 228 6592 (b7.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_3 : StageMomPosChSound 0 4 0 3 7 3 m07_3.1 := by
  rw [m07_3.2, fixedPair_eq 0 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

private noncomputable def m07 : List (ℕ × ℕ) := [m07_0.1, m07_1.1, m07_2.1, m07_3.1]

private theorem hm07 : StageMomPosSound 0 4 0 3 7 m07 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm07_0
  · exact hm07_1
  · exact hm07_2
  · exact hm07_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs0raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 3 bias40 m01 m02 m03 m04 m05 m06 m07} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs0 : List (ℕ × ℕ) := pairs0raw.1

theorem sound0 : PairSoundAt 0 4 0 3 pairs0 := by
  rw [pairs0, pairs0raw.2, bias40_eq]
  exact combineStageMomsPos_sound 0 (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide))
    hm01 hm02 hm03 hm04 hm05 hm06 hm07 (stageSmall 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 4 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_0 : StageMomPosChSound 1 4 0 3 1 0 m11_0.1 := by
  rw [m11_0.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_1 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 4 1 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_1 : StageMomPosChSound 1 4 0 3 1 1 m11_1.1 := by
  rw [m11_1.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_2 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 4 1 2 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_2 : StageMomPosChSound 1 4 0 3 1 2 m11_2.1 := by
  rw [m11_2.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_3 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 4 1 3 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_3 : StageMomPosChSound 1 4 0 3 1 3 m11_3.1 := by
  rw [m11_3.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 4 (by decide) 1 (by decide))

private noncomputable def m11 : List (ℕ × ℕ) := [m11_0.1, m11_1.1, m11_2.1, m11_3.1]

private theorem hm11 : StageMomPosSound 1 4 0 3 1 m11 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm11_0
  · exact hm11_1
  · exact hm11_2
  · exact hm11_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0 :
    {x : ℕ × ℕ // x = fixedPair 1 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 1 4 2 false) (evalStageMom44PairSplitLen 1 4 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 2 23 5242880 5168639 181809 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_0 : StageMomPosChSound 1 4 0 3 2 0 m12_0.1 := by
  rw [m12_0.2, fixedPair_eq 1 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_1 :
    {x : ℕ × ℕ // x = fixedPair 1 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 1 4 2 false) (evalStageMom44PairSplitLen 1 4 2) (b2.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 2 23 5242880 5168639 181809 (b2.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_1 : StageMomPosChSound 1 4 0 3 2 1 m12_1.1 := by
  rw [m12_1.2, fixedPair_eq 1 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_2 :
    {x : ℕ × ℕ // x = fixedPair 1 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 1 4 2 false) (evalStageMom44PairSplitLen 1 4 2) (b2.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 2 23 5242880 5168639 181809 (b2.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_2 : StageMomPosChSound 1 4 0 3 2 2 m12_2.1 := by
  rw [m12_2.2, fixedPair_eq 1 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_3 :
    {x : ℕ × ℕ // x = fixedPair 1 4 2 (dChunk 4 2) (KStage 4 2) (stageW0 1 4 2 false) (evalStageMom44PairSplitLen 1 4 2) (b2.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 2 23 5242880 5168639 181809 (b2.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_3 : StageMomPosChSound 1 4 0 3 2 3 m12_3.1 := by
  rw [m12_3.2, fixedPair_eq 1 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 4 (by decide) 2 (by decide))

private noncomputable def m12 : List (ℕ × ℕ) := [m12_0.1, m12_1.1, m12_2.1, m12_3.1]

private theorem hm12 : StageMomPosSound 1 4 0 3 2 m12 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm12_0
  · exact hm12_1
  · exact hm12_2
  · exact hm12_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0 :
    {x : ℕ × ℕ // x = fixedPair 1 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 1 4 3 false) (evalStageMom44PairSplitLen 1 4 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 3 23 5242880 4222206 181810 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_0 : StageMomPosChSound 1 4 0 3 3 0 m13_0.1 := by
  rw [m13_0.2, fixedPair_eq 1 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_1 :
    {x : ℕ × ℕ // x = fixedPair 1 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 1 4 3 false) (evalStageMom44PairSplitLen 1 4 3) (b3.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 3 23 5242880 4222206 181810 (b3.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_1 : StageMomPosChSound 1 4 0 3 3 1 m13_1.1 := by
  rw [m13_1.2, fixedPair_eq 1 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_2 :
    {x : ℕ × ℕ // x = fixedPair 1 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 1 4 3 false) (evalStageMom44PairSplitLen 1 4 3) (b3.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 3 23 5242880 4222206 181810 (b3.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_2 : StageMomPosChSound 1 4 0 3 3 2 m13_2.1 := by
  rw [m13_2.2, fixedPair_eq 1 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_3 :
    {x : ℕ × ℕ // x = fixedPair 1 4 3 (dChunk 4 3) (KStage 4 3) (stageW0 1 4 3 false) (evalStageMom44PairSplitLen 1 4 3) (b3.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 3 23 5242880 4222206 181810 (b3.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_3 : StageMomPosChSound 1 4 0 3 3 3 m13_3.1 := by
  rw [m13_3.2, fixedPair_eq 1 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 4 (by decide) 3 (by decide))

private noncomputable def m13 : List (ℕ × ℕ) := [m13_0.1, m13_1.1, m13_2.1, m13_3.1]

private theorem hm13 : StageMomPosSound 1 4 0 3 3 m13 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm13_0
  · exact hm13_1
  · exact hm13_2
  · exact hm13_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0 :
    {x : ℕ × ℕ // x = fixedPair 1 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 1 4 4 false) (evalStageMom44PairSplitLen 1 4 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 4 23 5242880 3275773 181811 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_0 : StageMomPosChSound 1 4 0 3 4 0 m14_0.1 := by
  rw [m14_0.2, fixedPair_eq 1 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_1 :
    {x : ℕ × ℕ // x = fixedPair 1 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 1 4 4 false) (evalStageMom44PairSplitLen 1 4 4) (b4.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 4 23 5242880 3275773 181811 (b4.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_1 : StageMomPosChSound 1 4 0 3 4 1 m14_1.1 := by
  rw [m14_1.2, fixedPair_eq 1 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_2 :
    {x : ℕ × ℕ // x = fixedPair 1 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 1 4 4 false) (evalStageMom44PairSplitLen 1 4 4) (b4.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 4 23 5242880 3275773 181811 (b4.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_2 : StageMomPosChSound 1 4 0 3 4 2 m14_2.1 := by
  rw [m14_2.2, fixedPair_eq 1 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_3 :
    {x : ℕ × ℕ // x = fixedPair 1 4 4 (dChunk 4 4) (KStage 4 4) (stageW0 1 4 4 false) (evalStageMom44PairSplitLen 1 4 4) (b4.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 4 23 5242880 3275773 181811 (b4.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_3 : StageMomPosChSound 1 4 0 3 4 3 m14_3.1 := by
  rw [m14_3.2, fixedPair_eq 1 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 4 (by decide) 4 (by decide))

private noncomputable def m14 : List (ℕ × ℕ) := [m14_0.1, m14_1.1, m14_2.1, m14_3.1]

private theorem hm14 : StageMomPosSound 1 4 0 3 4 m14 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm14_0
  · exact hm14_1
  · exact hm14_2
  · exact hm14_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0 :
    {x : ℕ × ℕ // x = fixedPair 1 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 1 4 5 false) (evalStageMom44PairSplitLen 1 4 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 5 21 1310720 582334 45454 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_0 : StageMomPosChSound 1 4 0 3 5 0 m15_0.1 := by
  rw [m15_0.2, fixedPair_eq 1 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_1 :
    {x : ℕ × ℕ // x = fixedPair 1 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 1 4 5 false) (evalStageMom44PairSplitLen 1 4 5) (b5.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 5 21 1310720 582334 45454 (b5.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_1 : StageMomPosChSound 1 4 0 3 5 1 m15_1.1 := by
  rw [m15_1.2, fixedPair_eq 1 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_2 :
    {x : ℕ × ℕ // x = fixedPair 1 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 1 4 5 false) (evalStageMom44PairSplitLen 1 4 5) (b5.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 5 21 1310720 582334 45454 (b5.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_2 : StageMomPosChSound 1 4 0 3 5 2 m15_2.1 := by
  rw [m15_2.2, fixedPair_eq 1 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_3 :
    {x : ℕ × ℕ // x = fixedPair 1 4 5 (dChunk 4 5) (KStage 4 5) (stageW0 1 4 5 false) (evalStageMom44PairSplitLen 1 4 5) (b5.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 5 21 1310720 582334 45454 (b5.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_3 : StageMomPosChSound 1 4 0 3 5 3 m15_3.1 := by
  rw [m15_3.2, fixedPair_eq 1 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 4 (by decide) 5 (by decide))

private noncomputable def m15 : List (ℕ × ℕ) := [m15_0.1, m15_1.1, m15_2.1, m15_3.1]

private theorem hm15 : StageMomPosSound 1 4 0 3 5 m15 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm15_0
  · exact hm15_1
  · exact hm15_2
  · exact hm15_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0 :
    {x : ℕ × ℕ // x = fixedPair 1 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 1 4 6 false) (evalStageMom44PairSplitLen 1 4 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 6 19 327680 86430 11365 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_0 : StageMomPosChSound 1 4 0 3 6 0 m16_0.1 := by
  rw [m16_0.2, fixedPair_eq 1 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_1 :
    {x : ℕ × ℕ // x = fixedPair 1 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 1 4 6 false) (evalStageMom44PairSplitLen 1 4 6) (b6.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 6 19 327680 86430 11365 (b6.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_1 : StageMomPosChSound 1 4 0 3 6 1 m16_1.1 := by
  rw [m16_1.2, fixedPair_eq 1 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_2 :
    {x : ℕ × ℕ // x = fixedPair 1 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 1 4 6 false) (evalStageMom44PairSplitLen 1 4 6) (b6.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 6 19 327680 86430 11365 (b6.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_2 : StageMomPosChSound 1 4 0 3 6 2 m16_2.1 := by
  rw [m16_2.2, fixedPair_eq 1 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_3 :
    {x : ℕ × ℕ // x = fixedPair 1 4 6 (dChunk 4 6) (KStage 4 6) (stageW0 1 4 6 false) (evalStageMom44PairSplitLen 1 4 6) (b6.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 6 19 327680 86430 11365 (b6.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_3 : StageMomPosChSound 1 4 0 3 6 3 m16_3.1 := by
  rw [m16_3.2, fixedPair_eq 1 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 4 (by decide) 6 (by decide))

private noncomputable def m16 : List (ℕ × ℕ) := [m16_0.1, m16_1.1, m16_2.1, m16_3.1]

private theorem hm16 : StageMomPosSound 1 4 0 3 6 m16 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm16_0
  · exact hm16_1
  · exact hm16_2
  · exact hm16_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0 :
    {x : ℕ × ℕ // x = fixedPair 1 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 1 4 7 false) (evalStageMom44PairSplitLen 1 4 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 7 17 81920 6818 2843 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_0 : StageMomPosChSound 1 4 0 3 7 0 m17_0.1 := by
  rw [m17_0.2, fixedPair_eq 1 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_1 :
    {x : ℕ × ℕ // x = fixedPair 1 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 1 4 7 false) (evalStageMom44PairSplitLen 1 4 7) (b7.map fun xs => xs.getD 1 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 7 17 81920 6818 2843 (b7.map fun xs => xs.getD 1 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_1 : StageMomPosChSound 1 4 0 3 7 1 m17_1.1 := by
  rw [m17_1.2, fixedPair_eq 1 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_2 :
    {x : ℕ × ℕ // x = fixedPair 1 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 1 4 7 false) (evalStageMom44PairSplitLen 1 4 7) (b7.map fun xs => xs.getD 2 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 7 17 81920 6818 2843 (b7.map fun xs => xs.getD 2 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_2 : StageMomPosChSound 1 4 0 3 7 2 m17_2.1 := by
  rw [m17_2.2, fixedPair_eq 1 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_3 :
    {x : ℕ × ℕ // x = fixedPair 1 4 7 (dChunk 4 7) (KStage 4 7) (stageW0 1 4 7 false) (evalStageMom44PairSplitLen 1 4 7) (b7.map fun xs => xs.getD 3 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 4 7 17 81920 6818 2843 (b7.map fun xs => xs.getD 3 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_3 : StageMomPosChSound 1 4 0 3 7 3 m17_3.1 := by
  rw [m17_3.2, fixedPair_eq 1 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 4 (by decide) 7 (by decide))

private noncomputable def m17 : List (ℕ × ℕ) := [m17_0.1, m17_1.1, m17_2.1, m17_3.1]

private theorem hm17 : StageMomPosSound 1 4 0 3 7 m17 := by
  refine ⟨by change 4 = 2 ^ (3 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (3 - 1 : ℕ) = (4 : ℕ) := by decide
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact hm17_0
  · exact hm17_1
  · exact hm17_2
  · exact hm17_3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs1raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 3 bias41 m11 m12 m13 m14 m15 m16 m17} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs1 : List (ℕ × ℕ) := pairs1raw.1

theorem sound1 : PairSoundAt 1 4 0 3 pairs1 := by
  rw [pairs1, pairs1raw.2, bias41_eq]
  exact combineStageMomsPos_sound 1 (by decide) (by decide) (by decide) (atom_logBin_supp 4 (by decide))
    hm11 hm12 hm13 hm14 hm15 hm16 hm17 (stageSmall 4 (by decide))

end Block430

end QuadAP.Power
