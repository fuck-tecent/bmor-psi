import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerBases

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block310

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b1raw :
    {x : List (List ℕ) // x = mkB1_pos 3 0 1 Ap2PowC1B.c1_3.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b1 : List (List ℕ) := b1raw.1
theorem hb1 : BlockStagePos 3 0 1 1 b1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := Ap2PowC1B.c1_3_spec
  rw [b1, b1raw.2]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2raw :
    {x : List (List ℕ) // x = runStage2_pos_trim 3 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b2 : List (List ℕ) := b2raw.1
theorem hb2 : BlockStagePos 3 0 1 2 b2 := by
  rw [b2, b2raw.2]
  exact stage2_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) hb1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c0 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 3) 0 (truncVecZ 44 (Kchunk 3) (limStage 3 3) b2) b1 0).map (truncChunkZ 44 (Kchunk 3) (limStage 3 3) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b3 : List (List ℕ) :=
  [b3c0.1]

theorem hb3 : BlockStagePos 3 0 1 3 b3 := by
  refine stage3Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb1 hb2 (by change 1 = nOutStage 3 3; decide) fun c hc => ?_
  have hn : nOutStage 3 3 = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact b3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4raw :
    {x : List (List ℕ) // x = runStage4_pos_trim 3 1 b2} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b4 : List (List ℕ) := b4raw.1
theorem hb4 : BlockStagePos 3 0 1 4 b4 := by
  rw [b4, b4raw.2]
  exact stage4_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) hb2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 3 / 4) (limStage 3 5) 0 (b1.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_1 : List (List ℕ) :=
  [co5_1c0.1]

private theorem co5_1_eq : co5_1 = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) b1 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb1.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 4) (limStage 3 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 4) (limStage 3 5) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co5_1c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 3 / 4) (limStage 3 5) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_4 : List (List ℕ) :=
  [co5_4c0.1]

private theorem co5_4_eq : co5_4 = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 4) (limStage 3 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 4) (limStage 3 5) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co5_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b5raw :
    {x : List (List ℕ) // x = runStage5_pos_of_co 3 1 co5_1 co5_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b5 : List (List ℕ) := b5raw.1
theorem hb5 : BlockStagePos 3 0 1 5 b5 := by
  rw [b5, b5raw.2]
  exact stage5Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb1 hb4 co5_1_eq co5_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 3 / 16) (limStage 3 6) 0 (b2.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_2 : List (List ℕ) :=
  [co6_2c0.1]

private theorem co6_2_eq : co6_2 = coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) b2 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb2.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 16) (limStage 3 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 16) (limStage 3 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_2c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 3 / 16) (limStage 3 6) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_4 : List (List ℕ) :=
  [co6_4c0.1]

private theorem co6_4_eq : co6_4 = coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 16) (limStage 3 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 16) (limStage 3 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b6raw :
    {x : List (List ℕ) // x = runStage6_pos_of_co 3 1 co6_2 co6_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b6 : List (List ℕ) := b6raw.1
theorem hb6 : BlockStagePos 3 0 1 6 b6 := by
  rw [b6, b6raw.2]
  exact stage6Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb2 hb4 co6_2_eq co6_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 3 / 64) (limStage 3 7) 0 (b3.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_3 : List (List ℕ) :=
  [co7_3c0.1]

private theorem co7_3_eq : co7_3 = coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) b3 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb3.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 64) (limStage 3 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 64) (limStage 3 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 3 / 64) (limStage 3 7) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_4 : List (List ℕ) :=
  [co7_4c0.1]

private theorem co7_4_eq : co7_4 = coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 64) (limStage 3 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 64) (limStage 3 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b7raw :
    {x : List (List ℕ) // x = runStage7_pos_of_co 3 1 co7_3 co7_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b7 : List (List ℕ) := b7raw.1
theorem hb7 : BlockStagePos 3 0 1 7 b7 := by
  rw [b7, b7raw.2]
  exact stage7Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb3 hb4 co7_3_eq co7_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 3 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_0 : StageMomPosChSound 0 3 0 1 1 0 m01_0.1 := by
  rw [m01_0.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 3 (by decide) 1 (by decide))

private noncomputable def m01 : List (ℕ × ℕ) := [m01_0.1]

private theorem hm01 : StageMomPosSound 0 3 0 1 1 m01 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm01_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 2 (dChunk 3 2) (KStage 3 2) (stageW0 0 3 2 false) (evalStageMom44PairSplitLen 0 3 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 2 24 10485760 9493663 843617 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_0 : StageMomPosChSound 0 3 0 1 2 0 m02_0.1 := by
  rw [m02_0.2, fixedPair_eq 0 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 3 (by decide) 2 (by decide))

private noncomputable def m02 : List (ℕ × ℕ) := [m02_0.1]

private theorem hm02 : StageMomPosSound 0 3 0 1 2 m02 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm02_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 3 (dChunk 3 3) (KStage 3 3) (stageW0 0 3 3 false) (evalStageMom44PairSplitLen 0 3 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 3 24 10485760 7600798 843618 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_0 : StageMomPosChSound 0 3 0 1 3 0 m03_0.1 := by
  rw [m03_0.2, fixedPair_eq 0 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 3 (by decide) 3 (by decide))

private noncomputable def m03 : List (ℕ × ℕ) := [m03_0.1]

private theorem hm03 : StageMomPosSound 0 3 0 1 3 m03 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm03_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 4 (dChunk 3 4) (KStage 3 4) (stageW0 0 3 4 false) (evalStageMom44PairSplitLen 0 3 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 4 24 10485760 5707933 843619 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_0 : StageMomPosChSound 0 3 0 1 4 0 m04_0.1 := by
  rw [m04_0.2, fixedPair_eq 0 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 3 (by decide) 4 (by decide))

private noncomputable def m04 : List (ℕ × ℕ) := [m04_0.1]

private theorem hm04 : StageMomPosSound 0 3 0 1 4 m04 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm04_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 5 (dChunk 3 5) (KStage 3 5) (stageW0 0 3 5 false) (evalStageMom44PairSplitLen 0 3 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 5 22 2621440 953766 210906 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_0 : StageMomPosChSound 0 3 0 1 5 0 m05_0.1 := by
  rw [m05_0.2, fixedPair_eq 0 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 3 (by decide) 5 (by decide))

private noncomputable def m05 : List (ℕ × ℕ) := [m05_0.1]

private theorem hm05 : StageMomPosSound 0 3 0 1 5 m05 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm05_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 6 (dChunk 3 6) (KStage 3 6) (stageW0 0 3 6 false) (evalStageMom44PairSplitLen 0 3 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 6 20 655360 120136 52728 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_0 : StageMomPosChSound 0 3 0 1 6 0 m06_0.1 := by
  rw [m06_0.2, fixedPair_eq 0 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 3 (by decide) 6 (by decide))

private noncomputable def m06 : List (ℕ × ℕ) := [m06_0.1]

private theorem hm06 : StageMomPosSound 0 3 0 1 6 m06 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm06_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 7 (dChunk 3 7) (KStage 3 7) (stageW0 0 3 7 false) (evalStageMom44PairSplitLen 0 3 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 7 18 163840 457 13183 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_0 : StageMomPosChSound 0 3 0 1 7 0 m07_0.1 := by
  rw [m07_0.2, fixedPair_eq 0 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 3 (by decide) 7 (by decide))

private noncomputable def m07 : List (ℕ × ℕ) := [m07_0.1]

private theorem hm07 : StageMomPosSound 0 3 0 1 7 m07 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm07_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs0raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 1 bias30 m01 m02 m03 m04 m05 m06 m07} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs0 : List (ℕ × ℕ) := pairs0raw.1

theorem sound0 : PairSoundAt 0 3 0 1 pairs0 := by
  rw [pairs0, pairs0raw.2, bias30_eq]
  exact combineStageMomsPos_sound 0 (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide))
    hm01 hm02 hm03 hm04 hm05 hm06 hm07 (stageSmall 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 3 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_0 : StageMomPosChSound 1 3 0 1 1 0 m11_0.1 := by
  rw [m11_0.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 3 (by decide) 1 (by decide))

private noncomputable def m11 : List (ℕ × ℕ) := [m11_0.1]

private theorem hm11 : StageMomPosSound 1 3 0 1 1 m11 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 2 (dChunk 3 2) (KStage 3 2) (stageW0 1 3 2 false) (evalStageMom44PairSplitLen 1 3 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 2 24 10485760 10337279 363617 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_0 : StageMomPosChSound 1 3 0 1 2 0 m12_0.1 := by
  rw [m12_0.2, fixedPair_eq 1 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 3 (by decide) 2 (by decide))

private noncomputable def m12 : List (ℕ × ℕ) := [m12_0.1]

private theorem hm12 : StageMomPosSound 1 3 0 1 2 m12 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 3 (dChunk 3 3) (KStage 3 3) (stageW0 1 3 3 false) (evalStageMom44PairSplitLen 1 3 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 3 24 10485760 8444414 363618 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_0 : StageMomPosChSound 1 3 0 1 3 0 m13_0.1 := by
  rw [m13_0.2, fixedPair_eq 1 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 3 (by decide) 3 (by decide))

private noncomputable def m13 : List (ℕ × ℕ) := [m13_0.1]

private theorem hm13 : StageMomPosSound 1 3 0 1 3 m13 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 4 (dChunk 3 4) (KStage 3 4) (stageW0 1 3 4 false) (evalStageMom44PairSplitLen 1 3 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 4 24 10485760 6551549 363619 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_0 : StageMomPosChSound 1 3 0 1 4 0 m14_0.1 := by
  rw [m14_0.2, fixedPair_eq 1 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 3 (by decide) 4 (by decide))

private noncomputable def m14 : List (ℕ × ℕ) := [m14_0.1]

private theorem hm14 : StageMomPosSound 1 3 0 1 4 m14 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 5 (dChunk 3 5) (KStage 3 5) (stageW0 1 3 5 false) (evalStageMom44PairSplitLen 1 3 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 5 22 2621440 1164670 90906 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_0 : StageMomPosChSound 1 3 0 1 5 0 m15_0.1 := by
  rw [m15_0.2, fixedPair_eq 1 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 3 (by decide) 5 (by decide))

private noncomputable def m15 : List (ℕ × ℕ) := [m15_0.1]

private theorem hm15 : StageMomPosSound 1 3 0 1 5 m15 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 6 (dChunk 3 6) (KStage 3 6) (stageW0 1 3 6 false) (evalStageMom44PairSplitLen 1 3 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 6 20 655360 172862 22728 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_0 : StageMomPosChSound 1 3 0 1 6 0 m16_0.1 := by
  rw [m16_0.2, fixedPair_eq 1 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 3 (by decide) 6 (by decide))

private noncomputable def m16 : List (ℕ × ℕ) := [m16_0.1]

private theorem hm16 : StageMomPosSound 1 3 0 1 6 m16 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 7 (dChunk 3 7) (KStage 3 7) (stageW0 1 3 7 false) (evalStageMom44PairSplitLen 1 3 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 7 18 163840 13638 5684 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_0 : StageMomPosChSound 1 3 0 1 7 0 m17_0.1 := by
  rw [m17_0.2, fixedPair_eq 1 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 3 (by decide) 7 (by decide))

private noncomputable def m17 : List (ℕ × ℕ) := [m17_0.1]

private theorem hm17 : StageMomPosSound 1 3 0 1 7 m17 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs1raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 1 bias31 m11 m12 m13 m14 m15 m16 m17} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs1 : List (ℕ × ℕ) := pairs1raw.1

theorem sound1 : PairSoundAt 1 3 0 1 pairs1 := by
  rw [pairs1, pairs1raw.2, bias31_eq]
  exact combineStageMomsPos_sound 1 (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide))
    hm11 hm12 hm13 hm14 hm15 hm16 hm17 (stageSmall 3 (by decide))

end Block310

namespace Block311

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b1raw :
    {x : List (List ℕ) // x = mkB1_pos 3 1 1 Ap2PowC1B.c1_3.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b1 : List (List ℕ) := b1raw.1
theorem hb1 : BlockStagePos 3 1 1 1 b1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := Ap2PowC1B.c1_3_spec
  rw [b1, b1raw.2]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 3 (by decide)) hrow hfit hget

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2raw :
    {x : List (List ℕ) // x = runStage2_pos_trim 3 1 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b2 : List (List ℕ) := b2raw.1
theorem hb2 : BlockStagePos 3 1 1 2 b2 := by
  rw [b2, b2raw.2]
  exact stage2_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) hb1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c0 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 3) 0 (truncVecZ 44 (Kchunk 3) (limStage 3 3) b2) b1 0).map (truncChunkZ 44 (Kchunk 3) (limStage 3 3) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b3 : List (List ℕ) :=
  [b3c0.1]

theorem hb3 : BlockStagePos 3 1 1 3 b3 := by
  refine stage3Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb1 hb2 (by change 1 = nOutStage 3 3; decide) fun c hc => ?_
  have hn : nOutStage 3 3 = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact b3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4raw :
    {x : List (List ℕ) // x = runStage4_pos_trim 3 1 b2} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b4 : List (List ℕ) := b4raw.1
theorem hb4 : BlockStagePos 3 1 1 4 b4 := by
  rw [b4, b4raw.2]
  exact stage4_pos_trim_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide)) hb2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 3 / 4) (limStage 3 5) 0 (b1.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_1 : List (List ℕ) :=
  [co5_1c0.1]

private theorem co5_1_eq : co5_1 = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) b1 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb1.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 4) (limStage 3 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 4) (limStage 3 5) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co5_1c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 3 / 4) (limStage 3 5) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_4 : List (List ℕ) :=
  [co5_4c0.1]

private theorem co5_4_eq : co5_4 = coarsenTruncVecZ 2 44 (Kchunk 3 / 4) (limStage 3 5) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 4) (limStage 3 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 4) (limStage 3 5) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co5_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b5raw :
    {x : List (List ℕ) // x = runStage5_pos_of_co 3 1 co5_1 co5_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b5 : List (List ℕ) := b5raw.1
theorem hb5 : BlockStagePos 3 1 1 5 b5 := by
  rw [b5, b5raw.2]
  exact stage5Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb1 hb4 co5_1_eq co5_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 3 / 16) (limStage 3 6) 0 (b2.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_2 : List (List ℕ) :=
  [co6_2c0.1]

private theorem co6_2_eq : co6_2 = coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) b2 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb2.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 16) (limStage 3 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 16) (limStage 3 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_2c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 3 / 16) (limStage 3 6) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_4 : List (List ℕ) :=
  [co6_4c0.1]

private theorem co6_4_eq : co6_4 = coarsenTruncVecZ 4 44 (Kchunk 3 / 16) (limStage 3 6) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 16) (limStage 3 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 16) (limStage 3 6) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co6_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b6raw :
    {x : List (List ℕ) // x = runStage6_pos_of_co 3 1 co6_2 co6_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b6 : List (List ℕ) := b6raw.1
theorem hb6 : BlockStagePos 3 1 1 6 b6 := by
  rw [b6, b6raw.2]
  exact stage6Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb2 hb4 co6_2_eq co6_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 3 / 64) (limStage 3 7) 0 (b3.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_3 : List (List ℕ) :=
  [co7_3c0.1]

private theorem co7_3_eq : co7_3 = coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) b3 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb3.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 64) (limStage 3 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 64) (limStage 3 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 3 / 64) (limStage 3 7) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_4 : List (List ℕ) :=
  [co7_4c0.1]

private theorem co7_4_eq : co7_4 = coarsenTruncVecZ 6 44 (Kchunk 3 / 64) (limStage 3 7) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 3 / 64) (limStage 3 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 3 / 64) (limStage 3 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b7raw :
    {x : List (List ℕ) // x = runStage7_pos_of_co 3 1 co7_3 co7_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b7 : List (List ℕ) := b7raw.1
theorem hb7 : BlockStagePos 3 1 1 7 b7 := by
  rw [b7, b7raw.2]
  exact stage7Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide)) (scalar_bounds_all 3 (by decide))
    hb3 hb4 co7_3_eq co7_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m01_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 0 3 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm01_0 : StageMomPosChSound 0 3 1 1 1 0 m01_0.1 := by
  rw [m01_0.2]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 3 (by decide) 1 (by decide))

private noncomputable def m01 : List (ℕ × ℕ) := [m01_0.1]

private theorem hm01 : StageMomPosSound 0 3 1 1 1 m01 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm01_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m02_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 2 (dChunk 3 2) (KStage 3 2) (stageW0 0 3 2 false) (evalStageMom44PairSplitLen 0 3 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 2 24 10485760 9493663 843617 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm02_0 : StageMomPosChSound 0 3 1 1 2 0 m02_0.1 := by
  rw [m02_0.2, fixedPair_eq 0 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 3 (by decide) 2 (by decide))

private noncomputable def m02 : List (ℕ × ℕ) := [m02_0.1]

private theorem hm02 : StageMomPosSound 0 3 1 1 2 m02 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm02_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m03_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 3 (dChunk 3 3) (KStage 3 3) (stageW0 0 3 3 false) (evalStageMom44PairSplitLen 0 3 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 3 24 10485760 7600798 843618 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm03_0 : StageMomPosChSound 0 3 1 1 3 0 m03_0.1 := by
  rw [m03_0.2, fixedPair_eq 0 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 3 (by decide) 3 (by decide))

private noncomputable def m03 : List (ℕ × ℕ) := [m03_0.1]

private theorem hm03 : StageMomPosSound 0 3 1 1 3 m03 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm03_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m04_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 4 (dChunk 3 4) (KStage 3 4) (stageW0 0 3 4 false) (evalStageMom44PairSplitLen 0 3 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 4 24 10485760 5707933 843619 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm04_0 : StageMomPosChSound 0 3 1 1 4 0 m04_0.1 := by
  rw [m04_0.2, fixedPair_eq 0 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 3 (by decide) 4 (by decide))

private noncomputable def m04 : List (ℕ × ℕ) := [m04_0.1]

private theorem hm04 : StageMomPosSound 0 3 1 1 4 m04 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm04_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m05_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 5 (dChunk 3 5) (KStage 3 5) (stageW0 0 3 5 false) (evalStageMom44PairSplitLen 0 3 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 5 22 2621440 953766 210906 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm05_0 : StageMomPosChSound 0 3 1 1 5 0 m05_0.1 := by
  rw [m05_0.2, fixedPair_eq 0 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 3 (by decide) 5 (by decide))

private noncomputable def m05 : List (ℕ × ℕ) := [m05_0.1]

private theorem hm05 : StageMomPosSound 0 3 1 1 5 m05 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm05_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m06_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 6 (dChunk 3 6) (KStage 3 6) (stageW0 0 3 6 false) (evalStageMom44PairSplitLen 0 3 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 6 20 655360 120136 52728 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm06_0 : StageMomPosChSound 0 3 1 1 6 0 m06_0.1 := by
  rw [m06_0.2, fixedPair_eq 0 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 3 (by decide) 6 (by decide))

private noncomputable def m06 : List (ℕ × ℕ) := [m06_0.1]

private theorem hm06 : StageMomPosSound 0 3 1 1 6 m06 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm06_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m07_0 :
    {x : ℕ × ℕ // x = fixedPair 0 3 7 (dChunk 3 7) (KStage 3 7) (stageW0 0 3 7 false) (evalStageMom44PairSplitLen 0 3 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 0 3 7 18 163840 457 13183 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm07_0 : StageMomPosChSound 0 3 1 1 7 0 m07_0.1 := by
  rw [m07_0.2, fixedPair_eq 0 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 0 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 3 (by decide) 7 (by decide))

private noncomputable def m07 : List (ℕ × ℕ) := [m07_0.1]

private theorem hm07 : StageMomPosSound 0 3 1 1 7 m07 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm07_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs0raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 1 bias30 m01 m02 m03 m04 m05 m06 m07} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs0 : List (ℕ × ℕ) := pairs0raw.1

theorem sound0 : PairSoundAt 0 3 1 1 pairs0 := by
  rw [pairs0, pairs0raw.2, bias30_eq]
  exact combineStageMomsPos_sound 0 (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide))
    hm01 hm02 hm03 hm04 hm05 hm06 hm07 (stageSmall 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m11_0 :
    {x : ℕ × ℕ // x = stageMomPosCh 1 3 1 0 b1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm11_0 : StageMomPosChSound 1 3 1 1 1 0 m11_0.1 := by
  rw [m11_0.2]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb1 (stageSmall 3 (by decide) 1 (by decide))

private noncomputable def m11 : List (ℕ × ℕ) := [m11_0.1]

private theorem hm11 : StageMomPosSound 1 3 1 1 1 m11 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm11_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m12_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 2 (dChunk 3 2) (KStage 3 2) (stageW0 1 3 2 false) (evalStageMom44PairSplitLen 1 3 2) (b2.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 2 24 10485760 10337279 363617 (b2.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm12_0 : StageMomPosChSound 1 3 1 1 2 0 m12_0.1 := by
  rw [m12_0.2, fixedPair_eq 1 (by decide : (2 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb2 (stageSmall 3 (by decide) 2 (by decide))

private noncomputable def m12 : List (ℕ × ℕ) := [m12_0.1]

private theorem hm12 : StageMomPosSound 1 3 1 1 2 m12 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm12_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m13_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 3 (dChunk 3 3) (KStage 3 3) (stageW0 1 3 3 false) (evalStageMom44PairSplitLen 1 3 3) (b3.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 3 24 10485760 8444414 363618 (b3.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm13_0 : StageMomPosChSound 1 3 1 1 3 0 m13_0.1 := by
  rw [m13_0.2, fixedPair_eq 1 (by decide : (3 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb3 (stageSmall 3 (by decide) 3 (by decide))

private noncomputable def m13 : List (ℕ × ℕ) := [m13_0.1]

private theorem hm13 : StageMomPosSound 1 3 1 1 3 m13 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm13_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m14_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 4 (dChunk 3 4) (KStage 3 4) (stageW0 1 3 4 false) (evalStageMom44PairSplitLen 1 3 4) (b4.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 4 24 10485760 6551549 363619 (b4.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm14_0 : StageMomPosChSound 1 3 1 1 4 0 m14_0.1 := by
  rw [m14_0.2, fixedPair_eq 1 (by decide : (4 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb4 (stageSmall 3 (by decide) 4 (by decide))

private noncomputable def m14 : List (ℕ × ℕ) := [m14_0.1]

private theorem hm14 : StageMomPosSound 1 3 1 1 4 m14 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm14_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m15_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 5 (dChunk 3 5) (KStage 3 5) (stageW0 1 3 5 false) (evalStageMom44PairSplitLen 1 3 5) (b5.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 5 22 2621440 1164670 90906 (b5.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm15_0 : StageMomPosChSound 1 3 1 1 5 0 m15_0.1 := by
  rw [m15_0.2, fixedPair_eq 1 (by decide : (5 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb5 (stageSmall 3 (by decide) 5 (by decide))

private noncomputable def m15 : List (ℕ × ℕ) := [m15_0.1]

private theorem hm15 : StageMomPosSound 1 3 1 1 5 m15 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm15_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m16_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 6 (dChunk 3 6) (KStage 3 6) (stageW0 1 3 6 false) (evalStageMom44PairSplitLen 1 3 6) (b6.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 6 20 655360 172862 22728 (b6.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm16_0 : StageMomPosChSound 1 3 1 1 6 0 m16_0.1 := by
  rw [m16_0.2, fixedPair_eq 1 (by decide : (6 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb6 (stageSmall 3 (by decide) 6 (by decide))

private noncomputable def m16 : List (ℕ × ℕ) := [m16_0.1]

private theorem hm16 : StageMomPosSound 1 3 1 1 6 m16 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm16_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def m17_0 :
    {x : ℕ × ℕ // x = fixedPair 1 3 7 (dChunk 3 7) (KStage 3 7) (stageW0 1 3 7 false) (evalStageMom44PairSplitLen 1 3 7) (b7.map fun xs => xs.getD 0 0)} := by
  change {x : ℕ × ℕ // x = fixedPair 1 3 7 18 163840 13638 5684 (b7.map fun xs => xs.getD 0 0)}
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private theorem hm17_0 : StageMomPosChSound 1 3 1 1 7 0 m17_0.1 := by
  rw [m17_0.2, fixedPair_eq 1 (by decide : (7 : ℕ) ≠ 1)]
  exact stageMomPosCh_sound 1 (by decide) (by decide) (by decide) (by decide) (by decide) hb7 (stageSmall 3 (by decide) 7 (by decide))

private noncomputable def m17 : List (ℕ × ℕ) := [m17_0.1]

private theorem hm17 : StageMomPosSound 1 3 1 1 7 m17 := by
  refine ⟨by change 1 = 2 ^ (1 - 1); decide, fun u hu => ?_⟩
  have hn : 2 ^ (1 - 1 : ℕ) = (1 : ℕ) := by decide
  have he : u = 0 := by omega
  subst u
  exact hm17_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def pairs1raw :
    {x : List (ℕ × ℕ) // x = combineStageMomsPos 1 bias31 m11 m12 m13 m14 m15 m16 m17} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def pairs1 : List (ℕ × ℕ) := pairs1raw.1

theorem sound1 : PairSoundAt 1 3 1 1 pairs1 := by
  rw [pairs1, pairs1raw.2, bias31_eq]
  exact combineStageMomsPos_sound 1 (by decide) (by decide) (by decide) (atom_logBin_supp 3 (by decide))
    hm11 hm12 hm13 hm14 hm15 hm16 hm17 (stageSmall 3 (by decide))

end Block311

end QuadAP.Power
