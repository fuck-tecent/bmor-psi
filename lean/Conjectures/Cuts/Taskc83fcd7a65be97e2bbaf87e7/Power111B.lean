import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1B2T1
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWideBias

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block111

noncomputable def b1 : List (List ℕ) := Ap2PowK1B1T1.b1_s1
theorem hb1 : BlockStagePos 1 1 1 1 b1 := Ap2PowK1B1T1.b1_s1_sound

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2c4 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 1) 0 b1 4).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b2 : List (List ℕ) :=
  [Ap2PowK1B2T1.b2_pre_s1.getD 0 [], Ap2PowK1B2T1.b2_pre_s1.getD 1 [], Ap2PowK1B2T1.b2_pre_s1.getD 2 [], Ap2PowK1B2T1.b2_pre_s1.getD 3 [], b2c4.1]

theorem hb2 : BlockStagePos 1 1 1 2 b2 := by
  refine stage2Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    hb1 (by change 5 = nOutStage 1 2; decide) fun c hc => ?_
  have hn : nOutStage 1 2 = 5 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
  · exact Ap2PowK1B2T1.b2_pre_s1_getD 0 (by decide)
  · exact Ap2PowK1B2T1.b2_pre_s1_getD 1 (by decide)
  · exact Ap2PowK1B2T1.b2_pre_s1_getD 2 (by decide)
  · exact Ap2PowK1B2T1.b2_pre_s1_getD 3 (by decide)
  · exact b2c4.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c0 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 3) b2) b1 0).map (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c1 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 3) b2) b1 1).map (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c2 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 3) b2) b1 2).map (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c3 :
    {x : List ℕ // x = (chunkNegConvAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 3) b2) b1 3).map (truncChunkZ 44 (Kchunk 1) (limStage 1 3) 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b3 : List (List ℕ) :=
  [b3c0.1, b3c1.1, b3c2.1, b3c3.1]

theorem hb3 : BlockStagePos 1 1 1 3 b3 := by
  refine stage3Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    hb1 hb2 (by change 4 = nOutStage 1 3; decide) fun c hc => ?_
  have hn : nOutStage 1 3 = 4 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact b3c0.2
  · exact b3c1.2
  · exact b3c2.2
  · exact b3c3.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c0 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 4) b2) 0).map (truncChunkZ 44 (Kchunk 1) (limStage 1 4) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c1 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 4) b2) 1).map (truncChunkZ 44 (Kchunk 1) (limStage 1 4) 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c2 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 4) b2) 2).map (truncChunkZ 44 (Kchunk 1) (limStage 1 4) 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c3 :
    {x : List ℕ // x = (chunkNegSqAtZ 44 (Kchunk 1) 0 (truncVecZ 44 (Kchunk 1) (limStage 1 4) b2) 3).map (truncChunkZ 44 (Kchunk 1) (limStage 1 4) 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b4 : List (List ℕ) :=
  [b4c0.1, b4c1.1, b4c2.1, b4c3.1]

theorem hb4 : BlockStagePos 1 1 1 4 b4 := by
  refine stage4Vec_chunks_sound (by decide) (by decide) (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    hb2 (by change 4 = nOutStage 1 4; decide) fun c hc => ?_
  have hn : nOutStage 1 4 = 4 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact b4c0.2
  · exact b4c1.2
  · exact b4c2.2
  · exact b4c3.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 (b1.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c1 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 (b1.getD 1 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c2 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 (b1.getD 2 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_1 : List (List ℕ) :=
  [co5_1c0.1, co5_1c1.1, co5_1c2.1]

private theorem co5_1_eq : co5_1 = coarsenTruncVecZ 2 44 (Kchunk 1 / 4) (limStage 1 5) b1 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb1.1]; decide)
    (by change 3 = nChunks (Kchunk 1 / 4) (limStage 1 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 1 / 4) (limStage 1 5) = 3 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with
      rfl | rfl | rfl
  · exact co5_1c0.2
  · exact co5_1c1.2
  · exact co5_1c2.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c1 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 1 (b4.getD 1 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c2 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 2 44 (Kchunk 1 / 4) (limStage 1 5) 2 (b4.getD 2 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_4 : List (List ℕ) :=
  [co5_4c0.1, co5_4c1.1, co5_4c2.1]

private theorem co5_4_eq : co5_4 = coarsenTruncVecZ 2 44 (Kchunk 1 / 4) (limStage 1 5) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 3 = nChunks (Kchunk 1 / 4) (limStage 1 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 1 / 4) (limStage 1 5) = 3 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with
      rfl | rfl | rfl
  · exact co5_4c0.2
  · exact co5_4c1.2
  · exact co5_4c2.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b5raw :
    {x : List (List ℕ) // x = runStage5_pos_of_co 1 1 co5_1 co5_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b5 : List (List ℕ) := b5raw.1
theorem hb5 : BlockStagePos 1 1 1 5 b5 := by
  rw [b5, b5raw.2]
  exact stage5Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    hb1 hb4 co5_1_eq co5_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 0 (b2.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c1 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 1 (b2.getD 1 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_2 : List (List ℕ) :=
  [co6_2c0.1, co6_2c1.1]

private theorem co6_2_eq : co6_2 = coarsenTruncVecZ 4 44 (Kchunk 1 / 16) (limStage 1 6) b2 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb2.1]; decide)
    (by change 2 = nChunks (Kchunk 1 / 16) (limStage 1 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact co6_2c0.2
  · exact co6_2c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c1 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 4 44 (Kchunk 1 / 16) (limStage 1 6) 1 (b4.getD 1 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_4 : List (List ℕ) :=
  [co6_4c0.1, co6_4c1.1]

private theorem co6_4_eq : co6_4 = coarsenTruncVecZ 4 44 (Kchunk 1 / 16) (limStage 1 6) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 2 = nChunks (Kchunk 1 / 16) (limStage 1 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 1 / 16) (limStage 1 6) = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact co6_4c0.2
  · exact co6_4c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b6raw :
    {x : List (List ℕ) // x = runStage6_pos_of_co 1 1 co6_2 co6_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b6 : List (List ℕ) := b6raw.1
theorem hb6 : BlockStagePos 1 1 1 6 b6 := by
  rw [b6, b6raw.2]
  exact stage6Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    hb2 hb4 co6_2_eq co6_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 1 / 64) (limStage 1 7) 0 (b3.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_3 : List (List ℕ) :=
  [co7_3c0.1]

private theorem co7_3_eq : co7_3 = coarsenTruncVecZ 6 44 (Kchunk 1 / 64) (limStage 1 7) b3 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb3.1]; decide)
    (by change 1 = nChunks (Kchunk 1 / 64) (limStage 1 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 1 / 64) (limStage 1 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_3c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c0 :
    {x : List ℕ // x = coarsenTruncVecChunkZ 6 44 (Kchunk 1 / 64) (limStage 1 7) 0 (b4.getD 0 [])} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_4 : List (List ℕ) :=
  [co7_4c0.1]

private theorem co7_4_eq : co7_4 = coarsenTruncVecZ 6 44 (Kchunk 1 / 64) (limStage 1 7) b4 := by
  refine coarsenTruncVecZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 1 = nChunks (Kchunk 1 / 64) (limStage 1 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 1 / 64) (limStage 1 7) = 1 := by decide
  have he : c = 0 := by omega
  subst c
  exact co7_4c0.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b7raw :
    {x : List (List ℕ) // x = runStage7_pos_of_co 1 1 co7_3 co7_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b7 : List (List ℕ) := b7raw.1
theorem hb7 : BlockStagePos 1 1 1 7 b7 := by
  rw [b7, b7raw.2]
  exact stage7Vec_of_co_sound (by decide) (by decide) (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    hb3 hb4 co7_3_eq co7_4_eq

end Block111

end QuadAP.Power
