import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power000A

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c0 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 0 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c1 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 1 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c2 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 2 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c3 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 3 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c4 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 4 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c5 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 5 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 5)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b4c6 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 4) 6 (chunkSqAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 4) b2) 6)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b4 : List ℕ :=
  [b4c0.1, b4c1.1, b4c2.1, b4c3.1, b4c4.1, b4c5.1, b4c6.1]

theorem hb4 : BlockStage0 0 0 4 b4 := by
  refine stage4_1D_chunks_sound (by decide) (atom_logBin_supp 0 (by decide)) (scalar_bounds_all 0 (by decide))
    hb2 (by change 7 = nOutStage 0 4; decide) fun c hc => ?_
  have hn : nOutStage 0 4 = 7 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b4c0.2
  · exact b4c1.2
  · exact b4c2.2
  · exact b4c3.2
  · exact b4c4.2
  · exact b4c5.2
  · exact b4c6.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c0 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 0 (b1.getD 0 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c1 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 1 (b1.getD 1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c2 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 2 (b1.getD 2 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c3 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 3 (b1.getD 3 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_1c4 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 4 (b1.getD 4 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_1 : List ℕ :=
  [co5_1c0.1, co5_1c1.1, co5_1c2.1, co5_1c3.1, co5_1c4.1]

private theorem co5_1_eq : co5_1 = coarsenTruncListZ 2 44 (Kchunk 0 / 4) (limStage 0 5) b1 := by
  refine coarsenTruncListZ_eq_of_chunks (by rw [hb1.1]; decide)
    (by change 5 = nChunks (Kchunk 0 / 4) (limStage 0 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 0 / 4) (limStage 0 5) = 5 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
  · exact co5_1c0.2
  · exact co5_1c1.2
  · exact co5_1c2.2
  · exact co5_1c3.2
  · exact co5_1c4.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c0 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 0 (b4.getD 0 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c1 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 1 (b4.getD 1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c2 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 2 (b4.getD 2 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c3 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 3 (b4.getD 3 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co5_4c4 :
    {x : ℕ // x = coarsenTruncChunkZ 2 44 (Kchunk 0 / 4) (limStage 0 5) 4 (b4.getD 4 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co5_4 : List ℕ :=
  [co5_4c0.1, co5_4c1.1, co5_4c2.1, co5_4c3.1, co5_4c4.1]

private theorem co5_4_eq : co5_4 = coarsenTruncListZ 2 44 (Kchunk 0 / 4) (limStage 0 5) b4 := by
  refine coarsenTruncListZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 5 = nChunks (Kchunk 0 / 4) (limStage 0 5); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 0 / 4) (limStage 0 5) = 5 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
  · exact co5_4c0.2
  · exact co5_4c1.2
  · exact co5_4c2.2
  · exact co5_4c3.2
  · exact co5_4c4.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b5raw :
    {x : List ℕ // x = runStage5_0_of_co 0 co5_1 co5_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b5 : List ℕ := b5raw.1
theorem hb5 : BlockStage0 0 0 5 b5 := by
  rw [b5, b5raw.2]
  exact stage5_1D_of_co_sound (by decide) (atom_logBin_supp 0 (by decide)) (scalar_bounds_all 0 (by decide))
    hb1 hb4 co5_1_eq co5_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c0 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 0 (b2.getD 0 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c1 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 1 (b2.getD 1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c2 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 2 (b2.getD 2 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_2c3 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 3 (b2.getD 3 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_2 : List ℕ :=
  [co6_2c0.1, co6_2c1.1, co6_2c2.1, co6_2c3.1]

private theorem co6_2_eq : co6_2 = coarsenTruncListZ 4 44 (Kchunk 0 / 16) (limStage 0 6) b2 := by
  refine coarsenTruncListZ_eq_of_chunks (by rw [hb2.1]; decide)
    (by change 4 = nChunks (Kchunk 0 / 16) (limStage 0 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 0 / 16) (limStage 0 6) = 4 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact co6_2c0.2
  · exact co6_2c1.2
  · exact co6_2c2.2
  · exact co6_2c3.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c0 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 0 (b4.getD 0 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c1 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 1 (b4.getD 1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c2 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 2 (b4.getD 2 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co6_4c3 :
    {x : ℕ // x = coarsenTruncChunkZ 4 44 (Kchunk 0 / 16) (limStage 0 6) 3 (b4.getD 3 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co6_4 : List ℕ :=
  [co6_4c0.1, co6_4c1.1, co6_4c2.1, co6_4c3.1]

private theorem co6_4_eq : co6_4 = coarsenTruncListZ 4 44 (Kchunk 0 / 16) (limStage 0 6) b4 := by
  refine coarsenTruncListZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 4 = nChunks (Kchunk 0 / 16) (limStage 0 6); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 0 / 16) (limStage 0 6) = 4 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with
      rfl | rfl | rfl | rfl
  · exact co6_4c0.2
  · exact co6_4c1.2
  · exact co6_4c2.2
  · exact co6_4c3.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b6raw :
    {x : List ℕ // x = runStage6_0_of_co 0 co6_2 co6_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b6 : List ℕ := b6raw.1
theorem hb6 : BlockStage0 0 0 6 b6 := by
  rw [b6, b6raw.2]
  exact stage6_1D_of_co_sound (by decide) (atom_logBin_supp 0 (by decide)) (scalar_bounds_all 0 (by decide))
    hb2 hb4 co6_2_eq co6_4_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c0 :
    {x : ℕ // x = coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 0 (b3.getD 0 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_3c1 :
    {x : ℕ // x = coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 1 (b3.getD 1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_3 : List ℕ :=
  [co7_3c0.1, co7_3c1.1]

private theorem co7_3_eq : co7_3 = coarsenTruncListZ 6 44 (Kchunk 0 / 64) (limStage 0 7) b3 := by
  refine coarsenTruncListZ_eq_of_chunks (by rw [hb3.1]; decide)
    (by change 2 = nChunks (Kchunk 0 / 64) (limStage 0 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 0 / 64) (limStage 0 7) = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact co7_3c0.2
  · exact co7_3c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c0 :
    {x : ℕ // x = coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 0 (b4.getD 0 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def co7_4c1 :
    {x : ℕ // x = coarsenTruncChunkZ 6 44 (Kchunk 0 / 64) (limStage 0 7) 1 (b4.getD 1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

private noncomputable def co7_4 : List ℕ :=
  [co7_4c0.1, co7_4c1.1]

private theorem co7_4_eq : co7_4 = coarsenTruncListZ 6 44 (Kchunk 0 / 64) (limStage 0 7) b4 := by
  refine coarsenTruncListZ_eq_of_chunks (by rw [hb4.1]; decide)
    (by change 2 = nChunks (Kchunk 0 / 64) (limStage 0 7); decide) fun c hc => ?_
  have hn : nChunks (Kchunk 0 / 64) (limStage 0 7) = 2 := by decide
  rcases (show c = 0 ∨ c = 1 by omega) with
      rfl | rfl
  · exact co7_4c0.2
  · exact co7_4c1.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b7raw :
    {x : List ℕ // x = runStage7_0_of_co 0 co7_3 co7_4} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b7 : List ℕ := b7raw.1
theorem hb7 : BlockStage0 0 0 7 b7 := by
  rw [b7, b7raw.2]
  exact stage7_1D_of_co_sound (by decide) (atom_logBin_supp 0 (by decide)) (scalar_bounds_all 0 (by decide))
    hb3 hb4 co7_3_eq co7_4_eq

end Block000

end QuadAP.Power
