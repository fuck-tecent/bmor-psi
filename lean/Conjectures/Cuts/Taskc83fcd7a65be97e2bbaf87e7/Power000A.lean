import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B2s0
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWideBias

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power

open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowBanksAll Ap2PowScalar4
open Ap2PowSignedOps (truncChunkZ truncChunksZ)
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos extractWin44to30 lowSumsRange44to30)

namespace Block000

noncomputable def b1 : List ℕ := Ap2PowK0B1s0.b1
theorem hb1 : BlockStage0 0 0 1 b1 := Ap2PowK0B1s0.b1_sound

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2c8 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 2) 8 (chunkSqAtZ 44 (Kchunk 0) b1 8)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b2c9 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 2) 9 (chunkSqAtZ 44 (Kchunk 0) b1 9)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b2 : List ℕ :=
  [Ap2PowK0B2s0.b2_pre.getD 0 0, Ap2PowK0B2s0.b2_pre.getD 1 0, Ap2PowK0B2s0.b2_pre.getD 2 0, Ap2PowK0B2s0.b2_pre.getD 3 0, Ap2PowK0B2s0.b2_pre.getD 4 0, Ap2PowK0B2s0.b2_pre.getD 5 0, Ap2PowK0B2s0.b2_pre.getD 6 0, Ap2PowK0B2s0.b2_pre.getD 7 0, b2c8.1, b2c9.1]

theorem hb2 : BlockStage0 0 0 2 b2 := by
  refine stage2_1D_chunks_sound (by decide) (atom_logBin_supp 0 (by decide)) (scalar_bounds_all 0 (by decide))
    hb1 (by change 10 = nOutStage 0 2; decide) fun c hc => ?_
  have hn : nOutStage 0 2 = 10 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ap2PowK0B2s0.b2_pre_getD 0 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 1 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 2 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 3 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 4 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 5 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 6 (by decide)
  · exact Ap2PowK0B2s0.b2_pre_getD 7 (by decide)
  · exact b2c8.2
  · exact b2c9.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c0 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 0 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 0)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c1 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 1 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 1)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c2 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 2 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 2)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c3 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 3 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 3)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c4 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 4 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 4)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c5 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 5 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 5)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c6 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 6 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 6)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def b3c7 :
    {x : ℕ // x = truncChunkZ 44 (Kchunk 0) (limStage 0 3) 7 (chunkMulAtZ 44 (Kchunk 0) (truncChunksZ 44 (Kchunk 0) (limStage 0 3) b2) b1 7)} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def b3 : List ℕ :=
  [b3c0.1, b3c1.1, b3c2.1, b3c3.1, b3c4.1, b3c5.1, b3c6.1, b3c7.1]

theorem hb3 : BlockStage0 0 0 3 b3 := by
  refine stage3_1D_chunks_sound (by decide) (atom_logBin_supp 0 (by decide)) (scalar_bounds_all 0 (by decide))
    hb1 hb2 (by change 8 = nOutStage 0 3; decide) fun c hc => ?_
  have hn : nOutStage 0 3 = 8 := by decide
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b3c0.2
  · exact b3c1.2
  · exact b3c2.2
  · exact b3c3.2
  · exact b3c4.2
  · exact b3c5.2
  · exact b3c6.2
  · exact b3c7.2

end Block000

end QuadAP.Power
