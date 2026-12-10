import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2B2s1

noncomputable section
namespace Ap2PowK2T2S4s1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowSignedOps

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl
private theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_row_0_raw : {xs : List (List ℕ) // xs = [(chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_row_0 : List (List ℕ) := s4_row_0_raw.1

private theorem s4_row_0_eq : s4_row_0.getD 0 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0) := by
  rw [show s4_row_0 = s4_row_0_raw.1 from rfl, s4_row_0_raw.2]; exact getD_singleton_zero _ _

private theorem s4_row_0_emp : s4_row_0.isEmpty = false := by
  rw [show s4_row_0 = s4_row_0_raw.1 from rfl, s4_row_0_raw.2]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_c4_0_raw : {xs : List (List ℕ) // xs = cond s4_row_0.isEmpty [] [coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 (s4_row_0.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_c4_0 : List (List ℕ) := s4_c4_0_raw.1

private theorem s4_c4_0_eq : s4_c4_0.getD 0 [] = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 (s4_row_0.getD 0 []) := by
  rw [show s4_c4_0 = s4_c4_0_raw.1 from rfl, s4_c4_0_raw.2, s4_row_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_c4_0_emp : s4_c4_0.isEmpty = false := by
  rw [show s4_c4_0 = s4_c4_0_raw.1 from rfl, s4_c4_0_raw.2, s4_row_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_c16_0_raw : {xs : List (List ℕ) // xs = cond s4_c4_0.isEmpty [] [coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 16) (limStage 2 6) 0 (s4_c4_0.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_c16_0 : List (List ℕ) := s4_c16_0_raw.1

private theorem s4_c16_0_eq : s4_c16_0.getD 0 [] = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 16) (limStage 2 6) 0 (s4_c4_0.getD 0 []) := by
  rw [show s4_c16_0 = s4_c16_0_raw.1 from rfl, s4_c16_0_raw.2, s4_c4_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_c16_0_emp : s4_c16_0.isEmpty = false := by
  rw [show s4_c16_0 = s4_c16_0_raw.1 from rfl, s4_c16_0_raw.2, s4_c4_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_c64_0_raw : {xs : List (List ℕ) // xs = cond s4_c16_0.isEmpty [] [coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 64) (limStage 2 7) 0 (s4_c16_0.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_c64_0 : List (List ℕ) := s4_c64_0_raw.1

private theorem s4_c64_0_eq : s4_c64_0.getD 0 [] = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 64) (limStage 2 7) 0 (s4_c16_0.getD 0 []) := by
  rw [show s4_c64_0 = s4_c64_0_raw.1 from rfl, s4_c64_0_raw.2, s4_c16_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_c64_0_emp : s4_c64_0.isEmpty = false := by
  rw [show s4_c64_0 = s4_c64_0_raw.1 from rfl, s4_c64_0_raw.2, s4_c16_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_mom0_0_raw : {xs : List (List ℕ) // xs = cond s4_c64_0.isEmpty [] [Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 0 ((s4_row_0.getD 0 []).getD 0 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_mom0_0 : List (List ℕ) := s4_mom0_0_raw.1

private theorem s4_mom0_0_eq : s4_mom0_0.getD 0 [] = Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 0 ((s4_row_0.getD 0 []).getD 0 0) := by
  rw [show s4_mom0_0 = s4_mom0_0_raw.1 from rfl, s4_mom0_0_raw.2, s4_c64_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_mom0_0_emp : s4_mom0_0.isEmpty = false := by
  rw [show s4_mom0_0 = s4_mom0_0_raw.1 from rfl, s4_mom0_0_raw.2, s4_c64_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_mom1_0_raw : {xs : List (List ℕ) // xs = cond s4_mom0_0.isEmpty [] [Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 0 ((s4_row_0.getD 0 []).getD 1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_mom1_0 : List (List ℕ) := s4_mom1_0_raw.1

private theorem s4_mom1_0_eq : s4_mom1_0.getD 0 [] = Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 0 ((s4_row_0.getD 0 []).getD 1 0) := by
  rw [show s4_mom1_0 = s4_mom1_0_raw.1 from rfl, s4_mom1_0_raw.2, s4_mom0_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_mom1_0_emp : s4_mom1_0.isEmpty = false := by
  rw [show s4_mom1_0 = s4_mom1_0_raw.1 from rfl, s4_mom1_0_raw.2, s4_mom0_0_emp, cond_false_eq]; rfl

noncomputable def s4_bun_0 : List (List ℕ) :=
  [s4_mom0_0.getD 0 [], s4_mom1_0.getD 0 [], s4_c4_0.getD 0 [], s4_c16_0.getD 0 [], s4_c64_0.getD 0 []]

theorem s4_bun_0_eq : s4_bun_0 =
    (let row := (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 0).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 0)
     let c4 := coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 0 row
     let c16 := coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 16) (limStage 2 6) 0 c4
     let c64 := coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 64) (limStage 2 7) 0 c16
     [Ap2PowK2T2B2s1.streamChunk4Mom 2 0 (row.getD 0 0),
      Ap2PowK2T2B2s1.streamChunk4Mom 2 0 (row.getD 1 0),
      c4, c16, c64]) := by
  unfold s4_bun_0
  rw [s4_mom0_0_eq, s4_mom1_0_eq, s4_c64_0_eq, s4_c16_0_eq, s4_c4_0_eq, s4_row_0_eq]
  dsimp only
  unfold Ap2PowK2T2B2s1.streamChunk4Mom
  rw [show KStage 2 4 = 10485760 by decide, show stageW0 2 4 false = 13830301 by decide, show evalStageMom44PairSplitLen 2 4 = 2622964 by decide]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_row_1_raw : {xs : List (List ℕ) // xs = cond s4_mom1_0.isEmpty [] [(chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_row_1 : List (List ℕ) := s4_row_1_raw.1

private theorem s4_row_1_eq : s4_row_1.getD 0 [] = (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1) := by
  rw [show s4_row_1 = s4_row_1_raw.1 from rfl, s4_row_1_raw.2, s4_mom1_0_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_row_1_emp : s4_row_1.isEmpty = false := by
  rw [show s4_row_1 = s4_row_1_raw.1 from rfl, s4_row_1_raw.2, s4_mom1_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_c4_1_raw : {xs : List (List ℕ) // xs = cond s4_row_1.isEmpty [] [coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 (s4_row_1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_c4_1 : List (List ℕ) := s4_c4_1_raw.1

private theorem s4_c4_1_eq : s4_c4_1.getD 0 [] = coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 (s4_row_1.getD 0 []) := by
  rw [show s4_c4_1 = s4_c4_1_raw.1 from rfl, s4_c4_1_raw.2, s4_row_1_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_c4_1_emp : s4_c4_1.isEmpty = false := by
  rw [show s4_c4_1 = s4_c4_1_raw.1 from rfl, s4_c4_1_raw.2, s4_row_1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_mom0_1_raw : {xs : List (List ℕ) // xs = cond s4_c4_1.isEmpty [] [Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 1 ((s4_row_1.getD 0 []).getD 0 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_mom0_1 : List (List ℕ) := s4_mom0_1_raw.1

private theorem s4_mom0_1_eq : s4_mom0_1.getD 0 [] = Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 1 ((s4_row_1.getD 0 []).getD 0 0) := by
  rw [show s4_mom0_1 = s4_mom0_1_raw.1 from rfl, s4_mom0_1_raw.2, s4_c4_1_emp, cond_false_eq]; exact getD_singleton_zero _ _

private theorem s4_mom0_1_emp : s4_mom0_1.isEmpty = false := by
  rw [show s4_mom0_1 = s4_mom0_1_raw.1 from rfl, s4_mom0_1_raw.2, s4_c4_1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def s4_mom1_1_raw : {xs : List (List ℕ) // xs = cond s4_mom0_1.isEmpty [] [Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 1 ((s4_row_1.getD 0 []).getD 1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def s4_mom1_1 : List (List ℕ) := s4_mom1_1_raw.1

private theorem s4_mom1_1_eq : s4_mom1_1.getD 0 [] = Ap2PowK2T2B2s1.streamChunkMomLit 10485760 13830301 2622964 1 ((s4_row_1.getD 0 []).getD 1 0) := by
  rw [show s4_mom1_1 = s4_mom1_1_raw.1 from rfl, s4_mom1_1_raw.2, s4_mom0_1_emp, cond_false_eq]; exact getD_singleton_zero _ _

noncomputable def s4_bun_1 : List (List ℕ) :=
  [s4_mom0_1.getD 0 [], s4_mom1_1.getD 0 [], s4_c4_1.getD 0 []]

theorem s4_bun_1_eq : s4_bun_1 =
    (let row := (chunkNegSqAtZ 44 (Kchunk 2) 1 (truncVecZ 44 (Kchunk 2) (limStage 2 4) Ap2PowK2T2B2s1.b2) 1).map (truncChunkZ 44 (Kchunk 2) (limStage 2 4) 1)
     [Ap2PowK2T2B2s1.streamChunk4Mom 2 1 (row.getD 0 0),
      Ap2PowK2T2B2s1.streamChunk4Mom 2 1 (row.getD 1 0),
      coarsenTruncVecChunkZ 2 44 (Kchunk 2 / 4) (limStage 2 5) 1 row]) := by
  unfold s4_bun_1
  rw [s4_mom0_1_eq, s4_mom1_1_eq, s4_c4_1_eq, s4_row_1_eq]
  dsimp only
  unfold Ap2PowK2T2B2s1.streamChunk4Mom
  rw [show KStage 2 4 = 10485760 by decide, show stageW0 2 4 false = 13830301 by decide, show evalStageMom44PairSplitLen 2 4 = 2622964 by decide]

end Ap2PowK2T2S4s1
end
