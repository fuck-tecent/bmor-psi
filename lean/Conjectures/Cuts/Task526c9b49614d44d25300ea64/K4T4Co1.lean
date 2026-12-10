import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B2s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B3s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4B4s1

noncomputable section
namespace Ap2PowK4T4Co1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowScalar4 Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl
private theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl
private theorem getD_pair_zero {α : Type*} (a b d : α) : ([a, b] : List α).getD 0 d = a := rfl
private theorem getD_pair_one {α : Type*} (a b d : α) : ([a, b] : List α).getD 1 d = b := rfl
private theorem getD_quad_0 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 0 d = a := rfl
private theorem getD_quad_1 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 1 d = b := rfl
private theorem getD_quad_2 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 2 d = c := rfl
private theorem getD_quad_3 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 3 d = e := rfl
private theorem getD_8_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 0 d = a0 := rfl
private theorem getD_8_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 1 d = a1 := rfl
private theorem getD_8_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 2 d = a2 := rfl
private theorem getD_8_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 3 d = a3 := rfl
private theorem getD_8_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 4 d = a4 := rfl
private theorem getD_8_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 5 d = a5 := rfl
private theorem getD_8_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 6 d = a6 := rfl
private theorem getD_8_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 7 d = a7 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_01_raw : {xs : List ℕ // xs = [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 0 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_01 : List ℕ := b1_4_01_raw.1

private theorem b1_4_01_emp : b1_4_01.isEmpty = false := by
  rw [show b1_4_01 = b1_4_01_raw.1 from rfl, b1_4_01_raw.2]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_23_raw : {xs : List ℕ // xs = cond b1_4_01.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 2 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 3 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_23 : List ℕ := b1_4_23_raw.1

private theorem b1_4_23_emp : b1_4_23.isEmpty = false := by
  rw [show b1_4_23 = b1_4_23_raw.1 from rfl, b1_4_23_raw.2, b1_4_01_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_45_raw : {xs : List ℕ // xs = cond b1_4_23.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 4 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 5 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_45 : List ℕ := b1_4_45_raw.1

private theorem b1_4_45_emp : b1_4_45.isEmpty = false := by
  rw [show b1_4_45 = b1_4_45_raw.1 from rfl, b1_4_45_raw.2, b1_4_23_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b1_4_67_raw : {xs : List ℕ // xs = cond b1_4_45.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 6 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B1.b1_s1.getD 0 []).getD 7 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b1_4_67 : List ℕ := b1_4_67_raw.1

private theorem b1_4_67_emp : b1_4_67.isEmpty = false := by
  rw [show b1_4_67 = b1_4_67_raw.1 from rfl, b1_4_67_raw.2, b1_4_45_emp, cond_false_eq]; rfl

noncomputable def b1_4 : List (List ℕ) := [[b1_4_01.getD 0 0, b1_4_01.getD 1 0, b1_4_23.getD 0 0, b1_4_23.getD 1 0, b1_4_45.getD 0 0, b1_4_45.getD 1 0, b1_4_67.getD 0 0, b1_4_67.getD 1 0]]

theorem b1_4_eq : b1_4 = coarsenTruncVecZ 2 44 (Kchunk 4 / 4) (limStage 4 5) Ap2PowK4T4B1.b1_s1 := by
  refine coarsenTruncVecZ_eq_of_chunks
    (by rw [Ap2PowK4T4B1.b1_s1_sound.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 4) (limStage 4 5); decide)
    fun c hc => ?_
  have h1 : nChunks (Kchunk 4 / 4) (limStage 4 5) = 1 := by decide
  have hc0 : c = 0 := by omega
  subst hc0
  rw [show b1_4 = [[b1_4_01.getD 0 0, b1_4_01.getD 1 0, b1_4_23.getD 0 0, b1_4_23.getD 1 0, b1_4_45.getD 0 0, b1_4_45.getD 1 0, b1_4_67.getD 0 0, b1_4_67.getD 1 0]] from rfl, getD_singleton_zero]
  refine coarsenTruncVecChunkZ_eq_of_ch
    (by rw [(Ap2PowK4T4B1.b1_s1_sound.2 0 (by decide)).1]; decide)
    fun u hu => ?_
  rw [(Ap2PowK4T4B1.b1_s1_sound.2 0 (by decide)).1] at hu
  change u < 8 at hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getD_8_0, show b1_4_01 = b1_4_01_raw.1 from rfl, b1_4_01_raw.2]; exact getD_pair_zero _ _ _
  · rw [getD_8_1, show b1_4_01 = b1_4_01_raw.1 from rfl, b1_4_01_raw.2]; exact getD_pair_one _ _ _
  · rw [getD_8_2, show b1_4_23 = b1_4_23_raw.1 from rfl, b1_4_23_raw.2, b1_4_01_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_3, show b1_4_23 = b1_4_23_raw.1 from rfl, b1_4_23_raw.2, b1_4_01_emp, cond_false_eq]; exact getD_pair_one _ _ _
  · rw [getD_8_4, show b1_4_45 = b1_4_45_raw.1 from rfl, b1_4_45_raw.2, b1_4_23_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_5, show b1_4_45 = b1_4_45_raw.1 from rfl, b1_4_45_raw.2, b1_4_23_emp, cond_false_eq]; exact getD_pair_one _ _ _
  · rw [getD_8_6, show b1_4_67 = b1_4_67_raw.1 from rfl, b1_4_67_raw.2, b1_4_45_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_7, show b1_4_67 = b1_4_67_raw.1 from rfl, b1_4_67_raw.2, b1_4_45_emp, cond_false_eq]; exact getD_pair_one _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_4_01_raw : {xs : List ℕ // xs = cond b1_4_67.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 0 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_4_01 : List ℕ := b4_4_01_raw.1

private theorem b4_4_01_emp : b4_4_01.isEmpty = false := by
  rw [show b4_4_01 = b4_4_01_raw.1 from rfl, b4_4_01_raw.2, b1_4_67_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_4_23_raw : {xs : List ℕ // xs = cond b4_4_01.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 2 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 3 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_4_23 : List ℕ := b4_4_23_raw.1

private theorem b4_4_23_emp : b4_4_23.isEmpty = false := by
  rw [show b4_4_23 = b4_4_23_raw.1 from rfl, b4_4_23_raw.2, b4_4_01_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_4_45_raw : {xs : List ℕ // xs = cond b4_4_23.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 4 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 5 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_4_45 : List ℕ := b4_4_45_raw.1

private theorem b4_4_45_emp : b4_4_45.isEmpty = false := by
  rw [show b4_4_45 = b4_4_45_raw.1 from rfl, b4_4_45_raw.2, b4_4_23_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_4_67_raw : {xs : List ℕ // xs = cond b4_4_45.isEmpty [] [coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 6 0), coarsenTruncChunkZ 2 44 (Kchunk 4 / 4) (limStage 4 5) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 7 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_4_67 : List ℕ := b4_4_67_raw.1

private theorem b4_4_67_emp : b4_4_67.isEmpty = false := by
  rw [show b4_4_67 = b4_4_67_raw.1 from rfl, b4_4_67_raw.2, b4_4_45_emp, cond_false_eq]; rfl

noncomputable def b4_4 : List (List ℕ) := [[b4_4_01.getD 0 0, b4_4_01.getD 1 0, b4_4_23.getD 0 0, b4_4_23.getD 1 0, b4_4_45.getD 0 0, b4_4_45.getD 1 0, b4_4_67.getD 0 0, b4_4_67.getD 1 0]]

theorem b4_4_eq : b4_4 = coarsenTruncVecZ 2 44 (Kchunk 4 / 4) (limStage 4 5) Ap2PowK4T4B4s1.b4 := by
  refine coarsenTruncVecZ_eq_of_chunks
    (by rw [Ap2PowK4T4B4s1.b4_sound.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 4) (limStage 4 5); decide)
    fun c hc => ?_
  have h1 : nChunks (Kchunk 4 / 4) (limStage 4 5) = 1 := by decide
  have hc0 : c = 0 := by omega
  subst hc0
  rw [show b4_4 = [[b4_4_01.getD 0 0, b4_4_01.getD 1 0, b4_4_23.getD 0 0, b4_4_23.getD 1 0, b4_4_45.getD 0 0, b4_4_45.getD 1 0, b4_4_67.getD 0 0, b4_4_67.getD 1 0]] from rfl, getD_singleton_zero]
  refine coarsenTruncVecChunkZ_eq_of_ch
    (by rw [(Ap2PowK4T4B4s1.b4_sound.2 0 (by decide)).1]; decide)
    fun u hu => ?_
  rw [(Ap2PowK4T4B4s1.b4_sound.2 0 (by decide)).1] at hu
  change u < 8 at hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getD_8_0, show b4_4_01 = b4_4_01_raw.1 from rfl, b4_4_01_raw.2, b1_4_67_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_1, show b4_4_01 = b4_4_01_raw.1 from rfl, b4_4_01_raw.2, b1_4_67_emp, cond_false_eq]; exact getD_pair_one _ _ _
  · rw [getD_8_2, show b4_4_23 = b4_4_23_raw.1 from rfl, b4_4_23_raw.2, b4_4_01_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_3, show b4_4_23 = b4_4_23_raw.1 from rfl, b4_4_23_raw.2, b4_4_01_emp, cond_false_eq]; exact getD_pair_one _ _ _
  · rw [getD_8_4, show b4_4_45 = b4_4_45_raw.1 from rfl, b4_4_45_raw.2, b4_4_23_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_5, show b4_4_45 = b4_4_45_raw.1 from rfl, b4_4_45_raw.2, b4_4_23_emp, cond_false_eq]; exact getD_pair_one _ _ _
  · rw [getD_8_6, show b4_4_67 = b4_4_67_raw.1 from rfl, b4_4_67_raw.2, b4_4_45_emp, cond_false_eq]; exact getD_pair_zero _ _ _
  · rw [getD_8_7, show b4_4_67 = b4_4_67_raw.1 from rfl, b4_4_67_raw.2, b4_4_45_emp, cond_false_eq]; exact getD_pair_one _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_lo_raw : {xs : List ℕ // xs = cond b4_4_67.isEmpty [] [coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 0 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 1 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 2 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 3 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16_lo : List ℕ := b2_16_lo_raw.1

private theorem b2_16_lo_emp : b2_16_lo.isEmpty = false := by
  rw [show b2_16_lo = b2_16_lo_raw.1 from rfl, b2_16_lo_raw.2, b4_4_67_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b2_16_hi_raw : {xs : List ℕ // xs = cond b2_16_lo.isEmpty [] [coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 4 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 5 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 6 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B2s1.b2.getD 0 []).getD 7 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b2_16_hi : List ℕ := b2_16_hi_raw.1

private theorem b2_16_hi_emp : b2_16_hi.isEmpty = false := by
  rw [show b2_16_hi = b2_16_hi_raw.1 from rfl, b2_16_hi_raw.2, b2_16_lo_emp, cond_false_eq]; rfl

noncomputable def b2_16 : List (List ℕ) := [[b2_16_lo.getD 0 0, b2_16_lo.getD 1 0, b2_16_lo.getD 2 0, b2_16_lo.getD 3 0, b2_16_hi.getD 0 0, b2_16_hi.getD 1 0, b2_16_hi.getD 2 0, b2_16_hi.getD 3 0]]

theorem b2_16_eq : b2_16 = coarsenTruncVecZ 4 44 (Kchunk 4 / 16) (limStage 4 6) Ap2PowK4T4B2s1.b2 := by
  refine coarsenTruncVecZ_eq_of_chunks
    (by rw [Ap2PowK4T4B2s1.b2_sound.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 16) (limStage 4 6); decide)
    fun c hc => ?_
  have h1 : nChunks (Kchunk 4 / 16) (limStage 4 6) = 1 := by decide
  have hc0 : c = 0 := by omega
  subst hc0
  rw [show b2_16 = [[b2_16_lo.getD 0 0, b2_16_lo.getD 1 0, b2_16_lo.getD 2 0, b2_16_lo.getD 3 0, b2_16_hi.getD 0 0, b2_16_hi.getD 1 0, b2_16_hi.getD 2 0, b2_16_hi.getD 3 0]] from rfl, getD_singleton_zero]
  refine coarsenTruncVecChunkZ_eq_of_ch
    (by rw [(Ap2PowK4T4B2s1.b2_sound.2 0 (by decide)).1]; decide)
    fun u hu => ?_
  rw [(Ap2PowK4T4B2s1.b2_sound.2 0 (by decide)).1] at hu
  change u < 8 at hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getD_8_0, show b2_16_lo = b2_16_lo_raw.1 from rfl, b2_16_lo_raw.2, b4_4_67_emp, cond_false_eq]; exact getD_quad_0 _ _ _ _ _
  · rw [getD_8_1, show b2_16_lo = b2_16_lo_raw.1 from rfl, b2_16_lo_raw.2, b4_4_67_emp, cond_false_eq]; exact getD_quad_1 _ _ _ _ _
  · rw [getD_8_2, show b2_16_lo = b2_16_lo_raw.1 from rfl, b2_16_lo_raw.2, b4_4_67_emp, cond_false_eq]; exact getD_quad_2 _ _ _ _ _
  · rw [getD_8_3, show b2_16_lo = b2_16_lo_raw.1 from rfl, b2_16_lo_raw.2, b4_4_67_emp, cond_false_eq]; exact getD_quad_3 _ _ _ _ _
  · rw [getD_8_4, show b2_16_hi = b2_16_hi_raw.1 from rfl, b2_16_hi_raw.2, b2_16_lo_emp, cond_false_eq]; exact getD_quad_0 _ _ _ _ _
  · rw [getD_8_5, show b2_16_hi = b2_16_hi_raw.1 from rfl, b2_16_hi_raw.2, b2_16_lo_emp, cond_false_eq]; exact getD_quad_1 _ _ _ _ _
  · rw [getD_8_6, show b2_16_hi = b2_16_hi_raw.1 from rfl, b2_16_hi_raw.2, b2_16_lo_emp, cond_false_eq]; exact getD_quad_2 _ _ _ _ _
  · rw [getD_8_7, show b2_16_hi = b2_16_hi_raw.1 from rfl, b2_16_hi_raw.2, b2_16_lo_emp, cond_false_eq]; exact getD_quad_3 _ _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_16_lo_raw : {xs : List ℕ // xs = cond b2_16_hi.isEmpty [] [coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 0 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 1 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 2 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 3 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_16_lo : List ℕ := b4_16_lo_raw.1

private theorem b4_16_lo_emp : b4_16_lo.isEmpty = false := by
  rw [show b4_16_lo = b4_16_lo_raw.1 from rfl, b4_16_lo_raw.2, b2_16_hi_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_16_hi_raw : {xs : List ℕ // xs = cond b4_16_lo.isEmpty [] [coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 4 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 5 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 6 0), coarsenTruncChunkZ 4 44 (Kchunk 4 / 16) (limStage 4 6) 0 ((Ap2PowK4T4B4s1.b4.getD 0 []).getD 7 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def b4_16_hi : List ℕ := b4_16_hi_raw.1

private theorem b4_16_hi_emp : b4_16_hi.isEmpty = false := by
  rw [show b4_16_hi = b4_16_hi_raw.1 from rfl, b4_16_hi_raw.2, b4_16_lo_emp, cond_false_eq]; rfl

noncomputable def b4_16 : List (List ℕ) := [[b4_16_lo.getD 0 0, b4_16_lo.getD 1 0, b4_16_lo.getD 2 0, b4_16_lo.getD 3 0, b4_16_hi.getD 0 0, b4_16_hi.getD 1 0, b4_16_hi.getD 2 0, b4_16_hi.getD 3 0]]

theorem b4_16_eq : b4_16 = coarsenTruncVecZ 4 44 (Kchunk 4 / 16) (limStage 4 6) Ap2PowK4T4B4s1.b4 := by
  refine coarsenTruncVecZ_eq_of_chunks
    (by rw [Ap2PowK4T4B4s1.b4_sound.1]; decide)
    (by change 1 = nChunks (Kchunk 4 / 16) (limStage 4 6); decide)
    fun c hc => ?_
  have h1 : nChunks (Kchunk 4 / 16) (limStage 4 6) = 1 := by decide
  have hc0 : c = 0 := by omega
  subst hc0
  rw [show b4_16 = [[b4_16_lo.getD 0 0, b4_16_lo.getD 1 0, b4_16_lo.getD 2 0, b4_16_lo.getD 3 0, b4_16_hi.getD 0 0, b4_16_hi.getD 1 0, b4_16_hi.getD 2 0, b4_16_hi.getD 3 0]] from rfl, getD_singleton_zero]
  refine coarsenTruncVecChunkZ_eq_of_ch
    (by rw [(Ap2PowK4T4B4s1.b4_sound.2 0 (by decide)).1]; decide)
    fun u hu => ?_
  rw [(Ap2PowK4T4B4s1.b4_sound.2 0 (by decide)).1] at hu
  change u < 8 at hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getD_8_0, show b4_16_lo = b4_16_lo_raw.1 from rfl, b4_16_lo_raw.2, b2_16_hi_emp, cond_false_eq]; exact getD_quad_0 _ _ _ _ _
  · rw [getD_8_1, show b4_16_lo = b4_16_lo_raw.1 from rfl, b4_16_lo_raw.2, b2_16_hi_emp, cond_false_eq]; exact getD_quad_1 _ _ _ _ _
  · rw [getD_8_2, show b4_16_lo = b4_16_lo_raw.1 from rfl, b4_16_lo_raw.2, b2_16_hi_emp, cond_false_eq]; exact getD_quad_2 _ _ _ _ _
  · rw [getD_8_3, show b4_16_lo = b4_16_lo_raw.1 from rfl, b4_16_lo_raw.2, b2_16_hi_emp, cond_false_eq]; exact getD_quad_3 _ _ _ _ _
  · rw [getD_8_4, show b4_16_hi = b4_16_hi_raw.1 from rfl, b4_16_hi_raw.2, b4_16_lo_emp, cond_false_eq]; exact getD_quad_0 _ _ _ _ _
  · rw [getD_8_5, show b4_16_hi = b4_16_hi_raw.1 from rfl, b4_16_hi_raw.2, b4_16_lo_emp, cond_false_eq]; exact getD_quad_1 _ _ _ _ _
  · rw [getD_8_6, show b4_16_hi = b4_16_hi_raw.1 from rfl, b4_16_hi_raw.2, b4_16_lo_emp, cond_false_eq]; exact getD_quad_2 _ _ _ _ _
  · rw [getD_8_7, show b4_16_hi = b4_16_hi_raw.1 from rfl, b4_16_hi_raw.2, b4_16_lo_emp, cond_false_eq]; exact getD_quad_3 _ _ _ _ _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b3_64_raw : {xs : List (List ℕ) // xs = cond b4_16_hi.isEmpty [] (coarsenTruncVecZ 6 44 (Kchunk 4 / 64) (limStage 4 7) Ap2PowK4T4B3s1.b3)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b3_64 : List (List ℕ) := b3_64_raw.1

theorem b3_64_eq : b3_64 = coarsenTruncVecZ 6 44 (Kchunk 4 / 64) (limStage 4 7) Ap2PowK4T4B3s1.b3 := by
  refine b3_64_raw.2.trans ?_
  rw [b4_16_hi_emp]; rfl

private theorem b3_64_emp : b3_64.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b3_64_eq, coarsenTruncVecZ_len, Ap2PowK4T4B3s1.b3_sound.1]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def b4_64_raw : {xs : List (List ℕ) // xs = cond b3_64.isEmpty [] (coarsenTruncVecZ 6 44 (Kchunk 4 / 64) (limStage 4 7) Ap2PowK4T4B4s1.b4)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

noncomputable def b4_64 : List (List ℕ) := b4_64_raw.1

theorem b4_64_eq : b4_64 = coarsenTruncVecZ 6 44 (Kchunk 4 / 64) (limStage 4 7) Ap2PowK4T4B4s1.b4 := by
  refine b4_64_raw.2.trans ?_
  rw [b3_64_emp]; rfl

private theorem b4_64_emp : b4_64.isEmpty = false := by
  refine isEmpty_false_of_len_pos ?_
  rw [b4_64_eq, coarsenTruncVecZ_len, Ap2PowK4T4B4s1.b4_sound.1]; decide

end Ap2PowK4T4Co1
end
