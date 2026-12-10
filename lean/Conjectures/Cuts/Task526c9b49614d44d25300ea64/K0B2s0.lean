import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0B1s0

noncomputable section
namespace Ap2PowK0B2s0
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl
private theorem getD_pair_zero {α : Type*} (a b d : α) : ([a, b] : List α).getD 0 d = a := rfl
private theorem getD_pair_one {α : Type*} (a b d : α) : ([a, b] : List α).getD 1 d = b := rfl
private theorem getD_triple_0 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 0 d = a := rfl
private theorem getD_triple_1 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 1 d = b := rfl
private theorem getD_triple_2 {α : Type*} (a b c d : α) : ([a, b, c] : List α).getD 2 d = c := rfl
private theorem getD_quad_0 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 0 d = a := rfl
private theorem getD_quad_1 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 1 d = b := rfl
private theorem getD_quad_2 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 2 d = c := rfl
private theorem getD_quad_3 {α : Type*} (a b c e d : α) : ([a, b, c, e] : List α).getD 3 d = e := rfl
private theorem getD_5_0 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 0 d = a0 := rfl
private theorem getD_5_1 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 1 d = a1 := rfl
private theorem getD_5_2 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 2 d = a2 := rfl
private theorem getD_5_3 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 3 d = a3 := rfl
private theorem getD_5_4 {α : Type*} (a0 a1 a2 a3 a4 d : α) : ([a0, a1, a2, a3, a4] : List α).getD 4 d = a4 := rfl
private theorem getD_6_0 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 0 d = a0 := rfl
private theorem getD_6_1 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 1 d = a1 := rfl
private theorem getD_6_2 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 2 d = a2 := rfl
private theorem getD_6_3 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 3 d = a3 := rfl
private theorem getD_6_4 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 4 d = a4 := rfl
private theorem getD_6_5 {α : Type*} (a0 a1 a2 a3 a4 a5 d : α) : ([a0, a1, a2, a3, a4, a5] : List α).getD 5 d = a5 := rfl
private theorem getD_7_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 0 d = a0 := rfl
private theorem getD_7_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 1 d = a1 := rfl
private theorem getD_7_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 2 d = a2 := rfl
private theorem getD_7_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 3 d = a3 := rfl
private theorem getD_7_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 4 d = a4 := rfl
private theorem getD_7_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 5 d = a5 := rfl
private theorem getD_7_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 d : α) : ([a0, a1, a2, a3, a4, a5, a6] : List α).getD 6 d = a6 := rfl
private theorem getD_8_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 0 d = a0 := rfl
private theorem getD_8_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 1 d = a1 := rfl
private theorem getD_8_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 2 d = a2 := rfl
private theorem getD_8_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 3 d = a3 := rfl
private theorem getD_8_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 4 d = a4 := rfl
private theorem getD_8_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 5 d = a5 := rfl
private theorem getD_8_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 6 d = a6 := rfl
private theorem getD_8_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 d : α) : ([a0, a1, a2, a3, a4, a5, a6, a7] : List α).getD 7 d = a7 := rfl
private theorem sum_map_range_two (f : ℕ → ℕ) : ((List.range 2).map f).sum = f 0 + f 1 := by simp [List.range_succ]
private theorem map_range_getD {α : Type*} (n c : ℕ) (f : ℕ → α) (d : α) (hc : c < n) :
    ((List.range n).map f).getD c d = f c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_0_raw : {xs : List ℕ // xs = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 0 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_0 : List ℕ := c_0_raw.1

private theorem c_0_eq : c_0 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 0 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 0)] := by
  exact c_0_raw.2

private theorem c_0_emp : c_0.isEmpty = false := by
  rw [c_0_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_2_raw : {xs : List ℕ // xs = cond c_0.isEmpty [] [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 2 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 2)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_2 : List ℕ := c_2_raw.1

private theorem c_2_eq : c_2 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 2 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 2)] := by
  refine c_2_raw.2.trans ?_
  rw [c_0_emp]; rfl

private theorem c_2_emp : c_2.isEmpty = false := by
  rw [c_2_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_4_raw : {xs : List ℕ // xs = cond c_2.isEmpty [] [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 4 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 4)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_4 : List ℕ := c_4_raw.1

private theorem c_4_eq : c_4 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 4 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 4)] := by
  refine c_4_raw.2.trans ?_
  rw [c_2_emp]; rfl

private theorem c_4_emp : c_4.isEmpty = false := by
  rw [c_4_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_6_raw : {xs : List ℕ // xs = cond c_4.isEmpty [] [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 6 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 6)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_6 : List ℕ := c_6_raw.1

private theorem c_6_eq : c_6 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 6 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 6)] := by
  refine c_6_raw.2.trans ?_
  rw [c_4_emp]; rfl

private theorem c_6_emp : c_6.isEmpty = false := by
  rw [c_6_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_1_raw : {xs : List ℕ // xs = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 1 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 1)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_1 : List ℕ := c_1_raw.1

private theorem c_1_eq : c_1 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 1 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 1)] := by
  exact c_1_raw.2

private theorem c_1_emp : c_1.isEmpty = false := by
  rw [c_1_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_3_raw : {xs : List ℕ // xs = cond c_1.isEmpty [] [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 3 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 3)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_3 : List ℕ := c_3_raw.1

private theorem c_3_eq : c_3 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 3 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 3)] := by
  refine c_3_raw.2.trans ?_
  rw [c_1_emp]; rfl

private theorem c_3_emp : c_3.isEmpty = false := by
  rw [c_3_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_5_raw : {xs : List ℕ // xs = cond c_3.isEmpty [] [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 5 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 5)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_5 : List ℕ := c_5_raw.1

private theorem c_5_eq : c_5 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 5 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 5)] := by
  refine c_5_raw.2.trans ?_
  rw [c_3_emp]; rfl

private theorem c_5_emp : c_5.isEmpty = false := by
  rw [c_5_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_7_raw : {xs : List ℕ // xs = cond c_5.isEmpty [] [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 7 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 7)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_7 : List ℕ := c_7_raw.1

private theorem c_7_eq : c_7 = [truncChunkZ 44 (Kchunk 0) (limStage 0 2) 7 (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 7)] := by
  refine c_7_raw.2.trans ?_
  rw [c_5_emp]; rfl

private theorem c_7_emp : c_7.isEmpty = false := by
  rw [c_7_eq]; rfl

noncomputable def b2_pre : List ℕ :=
  [c_0.getD 0 0, c_1.getD 0 0, c_2.getD 0 0, c_3.getD 0 0, c_4.getD 0 0, c_5.getD 0 0, c_6.getD 0 0, c_7.getD 0 0]

theorem b2_pre_len : b2_pre.length = 8 := rfl

theorem b2_pre_getD : ∀ c < 8,
    b2_pre.getD c 0 = truncChunkZ 44 (Kchunk 0) (limStage 0 2) c (chunkSqAtZ 44 (Kchunk 0) Ap2PowK0B1s0.b1 c) := by
  intro c hc
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold b2_pre; rw [getD_8_0, c_0_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_1, c_1_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_2, c_2_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_3, c_3_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_4, c_4_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_5, c_5_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_6, c_6_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre; rw [getD_8_7, c_7_eq]; exact getD_singleton_zero _ _

end Ap2PowK0B2s0
end
