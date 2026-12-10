import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1B1T1

noncomputable section
namespace Ap2PowK1B2T1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowSignedOps

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private theorem getD_cons_zero {α : Type*} (a : α) (xs : List α) (d : α) : (a :: xs).getD 0 d = a := rfl
private theorem getD_cons_succ {α : Type*} (a : α) (xs : List α) (n : ℕ) (d : α) : (a :: xs).getD (n + 1) d = xs.getD n d := rfl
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
private theorem getD_pent_0 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 0 d = a := rfl
private theorem getD_pent_1 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 1 d = b := rfl
private theorem getD_pent_2 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 2 d = c := rfl
private theorem getD_pent_3 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 3 d = e := rfl
private theorem getD_pent_4 {α : Type*} (a b c e f d : α) : ([a, b, c, e, f] : List α).getD 4 d = f := rfl
private theorem sum_map_range_one (f : ℕ → ℕ) : ((List.range 1).map f).sum = f 0 := by simp
private theorem sum_map_range_two (f : ℕ → ℕ) : ((List.range 2).map f).sum = f 0 + f 1 := by simp [List.range_succ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_0_raw : {xs : List (List ℕ) // xs = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 0).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_0 : List (List ℕ) := c_s0_0_raw.1

private theorem c_s0_0_eq : c_s0_0 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 0).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 0)] := by
  exact c_s0_0_raw.2

private theorem c_s0_0_emp : c_s0_0.isEmpty = false := by
  rw [show c_s0_0 = c_s0_0_raw.1 from rfl, c_s0_0_raw.2]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_1_raw : {xs : List (List ℕ) // xs = cond c_s0_0.isEmpty [] ([(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 1).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 1)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_1 : List (List ℕ) := c_s0_1_raw.1

private theorem c_s0_1_eq : c_s0_1 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 1).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 1)] := by
  refine c_s0_1_raw.2.trans ?_
  rw [c_s0_0_emp]; rfl

private theorem c_s0_1_emp : c_s0_1.isEmpty = false := by
  rw [show c_s0_1 = c_s0_1_raw.1 from rfl, c_s0_1_raw.2, c_s0_0_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_2_raw : {xs : List (List ℕ) // xs = cond c_s0_1.isEmpty [] ([(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 2).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 2)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_2 : List (List ℕ) := c_s0_2_raw.1

private theorem c_s0_2_eq : c_s0_2 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 2).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 2)] := by
  refine c_s0_2_raw.2.trans ?_
  rw [c_s0_1_emp]; rfl

private theorem c_s0_2_emp : c_s0_2.isEmpty = false := by
  rw [show c_s0_2 = c_s0_2_raw.1 from rfl, c_s0_2_raw.2, c_s0_1_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_3_raw : {xs : List (List ℕ) // xs = cond c_s0_2.isEmpty [] ([(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 3).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 3)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_3 : List (List ℕ) := c_s0_3_raw.1

private theorem c_s0_3_eq : c_s0_3 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 3).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 3)] := by
  refine c_s0_3_raw.2.trans ?_
  rw [c_s0_2_emp]; rfl

private theorem c_s0_3_emp : c_s0_3.isEmpty = false := by
  rw [show c_s0_3 = c_s0_3_raw.1 from rfl, c_s0_3_raw.2, c_s0_2_emp, cond_false_eq]; rfl
noncomputable def b2_pre_s0 : List (List ℕ) :=
  [c_s0_0.getD 0 [], c_s0_1.getD 0 [], c_s0_2.getD 0 [], c_s0_3.getD 0 []]

theorem b2_pre_s0_len : b2_pre_s0.length = 4 := rfl

theorem b2_pre_s0_getD : ∀ c < 4,
    b2_pre_s0.getD c [] = (chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s0 c).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) c) := by
  intro c hc
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · unfold b2_pre_s0; rw [getD_quad_0, c_s0_0_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre_s0; rw [getD_quad_1, c_s0_1_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre_s0; rw [getD_quad_2, c_s0_2_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre_s0; rw [getD_quad_3, c_s0_3_eq]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_0_raw : {xs : List (List ℕ) // xs = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 0).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 0)]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_0 : List (List ℕ) := c_s1_0_raw.1

private theorem c_s1_0_eq : c_s1_0 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 0).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 0)] := by
  exact c_s1_0_raw.2

private theorem c_s1_0_emp : c_s1_0.isEmpty = false := by
  rw [show c_s1_0 = c_s1_0_raw.1 from rfl, c_s1_0_raw.2]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_1_raw : {xs : List (List ℕ) // xs = cond c_s1_0.isEmpty [] ([(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 1).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 1)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_1 : List (List ℕ) := c_s1_1_raw.1

private theorem c_s1_1_eq : c_s1_1 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 1).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 1)] := by
  refine c_s1_1_raw.2.trans ?_
  rw [c_s1_0_emp]; rfl

private theorem c_s1_1_emp : c_s1_1.isEmpty = false := by
  rw [show c_s1_1 = c_s1_1_raw.1 from rfl, c_s1_1_raw.2, c_s1_0_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_2_raw : {xs : List (List ℕ) // xs = cond c_s1_1.isEmpty [] ([(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 2).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 2)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_2 : List (List ℕ) := c_s1_2_raw.1

private theorem c_s1_2_eq : c_s1_2 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 2).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 2)] := by
  refine c_s1_2_raw.2.trans ?_
  rw [c_s1_1_emp]; rfl

private theorem c_s1_2_emp : c_s1_2.isEmpty = false := by
  rw [show c_s1_2 = c_s1_2_raw.1 from rfl, c_s1_2_raw.2, c_s1_1_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_3_raw : {xs : List (List ℕ) // xs = cond c_s1_2.isEmpty [] ([(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 3).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 3)])} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_3 : List (List ℕ) := c_s1_3_raw.1

private theorem c_s1_3_eq : c_s1_3 = [(chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 3).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) 3)] := by
  refine c_s1_3_raw.2.trans ?_
  rw [c_s1_2_emp]; rfl

private theorem c_s1_3_emp : c_s1_3.isEmpty = false := by
  rw [show c_s1_3 = c_s1_3_raw.1 from rfl, c_s1_3_raw.2, c_s1_2_emp, cond_false_eq]; rfl
noncomputable def b2_pre_s1 : List (List ℕ) :=
  [c_s1_0.getD 0 [], c_s1_1.getD 0 [], c_s1_2.getD 0 [], c_s1_3.getD 0 []]

theorem b2_pre_s1_len : b2_pre_s1.length = 4 := rfl

theorem b2_pre_s1_getD : ∀ c < 4,
    b2_pre_s1.getD c [] = (chunkNegSqAtZ 44 (Kchunk 1) 0 Ap2PowK1B1T1.b1_s1 c).map (truncChunkZ 44 (Kchunk 1) (limStage 1 2) c) := by
  intro c hc
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · unfold b2_pre_s1; rw [getD_quad_0, c_s1_0_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre_s1; rw [getD_quad_1, c_s1_1_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre_s1; rw [getD_quad_2, c_s1_2_eq]; exact getD_singleton_zero _ _
  · unfold b2_pre_s1; rw [getD_quad_3, c_s1_3_eq]; exact getD_singleton_zero _ _

end Ap2PowK1B2T1
end
