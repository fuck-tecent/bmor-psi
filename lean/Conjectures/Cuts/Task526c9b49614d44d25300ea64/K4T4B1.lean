import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1B

noncomputable section
namespace Ap2PowK4T4B1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1B Ap2PowSignedOps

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
private noncomputable def u_s0_0_raw : {xs : List ℕ // xs = [mkB1ChunkPosCh 4 0 4 0 0 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_0 : List ℕ := u_s0_0_raw.1

private theorem u_s0_0_emp : u_s0_0.isEmpty = false := by
  rw [show u_s0_0 = u_s0_0_raw.1 from rfl, u_s0_0_raw.2]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_1_raw : {xs : List ℕ // xs = cond u_s0_0.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 1 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_1 : List ℕ := u_s0_1_raw.1

private theorem u_s0_1_emp : u_s0_1.isEmpty = false := by
  rw [show u_s0_1 = u_s0_1_raw.1 from rfl, u_s0_1_raw.2, u_s0_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_2_raw : {xs : List ℕ // xs = cond u_s0_1.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 2 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_2 : List ℕ := u_s0_2_raw.1

private theorem u_s0_2_emp : u_s0_2.isEmpty = false := by
  rw [show u_s0_2 = u_s0_2_raw.1 from rfl, u_s0_2_raw.2, u_s0_1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_3_raw : {xs : List ℕ // xs = cond u_s0_2.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 3 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_3 : List ℕ := u_s0_3_raw.1

private theorem u_s0_3_emp : u_s0_3.isEmpty = false := by
  rw [show u_s0_3 = u_s0_3_raw.1 from rfl, u_s0_3_raw.2, u_s0_2_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_4_raw : {xs : List ℕ // xs = cond u_s0_3.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 4 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_4 : List ℕ := u_s0_4_raw.1

private theorem u_s0_4_emp : u_s0_4.isEmpty = false := by
  rw [show u_s0_4 = u_s0_4_raw.1 from rfl, u_s0_4_raw.2, u_s0_3_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_5_raw : {xs : List ℕ // xs = cond u_s0_4.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 5 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_5 : List ℕ := u_s0_5_raw.1

private theorem u_s0_5_emp : u_s0_5.isEmpty = false := by
  rw [show u_s0_5 = u_s0_5_raw.1 from rfl, u_s0_5_raw.2, u_s0_4_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_6_raw : {xs : List ℕ // xs = cond u_s0_5.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 6 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_6 : List ℕ := u_s0_6_raw.1

private theorem u_s0_6_emp : u_s0_6.isEmpty = false := by
  rw [show u_s0_6 = u_s0_6_raw.1 from rfl, u_s0_6_raw.2, u_s0_5_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s0_7_raw : {xs : List ℕ // xs = cond u_s0_6.isEmpty [] [mkB1ChunkPosCh 4 0 4 0 7 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s0_7 : List ℕ := u_s0_7_raw.1

private theorem u_s0_7_emp : u_s0_7.isEmpty = false := by
  rw [show u_s0_7 = u_s0_7_raw.1 from rfl, u_s0_7_raw.2, u_s0_6_emp, cond_false_eq]; rfl

private theorem b1_s0_c0_eq : [u_s0_0.getD 0 0, u_s0_1.getD 0 0, u_s0_2.getD 0 0, u_s0_3.getD 0 0, u_s0_4.getD 0 0, u_s0_5.getD 0 0, u_s0_6.getD 0 0, u_s0_7.getD 0 0] = mkB1ChunkPos 4 0 4 0 (c1_4.1.getD 0 []) := by
  obtain ⟨_, hrow, _, _⟩ := c1_4_spec
  refine mkB1ChunkPos_eq_of_ch (by decide) (hrow 0 (by decide)) rfl fun u hu => ?_
  change u < 8 at hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getD_8_0, show u_s0_0 = u_s0_0_raw.1 from rfl, u_s0_0_raw.2]; exact getD_singleton_zero _ _
  · rw [getD_8_1, show u_s0_1 = u_s0_1_raw.1 from rfl, u_s0_1_raw.2, u_s0_0_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_2, show u_s0_2 = u_s0_2_raw.1 from rfl, u_s0_2_raw.2, u_s0_1_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_3, show u_s0_3 = u_s0_3_raw.1 from rfl, u_s0_3_raw.2, u_s0_2_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_4, show u_s0_4 = u_s0_4_raw.1 from rfl, u_s0_4_raw.2, u_s0_3_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_5, show u_s0_5 = u_s0_5_raw.1 from rfl, u_s0_5_raw.2, u_s0_4_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_6, show u_s0_6 = u_s0_6_raw.1 from rfl, u_s0_6_raw.2, u_s0_5_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_7, show u_s0_7 = u_s0_7_raw.1 from rfl, u_s0_7_raw.2, u_s0_6_emp, cond_false_eq]; exact getD_singleton_zero _ _

noncomputable def b1_s0 : List (List ℕ) := [[u_s0_0.getD 0 0, u_s0_1.getD 0 0, u_s0_2.getD 0 0, u_s0_3.getD 0 0, u_s0_4.getD 0 0, u_s0_5.getD 0 0, u_s0_6.getD 0 0, u_s0_7.getD 0 0]]

theorem b1_s0_eq : b1_s0 = mkB1_pos 4 0 4 c1_4.1 := by
  unfold b1_s0 mkB1_pos
  rw [b1_s0_c0_eq, show c1NumChunks 4 = 1 from rfl, show List.range 1 = [0] from rfl]
  rfl

theorem b1_s0_sound : BlockStagePos 4 0 4 1 b1_s0 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  rw [b1_s0_eq]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget

theorem b1_s0_emp : b1_s0.isEmpty = false := by
  rw [show b1_s0 = _ from rfl]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_0_raw : {xs : List ℕ // xs = cond u_s0_7.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 0 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_0 : List ℕ := u_s1_0_raw.1

private theorem u_s1_0_emp : u_s1_0.isEmpty = false := by
  rw [show u_s1_0 = u_s1_0_raw.1 from rfl, u_s1_0_raw.2, u_s0_7_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_1_raw : {xs : List ℕ // xs = cond u_s1_0.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 1 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_1 : List ℕ := u_s1_1_raw.1

private theorem u_s1_1_emp : u_s1_1.isEmpty = false := by
  rw [show u_s1_1 = u_s1_1_raw.1 from rfl, u_s1_1_raw.2, u_s1_0_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_2_raw : {xs : List ℕ // xs = cond u_s1_1.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 2 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_2 : List ℕ := u_s1_2_raw.1

private theorem u_s1_2_emp : u_s1_2.isEmpty = false := by
  rw [show u_s1_2 = u_s1_2_raw.1 from rfl, u_s1_2_raw.2, u_s1_1_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_3_raw : {xs : List ℕ // xs = cond u_s1_2.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 3 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_3 : List ℕ := u_s1_3_raw.1

private theorem u_s1_3_emp : u_s1_3.isEmpty = false := by
  rw [show u_s1_3 = u_s1_3_raw.1 from rfl, u_s1_3_raw.2, u_s1_2_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_4_raw : {xs : List ℕ // xs = cond u_s1_3.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 4 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_4 : List ℕ := u_s1_4_raw.1

private theorem u_s1_4_emp : u_s1_4.isEmpty = false := by
  rw [show u_s1_4 = u_s1_4_raw.1 from rfl, u_s1_4_raw.2, u_s1_3_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_5_raw : {xs : List ℕ // xs = cond u_s1_4.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 5 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_5 : List ℕ := u_s1_5_raw.1

private theorem u_s1_5_emp : u_s1_5.isEmpty = false := by
  rw [show u_s1_5 = u_s1_5_raw.1 from rfl, u_s1_5_raw.2, u_s1_4_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_6_raw : {xs : List ℕ // xs = cond u_s1_5.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 6 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_6 : List ℕ := u_s1_6_raw.1

private theorem u_s1_6_emp : u_s1_6.isEmpty = false := by
  rw [show u_s1_6 = u_s1_6_raw.1 from rfl, u_s1_6_raw.2, u_s1_5_emp, cond_false_eq]; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def u_s1_7_raw : {xs : List ℕ // xs = cond u_s1_6.isEmpty [] [mkB1ChunkPosCh 4 1 4 0 7 (c1_4.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def u_s1_7 : List ℕ := u_s1_7_raw.1

private theorem u_s1_7_emp : u_s1_7.isEmpty = false := by
  rw [show u_s1_7 = u_s1_7_raw.1 from rfl, u_s1_7_raw.2, u_s1_6_emp, cond_false_eq]; rfl

private theorem b1_s1_c0_eq : [u_s1_0.getD 0 0, u_s1_1.getD 0 0, u_s1_2.getD 0 0, u_s1_3.getD 0 0, u_s1_4.getD 0 0, u_s1_5.getD 0 0, u_s1_6.getD 0 0, u_s1_7.getD 0 0] = mkB1ChunkPos 4 1 4 0 (c1_4.1.getD 0 []) := by
  obtain ⟨_, hrow, _, _⟩ := c1_4_spec
  refine mkB1ChunkPos_eq_of_ch (by decide) (hrow 0 (by decide)) rfl fun u hu => ?_
  change u < 8 at hu
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getD_8_0, show u_s1_0 = u_s1_0_raw.1 from rfl, u_s1_0_raw.2, u_s0_7_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_1, show u_s1_1 = u_s1_1_raw.1 from rfl, u_s1_1_raw.2, u_s1_0_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_2, show u_s1_2 = u_s1_2_raw.1 from rfl, u_s1_2_raw.2, u_s1_1_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_3, show u_s1_3 = u_s1_3_raw.1 from rfl, u_s1_3_raw.2, u_s1_2_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_4, show u_s1_4 = u_s1_4_raw.1 from rfl, u_s1_4_raw.2, u_s1_3_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_5, show u_s1_5 = u_s1_5_raw.1 from rfl, u_s1_5_raw.2, u_s1_4_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_6, show u_s1_6 = u_s1_6_raw.1 from rfl, u_s1_6_raw.2, u_s1_5_emp, cond_false_eq]; exact getD_singleton_zero _ _
  · rw [getD_8_7, show u_s1_7 = u_s1_7_raw.1 from rfl, u_s1_7_raw.2, u_s1_6_emp, cond_false_eq]; exact getD_singleton_zero _ _

noncomputable def b1_s1 : List (List ℕ) := [[u_s1_0.getD 0 0, u_s1_1.getD 0 0, u_s1_2.getD 0 0, u_s1_3.getD 0 0, u_s1_4.getD 0 0, u_s1_5.getD 0 0, u_s1_6.getD 0 0, u_s1_7.getD 0 0]]

theorem b1_s1_eq : b1_s1 = mkB1_pos 4 1 4 c1_4.1 := by
  unfold b1_s1 mkB1_pos
  rw [b1_s1_c0_eq, show c1NumChunks 4 = 1 from rfl, show List.range 1 = [0] from rfl]
  rfl

theorem b1_s1_sound : BlockStagePos 4 1 4 1 b1_s1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_4_spec
  rw [b1_s1_eq]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 4 (by decide)) hrow hfit hget

theorem b1_s1_emp : b1_s1.isEmpty = false := by
  rw [show b1_s1 = _ from rfl]; rfl

end Ap2PowK4T4B1
end
