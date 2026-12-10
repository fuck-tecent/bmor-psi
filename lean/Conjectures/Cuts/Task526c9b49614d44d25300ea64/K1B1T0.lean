import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1A

noncomputable section
namespace Ap2PowK1B1T0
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
private noncomputable def c_s0_0_raw : {xs : List ℕ // xs = [mkB1Chunk0 1 0 0 (c1_1.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_0 : List ℕ := c_s0_0_raw.1

private theorem c_s0_0_emp : c_s0_0.isEmpty = false := by
  rw [show c_s0_0 = c_s0_0_raw.1 from rfl, c_s0_0_raw.2]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_1_raw : {xs : List ℕ // xs = cond c_s0_0.isEmpty [] [mkB1Chunk0 1 0 1 (c1_1.1.getD 1 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_1 : List ℕ := c_s0_1_raw.1

private theorem c_s0_1_emp : c_s0_1.isEmpty = false := by
  rw [show c_s0_1 = c_s0_1_raw.1 from rfl, c_s0_1_raw.2, c_s0_0_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_2_raw : {xs : List ℕ // xs = cond c_s0_1.isEmpty [] [mkB1Chunk0 1 0 2 (c1_1.1.getD 2 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_2 : List ℕ := c_s0_2_raw.1

private theorem c_s0_2_emp : c_s0_2.isEmpty = false := by
  rw [show c_s0_2 = c_s0_2_raw.1 from rfl, c_s0_2_raw.2, c_s0_1_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_3_raw : {xs : List ℕ // xs = cond c_s0_2.isEmpty [] [mkB1Chunk0 1 0 3 (c1_1.1.getD 3 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_3 : List ℕ := c_s0_3_raw.1

private theorem c_s0_3_emp : c_s0_3.isEmpty = false := by
  rw [show c_s0_3 = c_s0_3_raw.1 from rfl, c_s0_3_raw.2, c_s0_2_emp, cond_false_eq]; rfl
noncomputable def b1_s0 : List ℕ :=
  [c_s0_0.getD 0 0, c_s0_1.getD 0 0, c_s0_2.getD 0 0, c_s0_3.getD 0 0]

theorem b1_s0_eq : b1_s0 = mkB1_0 1 0 c1_1.1 := by
  have h0 : c_s0_0.getD 0 0 = mkB1Chunk0 1 0 0 (c1_1.1.getD 0 []) := by rw [show c_s0_0 = c_s0_0_raw.1 from rfl, c_s0_0_raw.2]; exact getD_singleton_zero _ _
  have h1 : c_s0_1.getD 0 0 = mkB1Chunk0 1 0 1 (c1_1.1.getD 1 []) := by rw [show c_s0_1 = c_s0_1_raw.1 from rfl, c_s0_1_raw.2, c_s0_0_emp, cond_false_eq]; exact getD_singleton_zero _ _
  have h2 : c_s0_2.getD 0 0 = mkB1Chunk0 1 0 2 (c1_1.1.getD 2 []) := by rw [show c_s0_2 = c_s0_2_raw.1 from rfl, c_s0_2_raw.2, c_s0_1_emp, cond_false_eq]; exact getD_singleton_zero _ _
  have h3 : c_s0_3.getD 0 0 = mkB1Chunk0 1 0 3 (c1_1.1.getD 3 []) := by rw [show c_s0_3 = c_s0_3_raw.1 from rfl, c_s0_3_raw.2, c_s0_2_emp, cond_false_eq]; exact getD_singleton_zero _ _
  unfold b1_s0 mkB1_0
  rw [h0, h1, h2, h3, show c1NumChunks 1 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  rfl

theorem b1_s0_sound : BlockStage0 1 0 1 b1_s0 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_1_spec
  rw [b1_s0_eq]
  exact mkB1_0_sound (by decide) (atom_logBin_supp 1 (by decide)) hrow hfit hget

theorem b1_s0_emp : b1_s0.isEmpty = false := by
  rw [show b1_s0 = _ from rfl]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_0_raw : {xs : List ℕ // xs = cond c_s0_3.isEmpty [] [mkB1Chunk0 1 1 0 (c1_1.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_0 : List ℕ := c_s1_0_raw.1

private theorem c_s1_0_emp : c_s1_0.isEmpty = false := by
  rw [show c_s1_0 = c_s1_0_raw.1 from rfl, c_s1_0_raw.2, c_s0_3_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_1_raw : {xs : List ℕ // xs = cond c_s1_0.isEmpty [] [mkB1Chunk0 1 1 1 (c1_1.1.getD 1 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_1 : List ℕ := c_s1_1_raw.1

private theorem c_s1_1_emp : c_s1_1.isEmpty = false := by
  rw [show c_s1_1 = c_s1_1_raw.1 from rfl, c_s1_1_raw.2, c_s1_0_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_2_raw : {xs : List ℕ // xs = cond c_s1_1.isEmpty [] [mkB1Chunk0 1 1 2 (c1_1.1.getD 2 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_2 : List ℕ := c_s1_2_raw.1

private theorem c_s1_2_emp : c_s1_2.isEmpty = false := by
  rw [show c_s1_2 = c_s1_2_raw.1 from rfl, c_s1_2_raw.2, c_s1_1_emp, cond_false_eq]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_3_raw : {xs : List ℕ // xs = cond c_s1_2.isEmpty [] [mkB1Chunk0 1 1 3 (c1_1.1.getD 3 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_3 : List ℕ := c_s1_3_raw.1

private theorem c_s1_3_emp : c_s1_3.isEmpty = false := by
  rw [show c_s1_3 = c_s1_3_raw.1 from rfl, c_s1_3_raw.2, c_s1_2_emp, cond_false_eq]; rfl
noncomputable def b1_s1 : List ℕ :=
  [c_s1_0.getD 0 0, c_s1_1.getD 0 0, c_s1_2.getD 0 0, c_s1_3.getD 0 0]

theorem b1_s1_eq : b1_s1 = mkB1_0 1 1 c1_1.1 := by
  have h0 : c_s1_0.getD 0 0 = mkB1Chunk0 1 1 0 (c1_1.1.getD 0 []) := by rw [show c_s1_0 = c_s1_0_raw.1 from rfl, c_s1_0_raw.2, c_s0_3_emp, cond_false_eq]; exact getD_singleton_zero _ _
  have h1 : c_s1_1.getD 0 0 = mkB1Chunk0 1 1 1 (c1_1.1.getD 1 []) := by rw [show c_s1_1 = c_s1_1_raw.1 from rfl, c_s1_1_raw.2, c_s1_0_emp, cond_false_eq]; exact getD_singleton_zero _ _
  have h2 : c_s1_2.getD 0 0 = mkB1Chunk0 1 1 2 (c1_1.1.getD 2 []) := by rw [show c_s1_2 = c_s1_2_raw.1 from rfl, c_s1_2_raw.2, c_s1_1_emp, cond_false_eq]; exact getD_singleton_zero _ _
  have h3 : c_s1_3.getD 0 0 = mkB1Chunk0 1 1 3 (c1_1.1.getD 3 []) := by rw [show c_s1_3 = c_s1_3_raw.1 from rfl, c_s1_3_raw.2, c_s1_2_emp, cond_false_eq]; exact getD_singleton_zero _ _
  unfold b1_s1 mkB1_0
  rw [h0, h1, h2, h3, show c1NumChunks 1 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  rfl

theorem b1_s1_sound : BlockStage0 1 1 1 b1_s1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_1_spec
  rw [b1_s1_eq]
  exact mkB1_0_sound (by decide) (atom_logBin_supp 1 (by decide)) hrow hfit hget

theorem b1_s1_emp : b1_s1.isEmpty = false := by
  rw [show b1_s1 = _ from rfl]; rfl

end Ap2PowK1B1T0
end
