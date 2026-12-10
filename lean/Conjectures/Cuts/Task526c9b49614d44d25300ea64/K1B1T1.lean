import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.C1A

noncomputable section
namespace Ap2PowK1B1T1
open Finset Ap2PowWords Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowBanksAll Ap2PowC1A Ap2PowSignedOps

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl
private theorem getD_singleton_zero {α : Type*} (x d : α) : ([x] : List α).getD 0 d = x := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_0_raw : {xs : List (List ℕ) // xs = [mkB1ChunkPos 1 0 1 0 (c1_1.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_0_box : List (List ℕ) := c_s0_0_raw.1

private theorem c_s0_0_box_emp : c_s0_0_box.isEmpty = false := by
  rw [show c_s0_0_box = c_s0_0_raw.1 from rfl, c_s0_0_raw.2]; rfl

private noncomputable def c_s0_0 : List ℕ := c_s0_0_box.getD 0 []

private theorem c_s0_0_eq : c_s0_0 = mkB1ChunkPos 1 0 1 0 (c1_1.1.getD 0 []) := by
  rw [show c_s0_0 = c_s0_0_box.getD 0 [] from rfl, show c_s0_0_box = c_s0_0_raw.1 from rfl, c_s0_0_raw.2]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_1_raw : {xs : List (List ℕ) // xs = cond c_s0_0_box.isEmpty [] [mkB1ChunkPos 1 0 1 1 (c1_1.1.getD 1 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_1_box : List (List ℕ) := c_s0_1_raw.1

private theorem c_s0_1_box_emp : c_s0_1_box.isEmpty = false := by
  rw [show c_s0_1_box = c_s0_1_raw.1 from rfl, c_s0_1_raw.2, c_s0_0_box_emp, cond_false_eq]; rfl

private noncomputable def c_s0_1 : List ℕ := c_s0_1_box.getD 0 []

private theorem c_s0_1_eq : c_s0_1 = mkB1ChunkPos 1 0 1 1 (c1_1.1.getD 1 []) := by
  rw [show c_s0_1 = c_s0_1_box.getD 0 [] from rfl, show c_s0_1_box = c_s0_1_raw.1 from rfl, c_s0_1_raw.2, c_s0_0_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_2_raw : {xs : List (List ℕ) // xs = cond c_s0_1_box.isEmpty [] [mkB1ChunkPos 1 0 1 2 (c1_1.1.getD 2 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_2_box : List (List ℕ) := c_s0_2_raw.1

private theorem c_s0_2_box_emp : c_s0_2_box.isEmpty = false := by
  rw [show c_s0_2_box = c_s0_2_raw.1 from rfl, c_s0_2_raw.2, c_s0_1_box_emp, cond_false_eq]; rfl

private noncomputable def c_s0_2 : List ℕ := c_s0_2_box.getD 0 []

private theorem c_s0_2_eq : c_s0_2 = mkB1ChunkPos 1 0 1 2 (c1_1.1.getD 2 []) := by
  rw [show c_s0_2 = c_s0_2_box.getD 0 [] from rfl, show c_s0_2_box = c_s0_2_raw.1 from rfl, c_s0_2_raw.2, c_s0_1_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s0_3_raw : {xs : List (List ℕ) // xs = cond c_s0_2_box.isEmpty [] [mkB1ChunkPos 1 0 1 3 (c1_1.1.getD 3 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s0_3_box : List (List ℕ) := c_s0_3_raw.1

private theorem c_s0_3_box_emp : c_s0_3_box.isEmpty = false := by
  rw [show c_s0_3_box = c_s0_3_raw.1 from rfl, c_s0_3_raw.2, c_s0_2_box_emp, cond_false_eq]; rfl

private noncomputable def c_s0_3 : List ℕ := c_s0_3_box.getD 0 []

private theorem c_s0_3_eq : c_s0_3 = mkB1ChunkPos 1 0 1 3 (c1_1.1.getD 3 []) := by
  rw [show c_s0_3 = c_s0_3_box.getD 0 [] from rfl, show c_s0_3_box = c_s0_3_raw.1 from rfl, c_s0_3_raw.2, c_s0_2_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
noncomputable def b1_s0 : List (List ℕ) :=
  [c_s0_0, c_s0_1, c_s0_2, c_s0_3]

theorem b1_s0_eq : b1_s0 = mkB1_pos 1 0 1 c1_1.1 := by
  unfold b1_s0 mkB1_pos
  rw [c_s0_0_eq, c_s0_1_eq, c_s0_2_eq, c_s0_3_eq,
      show c1NumChunks 1 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  rfl

theorem b1_s0_sound : BlockStagePos 1 0 1 1 b1_s0 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_1_spec
  rw [b1_s0_eq]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 1 (by decide)) hrow hfit hget

theorem b1_s0_emp : b1_s0.isEmpty = false := by
  rw [show b1_s0 = _ from rfl]; rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_0_raw : {xs : List (List ℕ) // xs = cond c_s0_3_box.isEmpty [] [mkB1ChunkPos 1 1 1 0 (c1_1.1.getD 0 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_0_box : List (List ℕ) := c_s1_0_raw.1

private theorem c_s1_0_box_emp : c_s1_0_box.isEmpty = false := by
  rw [show c_s1_0_box = c_s1_0_raw.1 from rfl, c_s1_0_raw.2, c_s0_3_box_emp, cond_false_eq]; rfl

private noncomputable def c_s1_0 : List ℕ := c_s1_0_box.getD 0 []

private theorem c_s1_0_eq : c_s1_0 = mkB1ChunkPos 1 1 1 0 (c1_1.1.getD 0 []) := by
  rw [show c_s1_0 = c_s1_0_box.getD 0 [] from rfl, show c_s1_0_box = c_s1_0_raw.1 from rfl, c_s1_0_raw.2, c_s0_3_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_1_raw : {xs : List (List ℕ) // xs = cond c_s1_0_box.isEmpty [] [mkB1ChunkPos 1 1 1 1 (c1_1.1.getD 1 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_1_box : List (List ℕ) := c_s1_1_raw.1

private theorem c_s1_1_box_emp : c_s1_1_box.isEmpty = false := by
  rw [show c_s1_1_box = c_s1_1_raw.1 from rfl, c_s1_1_raw.2, c_s1_0_box_emp, cond_false_eq]; rfl

private noncomputable def c_s1_1 : List ℕ := c_s1_1_box.getD 0 []

private theorem c_s1_1_eq : c_s1_1 = mkB1ChunkPos 1 1 1 1 (c1_1.1.getD 1 []) := by
  rw [show c_s1_1 = c_s1_1_box.getD 0 [] from rfl, show c_s1_1_box = c_s1_1_raw.1 from rfl, c_s1_1_raw.2, c_s1_0_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_2_raw : {xs : List (List ℕ) // xs = cond c_s1_1_box.isEmpty [] [mkB1ChunkPos 1 1 1 2 (c1_1.1.getD 2 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_2_box : List (List ℕ) := c_s1_2_raw.1

private theorem c_s1_2_box_emp : c_s1_2_box.isEmpty = false := by
  rw [show c_s1_2_box = c_s1_2_raw.1 from rfl, c_s1_2_raw.2, c_s1_1_box_emp, cond_false_eq]; rfl

private noncomputable def c_s1_2 : List ℕ := c_s1_2_box.getD 0 []

private theorem c_s1_2_eq : c_s1_2 = mkB1ChunkPos 1 1 1 2 (c1_1.1.getD 2 []) := by
  rw [show c_s1_2 = c_s1_2_box.getD 0 [] from rfl, show c_s1_2_box = c_s1_2_raw.1 from rfl, c_s1_2_raw.2, c_s1_1_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def c_s1_3_raw : {xs : List (List ℕ) // xs = cond c_s1_2_box.isEmpty [] [mkB1ChunkPos 1 1 1 3 (c1_1.1.getD 3 [])]} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def c_s1_3_box : List (List ℕ) := c_s1_3_raw.1

private theorem c_s1_3_box_emp : c_s1_3_box.isEmpty = false := by
  rw [show c_s1_3_box = c_s1_3_raw.1 from rfl, c_s1_3_raw.2, c_s1_2_box_emp, cond_false_eq]; rfl

private noncomputable def c_s1_3 : List ℕ := c_s1_3_box.getD 0 []

private theorem c_s1_3_eq : c_s1_3 = mkB1ChunkPos 1 1 1 3 (c1_1.1.getD 3 []) := by
  rw [show c_s1_3 = c_s1_3_box.getD 0 [] from rfl, show c_s1_3_box = c_s1_3_raw.1 from rfl, c_s1_3_raw.2, c_s1_2_box_emp, cond_false_eq]; exact getD_singleton_zero _ _
noncomputable def b1_s1 : List (List ℕ) :=
  [c_s1_0, c_s1_1, c_s1_2, c_s1_3]

theorem b1_s1_eq : b1_s1 = mkB1_pos 1 1 1 c1_1.1 := by
  unfold b1_s1 mkB1_pos
  rw [c_s1_0_eq, c_s1_1_eq, c_s1_2_eq, c_s1_3_eq,
      show c1NumChunks 1 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  rfl

theorem b1_s1_sound : BlockStagePos 1 1 1 1 b1_s1 := by
  obtain ⟨_, hrow, hfit, hget⟩ := c1_1_spec
  rw [b1_s1_eq]
  exact mkB1_pos_sound (by decide) (by decide) (atom_logBin_supp 1 (by decide)) hrow hfit hget

theorem b1_s1_emp : b1_s1.isEmpty = false := by
  rw [show b1_s1 = _ from rfl]; rfl

end Ap2PowK1B1T1
end
