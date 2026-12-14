import Conjectures.Erdos.P1017.Hard24

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- EmptySatCornerHardMomentThird
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_0 (z u w : I) :
    momentStage3 0 0 z u w = bEval 6 (fun k => momentStage2 0 0 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_1 (z u w : I) :
    momentStage3 0 1 z u w = bEval 6 (fun k => momentStage2 0 1 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_2 (z u w : I) :
    momentStage3 0 2 z u w = bEval 6 (fun k => momentStage2 0 2 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_3 (z u w : I) :
    momentStage3 0 3 z u w = bEval 6 (fun k => momentStage2 0 3 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_4 (z u w : I) :
    momentStage3 0 4 z u w = bEval 6 (fun k => momentStage2 0 4 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_5 (z u w : I) :
    momentStage3 0 5 z u w = bEval 6 (fun k => momentStage2 0 5 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_0_6 (z u w : I) :
    momentStage3 0 6 z u w = bEval 6 (fun k => momentStage2 0 6 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_0 (z u w : I) :
    momentStage3 1 0 z u w = bEval 6 (fun k => momentStage2 1 0 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_1 (z u w : I) :
    momentStage3 1 1 z u w = bEval 6 (fun k => momentStage2 1 1 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_2 (z u w : I) :
    momentStage3 1 2 z u w = bEval 6 (fun k => momentStage2 1 2 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_3 (z u w : I) :
    momentStage3 1 3 z u w = bEval 6 (fun k => momentStage2 1 3 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_4 (z u w : I) :
    momentStage3 1 4 z u w = bEval 6 (fun k => momentStage2 1 4 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_5 (z u w : I) :
    momentStage3 1 5 z u w = bEval 6 (fun k => momentStage2 1 5 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_1_6 (z u w : I) :
    momentStage3 1 6 z u w = bEval 6 (fun k => momentStage2 1 6 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_0 (z u w : I) :
    momentStage3 2 0 z u w = bEval 6 (fun k => momentStage2 2 0 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_1 (z u w : I) :
    momentStage3 2 1 z u w = bEval 6 (fun k => momentStage2 2 1 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_2 (z u w : I) :
    momentStage3 2 2 z u w = bEval 6 (fun k => momentStage2 2 2 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_3 (z u w : I) :
    momentStage3 2 3 z u w = bEval 6 (fun k => momentStage2 2 3 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_4 (z u w : I) :
    momentStage3 2 4 z u w = bEval 6 (fun k => momentStage2 2 4 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_5 (z u w : I) :
    momentStage3 2 5 z u w = bEval 6 (fun k => momentStage2 2 5 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_2_6 (z u w : I) :
    momentStage3 2 6 z u w = bEval 6 (fun k => momentStage2 2 6 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_0 (z u w : I) :
    momentStage3 3 0 z u w = bEval 6 (fun k => momentStage2 3 0 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_1 (z u w : I) :
    momentStage3 3 1 z u w = bEval 6 (fun k => momentStage2 3 1 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_2 (z u w : I) :
    momentStage3 3 2 z u w = bEval 6 (fun k => momentStage2 3 2 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_3 (z u w : I) :
    momentStage3 3 3 z u w = bEval 6 (fun k => momentStage2 3 3 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_4 (z u w : I) :
    momentStage3 3 4 z u w = bEval 6 (fun k => momentStage2 3 4 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_5 (z u w : I) :
    momentStage3 3 5 z u w = bEval 6 (fun k => momentStage2 3 5 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_row_3_6 (z u w : I) :
    momentStage3 3 6 z u w = bEval 6 (fun k => momentStage2 3 6 k u w) z := by
  simp only [momentStage3, bEval, momentStage2, momentStage2Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage3_eq (i : Fin 4) (j : Fin 7) (z u w : I) :
    momentStage3 i j z u w = bEval 6 (fun k => momentStage2 i j k u w) z := by
  fin_cases i <;> fin_cases j
  · exact momentStage3_row_0_0 z u w
  · exact momentStage3_row_0_1 z u w
  · exact momentStage3_row_0_2 z u w
  · exact momentStage3_row_0_3 z u w
  · exact momentStage3_row_0_4 z u w
  · exact momentStage3_row_0_5 z u w
  · exact momentStage3_row_0_6 z u w
  · exact momentStage3_row_1_0 z u w
  · exact momentStage3_row_1_1 z u w
  · exact momentStage3_row_1_2 z u w
  · exact momentStage3_row_1_3 z u w
  · exact momentStage3_row_1_4 z u w
  · exact momentStage3_row_1_5 z u w
  · exact momentStage3_row_1_6 z u w
  · exact momentStage3_row_2_0 z u w
  · exact momentStage3_row_2_1 z u w
  · exact momentStage3_row_2_2 z u w
  · exact momentStage3_row_2_3 z u w
  · exact momentStage3_row_2_4 z u w
  · exact momentStage3_row_2_5 z u w
  · exact momentStage3_row_2_6 z u w
  · exact momentStage3_row_3_0 z u w
  · exact momentStage3_row_3_1 z u w
  · exact momentStage3_row_3_2 z u w
  · exact momentStage3_row_3_3 z u w
  · exact momentStage3_row_3_4 z u w
  · exact momentStage3_row_3_5 z u w
  · exact momentStage3_row_3_6 z u w
theorem momentStage3_one_le (i : Fin 4) (j : Fin 7) (z u w : I) :
    1 ≤ momentStage3 i j z u w := by
  rw [momentStage3_eq]
  apply bEval_one_le
  intro k
  exact momentStage2_one_le i j k u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentFourth
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage4_row_0 (y z u w : I) :
    momentStage4 0 y z u w = bEval 6 (fun j => momentStage3 0 j z u w) y := by
  simp only [momentStage4, bEval, momentStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage4_row_1 (y z u w : I) :
    momentStage4 1 y z u w = bEval 6 (fun j => momentStage3 1 j z u w) y := by
  simp only [momentStage4, bEval, momentStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage4_row_2 (y z u w : I) :
    momentStage4 2 y z u w = bEval 6 (fun j => momentStage3 2 j z u w) y := by
  simp only [momentStage4, bEval, momentStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage4_row_3 (y z u w : I) :
    momentStage4 3 y z u w = bEval 6 (fun j => momentStage3 3 j z u w) y := by
  simp only [momentStage4, bEval, momentStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage4_eq (i : Fin 4) (y z u w : I) :
    momentStage4 i y z u w = bEval 6 (fun j => momentStage3 i j z u w) y := by
  fin_cases i
  · exact momentStage4_row_0 y z u w
  · exact momentStage4_row_1 y z u w
  · exact momentStage4_row_2 y z u w
  · exact momentStage4_row_3 y z u w
theorem momentStage4_one_le (i : Fin 4) (y z u w : I) :
    1 ≤ momentStage4 i y z u w := by
  rw [momentStage4_eq]
  apply bEval_one_le
  intro j
  exact momentStage3_one_le i j z u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentFifth
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage5_eq (x y z u w : I) :
    momentStage5 x y z u w = bEval 3 (fun i => momentStage4 i y z u w) x := by
  simp only [momentStage5, bEval, momentStage4, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
theorem momentStage5_one_le (x y z u w : I) :
    1 ≤ momentStage5 x y z u w := by
  rw [momentStage5_eq]
  apply bEval_one_le
  intro i
  exact momentStage4_one_le i y z u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentIdentitySlices0
section
noncomputable section
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private theorem moment_slice_0_0 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0) =
      momentStage5 0 y z u 0 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_0_1 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1) =
      momentStage5 0 y z u 1 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_0_2 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2) =
      momentStage5 0 y z u 2 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_0_3 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3) =
      momentStage5 0 y z u 3 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_0_4 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4) =
      momentStage5 0 y z u 4 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
theorem moment_chart_slices_0 (k : Fin 5) (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) (k.val : ℝ)) =
      momentStage5 0 y z u (k.val : ℝ) := by
  fin_cases k
  · simpa using moment_slice_0_0 y z u
  · simpa using moment_slice_0_1 y z u
  · simpa using moment_slice_0_2 y z u
  · simpa using moment_slice_0_3 y z u
  · simpa using moment_slice_0_4 y z u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentIdentitySlices1
section
noncomputable section
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private theorem moment_slice_1_0 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0) =
      momentStage5 1 y z u 0 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_1_1 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1) =
      momentStage5 1 y z u 1 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_1_2 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2) =
      momentStage5 1 y z u 2 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_1_3 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3) =
      momentStage5 1 y z u 3 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_1_4 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4) =
      momentStage5 1 y z u 4 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
theorem moment_chart_slices_1 (k : Fin 5) (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) (k.val : ℝ)) =
      momentStage5 1 y z u (k.val : ℝ) := by
  fin_cases k
  · simpa using moment_slice_1_0 y z u
  · simpa using moment_slice_1_1 y z u
  · simpa using moment_slice_1_2 y z u
  · simpa using moment_slice_1_3 y z u
  · simpa using moment_slice_1_4 y z u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentIdentitySlices2
section
noncomputable section
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private theorem moment_slice_2_0 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0) =
      momentStage5 2 y z u 0 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_2_1 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1) =
      momentStage5 2 y z u 1 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_2_2 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2) =
      momentStage5 2 y z u 2 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_2_3 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3) =
      momentStage5 2 y z u 3 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_2_4 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4) =
      momentStage5 2 y z u 4 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
theorem moment_chart_slices_2 (k : Fin 5) (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) (k.val : ℝ)) =
      momentStage5 2 y z u (k.val : ℝ) := by
  fin_cases k
  · simpa using moment_slice_2_0 y z u
  · simpa using moment_slice_2_1 y z u
  · simpa using moment_slice_2_2 y z u
  · simpa using moment_slice_2_3 y z u
  · simpa using moment_slice_2_4 y z u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentIdentitySlices3
section
noncomputable section
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private theorem moment_slice_3_0 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0) =
      momentStage5 3 y z u 0 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_3_1 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1) =
      momentStage5 3 y z u 1 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_3_2 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2) =
      momentStage5 3 y z u 2 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_3_3 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3) =
      momentStage5 3 y z u 3 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
private theorem moment_slice_3_4 (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4) =
      momentStage5 3 y z u 4 := by
  norm_num [momentStage5, clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0,
    baseCredit, baseDifference, edgeMoment, hardDelta, hardA, hardE, hardL, hardJ]
  ring
theorem moment_chart_slices_3 (k : Fin 5) (y z u : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) (k.val : ℝ)) =
      momentStage5 3 y z u (k.val : ℝ) := by
  fin_cases k
  · simpa using moment_slice_3_0 y z u
  · simpa using moment_slice_3_1 y z u
  · simpa using moment_slice_3_2 y z u
  · simpa using moment_slice_3_3 y z u
  · simpa using moment_slice_3_4 y z u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentIdentity
section
noncomputable section
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private def cubicInterpolation (a b c d x : ℝ) : ℝ :=
  a + x * (b - a) + x * (x - 1) / 2 * (c - 2 * b + a) +
    x * (x - 1) * (x - 2) / 6 * (d - 3 * c + 3 * b - a)
private def quarticInterpolation (a b c d e x : ℝ) : ℝ :=
  cubicInterpolation a b c d x +
    x * (x - 1) * (x - 2) * (x - 3) / 24 * (e - 4 * d + 6 * c - 4 * b + a)
private theorem cubic_horner_interpolation (a b c d x : ℝ) :
    a + x * (b + x * (c + x * d)) =
      cubicInterpolation (a + 0 * (b + 0 * (c + 0 * d)))
        (a + 1 * (b + 1 * (c + 1 * d)))
        (a + 2 * (b + 2 * (c + 2 * d)))
        (a + 3 * (b + 3 * (c + 3 * d))) x := by
  unfold cubicInterpolation
  ring
private def QuarticInterpolates (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = quarticInterpolation (f 0) (f 1) (f 2) (f 3) (f 4) x
private theorem quartic_horner (a b c d e : ℝ) :
    QuarticInterpolates (fun x => a + x * (b + x * (c + x * (d + x * e)))) := by
  intro x
  unfold quarticInterpolation cubicInterpolation
  ring
private theorem quartic_horner_three (a b c d : ℝ) :
    QuarticInterpolates (fun x => a + x * (b + x * (c + x * d))) := by
  simpa only [mul_zero, add_zero] using quartic_horner a b c d 0
private theorem quartic_horner_two (a b c : ℝ) :
    QuarticInterpolates (fun x => a + x * (b + x * c)) := by
  simpa only [mul_zero, add_zero] using quartic_horner a b c 0 0
private theorem quartic_horner_one (a b : ℝ) :
    QuarticInterpolates (fun x => a + x * b) := by
  simpa only [mul_zero, add_zero] using quartic_horner a b 0 0 0
private theorem quartic_const (a : ℝ) : QuarticInterpolates (fun _ => a) := by
  simpa only [mul_zero, add_zero] using quartic_horner a 0 0 0 0
private theorem quartic_add {f g : ℝ → ℝ}
    (hf : QuarticInterpolates f) (hg : QuarticInterpolates g) :
    QuarticInterpolates (fun x => f x + g x) := by
  intro x
  dsimp only
  rw [hf x, hg x]
  unfold quarticInterpolation cubicInterpolation
  ring
private theorem quartic_const_mul (a : ℝ) {f : ℝ → ℝ}
    (hf : QuarticInterpolates f) : QuarticInterpolates (fun x => a * f x) := by
  intro x
  dsimp only
  rw [hf x]
  unfold quarticInterpolation cubicInterpolation
  ring
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private theorem momentStage5_quartic (x y z u : ℝ) :
    QuarticInterpolates (momentStage5 x y z u) := by
  exact (quartic_add (quartic_add (quartic_add (quartic_add (quartic_horner 1978542000000000000000 486994500000000000000 (-274392000000000000000) 66825000000000000000 4950000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 1422960750000000000000 (-339221250000000000000) 407805750000000000000 (-68062500000000000000) (-8662500000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 261063000000000000000 165424500000000000000 (-132222375000000000000) 5568750000000000000 4950000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 51618937500000000000 (-867937500000000000) (-32426437500000000000) 10209375000000000000 (-618750000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 15348937500000000000 (-27125156250000000000) 13437843750000000000 (-1237500000000000000) (-309375000000000000))
      (quartic_const_mul u (quartic_horner 297000000000000000 (-915750000000000000) 1002375000000000000 (-464062500000000000) 77343750000000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 5894903520000000000000 122503590000000000000 (-6379560000000000000) 95782500000000000000 5643000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 2156028435000000000000 (-18305595000000000000) 377544915000000000000 (-124146000000000000000) (-11508750000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 133054515000000000000 361566315000000000000 (-349743487500000000000) 41877000000000000000 8910000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 94894841250000000000 (-179668293750000000000) 69052871250000000000 3675375000000000000 (-3155625000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 2719406250000000000 (-6255376875000000000) 6475899375000000000 (-2942156250000000000) 464062500000000000)
      (quartic_const_mul u (quartic_horner (-53460000000000000) 164835000000000000 (-180427500000000000) 83531250000000000 (-13921875000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 3817395410400000000000 (-771558242400000000000) 479982412800000000000 6468660000000000000 (-1176120000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-722739461400000000000) 1052362773000000000000 (-466558963200000000000) (-14260455000000000000) 2352240000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-16862620500000000000) (-305706911400000000000) 100082911500000000000 11687692500000000000 (-1764180000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 23530240800000000000 (-18014728050000000000) 9845104500000000000 (-4226681250000000000) 588060000000000000)
      (quartic_const_mul u (quartic_horner (-1114373700000000000) 2111135400000000000 (-1622310525000000000) 569683125000000000 (-73507500000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-2131832289312000000000) 128110517568000000000 388119600000000000 (-4657435200000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-958109457096000000000) 69746385852000000000 (-16475677020000000000) 6986152800000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 179278911900000000000 (-87319794474000000000) 16184587320000000000 (-3493076400000000000))
      (quartic_const_mul u (quartic_horner_three (-9175147344000000000) 10209486078000000000 (-4021889355000000000) 582179400000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-1410499903380480000000) 276706298119680000000 (-17439300362880000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 579028489839360000000 (-191086027624800000000) 17439300362880000000)
      (quartic_const_mul u (quartic_horner_two (-37926892064160000000) 26366439282480000000 (-4359825090720000000))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_one 629570628874598400000 (-52829399252044800000))
      (quartic_const_mul u (quartic_horner_one (-71697041842060800000) 26414699626022400000)))
      (quartic_const_mul z (quartic_const (-46489871341799424000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner 2208222000000000000000 1917574875000000000000 (-830056500000000000000) 272081250000000000000 29137500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 3452984437500000000000 (-1144254937500000000000) 1359786937500000000000 (-223987500000000000000) (-49134375000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 786018937500000000000 522240187500000000000 (-337773093750000000000) (-44718750000000000000) 25425000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 174632765625000000000 119017828125000000000 (-237423234375000000000) 62957812500000000000 (-857812500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 89296453125000000000 (-153357398437500000000) 70252242187500000000 (-2450390625000000000) (-2749218750000000000))
      (quartic_const_mul u (quartic_horner 2193750000000000000 (-6764062500000000000) 7403906250000000000 (-3427734375000000000) 571289062500000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 3801392100000000000000 843725025000000000000 (-96293340000000000000) 394787250000000000000 33115500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 3131341537500000000000 (-814895977500000000000) 1660836622500000000000 (-476944875000000000000) (-67901625000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-148641075000000000000) 1844015827500000000000 (-1452541983750000000000) 118224562500000000000 53014500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 421310649375000000000 (-753946936875000000000) 249648361875000000000 44596406250000000000 (-19063687500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 15848476875000000000 (-37373830312500000000) 39431483437500000000 (-18163406250000000000) 2905031250000000000)
      (quartic_const_mul u (quartic_horner (-400950000000000000) 1236262500000000000 (-1353206250000000000) 626484375000000000 (-104414062500000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-1014266286000000000000) (-2131043191200000000000) 1348015818600000000000 31167180000000000000 (-7056720000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-3009109880700000000000) 3055179971250000000000 (-1285119371250000000000) (-74095560000000000000) 14113440000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 78277156650000000000 (-875224154475000000000) 235172054700000000000 64392570000000000000 (-10585080000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 100962061200000000000 (-85136141475000000000) 54659564437500000000 (-24404490000000000000) 3528360000000000000)
      (quartic_const_mul u (quartic_horner (-6686242200000000000) 12666812400000000000 (-9733863150000000000) 3418098750000000000 (-441045000000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-2249256580560000000000) 452340456480000000000 (-1575765576000000000) (-20958458400000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-811812948804000000000) 145024122870000000000 (-70818242814000000000) 31437687600000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 508956109398000000000 (-277482550257000000000) 72000066996000000000 (-15718843800000000000))
      (quartic_const_mul u (quartic_horner_three (-41288163048000000000) 45942687351000000000 (-18098502097500000000) 2619807300000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 815712515798400000000 369049886821440000000 (-52317901088640000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 808876487659680000000 (-342723579105600000000) 52317901088640000000)
      (quartic_const_mul u (quartic_horner_two (-113780676192480000000) 79099317847440000000 (-13079475272160000000))))))
      (quartic_const_mul z (quartic_add (quartic_horner_one (-28429953207321600000) (-79244098878067200000))
      (quartic_const_mul u (quartic_horner_one (-107545562763091200000) 39622049439033600000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner (-951220125000000000000) 1394912812500000000000 (-592926750000000000000) 324618750000000000000 63450000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 1346289750000000000000 (-615458812500000000000) 1192389468750000000000 (-105461718750000000000) (-100110937500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 540401765625000000000 330923250000000000000 80227687500000000000 (-248368359375000000000) 41596875000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 100668726562500000000 514591312500000000000 (-591259851562500000000) 124971679687500000000 8458593750000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 190646648437500000000 (-310628355468750000000) 120183960937500000000 12592089843750000000 (-9428906250000000000))
      (quartic_const_mul u (quartic_horner 6429375000000000000 (-19823906250000000000) 21699140625000000000 (-10045898437500000000) 1674316406250000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-2269120095000000000000) 694642905000000000000 (-188356657500000000000) 486634500000000000000 71725500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-708694346250000000000) (-1651322784375000000000) 2224795629375000000000 (-477910125000000000000) (-148462875000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-1235635644375000000000) 2898594610312500000000 (-1784957377500000000000) (-28122187500000000000) 117612000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 615283205625000000000 (-971138117812500000000) 194300509218750000000 150755343750000000000 (-43380562500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 33904220625000000000 (-83497002187500000000) 90881164687500000000 (-42781921875000000000) 6988781250000000000)
      (quartic_const_mul u (quartic_horner (-1202850000000000000) 3708787500000000000 (-4059618750000000000) 1879453125000000000 (-313242187500000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-1006870451400000000000) (-1194679173600000000000) 801438551100000000000 52925400000000000000 (-15877620000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-2524841980650000000000) 2055464494875000000000 (-699621107625000000000) (-140913877500000000000) 31755240000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 342718672725000000000 (-563236149712500000000) 10937425950000000000 131982716250000000000 (-23816430000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 136671024600000000000 (-139913807962500000000) 113059129218750000000 (-52760008125000000000) 7938810000000000000)
      (quartic_const_mul u (quartic_horner (-15044044950000000000) 28500327900000000000 (-21901192087500000000) 7690722187500000000 (-992351250000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 451903175064000000000 368648933400000000000 (-7347104028000000000) (-31437687600000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 930658404654000000000 26097485337000000000 (-101243908557000000000) 47156531400000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 316735672869000000000 (-243039038071500000000) 106754236578000000000 (-23578265700000000000))
      (quartic_const_mul u (quartic_horner_three (-61932244572000000000) 68914031026500000000 (-27147753146250000000) 3929710950000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two 19843778908800000000 (-69014340537120000000) (-39238425816480000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two (-89499370649040000000) (-84141806502600000000) 39238425816480000000)
      (quartic_const_mul u (quartic_horner_two (-85335507144360000000) 59324488385580000000 (-9809606454120000000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner (-41360062500000000000) (-602688937500000000000) 116320218750000000000 43031250000000000000 59231250000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-981758109375000000000) 495777304687500000000 (-68257054687500000000) 253040625000000000000 (-79860937500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-167860476562500000000) (-255475441406250000000) 671224218750000000000 (-328303125000000000000) 11643750000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-162840585937500000000) 681743566406250000000 (-553122474609375000000) 59104687500000000000 28286718750000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 170762976562500000000 (-244176714843750000000) 47482769531250000000 47155078125000000000 (-15598828125000000000))
      (quartic_const_mul u (quartic_horner 9264375000000000000 (-28565156250000000000) 31267265625000000000 (-14475585937500000000) 2412597656250000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-93812647500000000000) (-476115502500000000000) (-5819343750000000000) 92886750000000000000 66156750000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-870485653125000000000) (-448336628437500000000) 575291134687500000000 98232750000000000000 (-139831312500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-908877822187500000000) 1139212413281250000000 (-287550202500000000000) (-309232687500000000000) 114270750000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 283781550937500000000 (-255642796406250000000) (-165366189140625000000) 200391468750000000000 (-44355093750000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 30394515937500000000 (-82308770156250000000) 95201818593750000000 (-46610437500000000000) 7893703125000000000)
      (quartic_const_mul u (quartic_horner (-1804275000000000000) 5563181250000000000 (-6089428125000000000) 2819179687500000000 (-469863281250000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-31468070700000000000) 397092415500000000000 (-215028549450000000000) 35724645000000000000 (-15877620000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 553201028325000000000 (-255486219862500000000) 277146429862500000000 (-115112745000000000000) 31755240000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 272139834037500000000 91011289668750000000 (-203479786125000000000) 119082150000000000000 (-23816430000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 46177411500000000000 (-88271297606250000000) 103134238453125000000 (-50609913750000000000) 7938810000000000000)
      (quartic_const_mul u (quartic_horner (-15044044950000000000) 28500327900000000000 (-21901192087500000000) 7690722187500000000 (-992351250000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_three 26794483452000000000 (-32419630188000000000) (-6165279846000000000) (-15718843800000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-11052675909000000000) (-51763996201500000000) (-48130226446500000000) 23578265700000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-64981409179500000000) (-34927125378750000000) 52754186331000000000 (-11789132850000000000))
      (quartic_const_mul u (quartic_horner_three (-30966122286000000000) 34457015513250000000 (-13573876573125000000) 1964855475000000000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner 3427031250000000000 (-34274812500000000000) 91000968750000000000 (-80493750000000000000) 17465625000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-49135148437500000000) (-33368625000000000000) (-220167808593750000000) 171333984375000000000 (-8353125000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-147766500000000000000) (-139420300781250000000) 263433199218750000000 (-56525976562500000000) (-26957812500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-117767671875000000000) 203624033203125000000 (-57694702148437500000) (-71594824218750000000) 31134375000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 42898992187500000000 (-21308062500000000000) (-58234095703125000000) 53476611328125000000 (-12197460937500000000))
      (quartic_const_mul u (quartic_horner 6378750000000000000 (-19667812500000000000) 21528281250000000000 (-9966796875000000000) 1661132812500000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 9047362500000000000 (-47205180000000000000) 115471929375000000000 (-100989281250000000000) 18543937500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-54389702812500000000) 373400976093750000000 (-426808351406250000000) 224281406250000000000 (-42726234375000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 239310209531250000000 (-405810056953125000000) 429376937343750000000 (-201853265625000000000) 39092625000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-16148887734375000000) 157823943750000000000 (-185274922851562500000) 92594390625000000000 (-17729507812500000000))
      (quartic_const_mul u (quartic_add (quartic_horner 7449525703125000000 (-29529027773437500000) 40561417617187500000 (-21785994140625000000) 3978175781250000000)
      (quartic_const_mul u (quartic_horner (-1353206250000000000) 4172385937500000000 (-4567071093750000000) 2114384765625000000 (-352397460937500000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner 5971259250000000000 (-2590404300000000000) (-6137141175000000000) 6946458750000000000 (-5954107500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 13818674925000000000 (-24378578606250000000) 14544010181250000000 (-33491854687500000000) 11908215000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-13354842600000000000) (-2442011034375000000) (-42792942431250000000) 39818093906250000000 (-8931161250000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-16618575600000000000) (-13735795218750000000) 34953505382812500000 (-18172432265625000000) 2977053750000000000)
      (quartic_const_mul u (quartic_horner (-5641516856250000000) 10687622962500000000 (-8212947032812500000) 2884020820312500000 (-372131718750000000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner 0 2860312500000000000 (-7850039062500000000) 8068359375000000000 (-2847656250000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 3855410156250000000 (-25181033203125000000) 58532150390625000000 (-49169531250000000000) 11533007812500000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-16238865234375000000) 91611237304687500000 (-131890623046875000000) 79164843750000000000 (-15946875000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 36394708007812500000 (-96098431640625000000) 110830662597656250000 (-55078417968750000000) 10180371093750000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-11203866210937500000) 36755055175781250000 (-38725633300781250000) 17768188476562500000 (-3096826171875000000))
      (quartic_const_mul u (quartic_horner 1401046875000000000 (-4319894531250000000) 4728533203125000000 (-2189135742187500000) 364855957031250000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner 0 3775612500000000000 (-10362051562500000000) 10650234375000000000 (-3758906250000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 5089141406250000000 (-17952745078125000000) 33063965859375000000 (-25748507812500000000) 5826304687500000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-3451720078125000000) 21127872304687500000 (-35548602890625000000) 17572886718750000000 (-2255343750000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1571536054687500000 (-13158677812500000000) 10451168964843750000 (-1049361328125000000) (-657808593750000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-2369050664062500000) 802056621093750000 2916441386718750000 (-2584248046875000000) 610822265625000000)
      (quartic_const_mul u (quartic_horner (-405961875000000000) 1251715781250000000 (-1370121328125000000) 634315429687500000 (-105719238281250000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_const 0)
      (quartic_const_mul u (quartic_add (quartic_horner 0 1072617187500000000 (-2943764648437500000) 3025634765625000000 (-1067871093750000000))
      (quartic_const_mul u (quartic_add (quartic_horner 963852539062500000 (-4943056640625000000) 9799497070312500000 (-7742065429687500000) 2135742187500000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-1507478027343750000) 7142277832031250000 (-11051575927734375000) 7074645996093750000 (-1601806640625000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1108806152343750000 (-4049901123046875000) 5173835449218750000 (-2780914306640625000) 533935546875000000)
      (quartic_const_mul u (quartic_horner (-256289062500000000) 790224609375000000 (-864975585937500000) 400451660156250000 (-66741943359375000))))))))))))))))))))))))
      (quartic_const_mul x (quartic_add (quartic_add (quartic_add (quartic_add (quartic_horner_three 4386592800000000000000 1160659800000000000000 (-425152800000000000000) 68310000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 3109306500000000000000 (-756429300000000000000) 489842100000000000000 (-84645000000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 450508500000000000000 98076150000000000000 (-124572600000000000000) 24502500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 18144675000000000000 34399350000000000000 (-30291975000000000000) 4826250000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 10827675000000000000 (-19825087500000000000) 11660625000000000000 (-2227500000000000000))
      (quartic_const_mul u (quartic_horner_two (-59400000000000000) 59400000000000000 (-14850000000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 11735795808000000000000 528395076000000000000 (-170772624000000000000) 70032600000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 4026363066000000000000 (-640249434000000000000) 449928270000000000000 (-109236600000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 16775748000000000000 474494031000000000000 (-332141634000000000000) 58806000000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 76999774500000000000 (-151531479000000000000) 80092435500000000000 (-11894850000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-2192305500000000000) 4170102750000000000 (-2583900000000000000) 523462500000000000)
      (quartic_const_mul u (quartic_horner_two 10692000000000000 (-10692000000000000) 2673000000000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 7479558662400000000000 (-992076037920000000000) 438509285280000000000 (-25168968000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-467192499840000000000) 1139254518600000000000 (-513217603800000000000) 37929870000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 82024961040000000000 (-384528317580000000000) 184776684840000000000 (-19141353000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-13720615920000000000) 31855210200000000000 (-19118124630000000000) 3278434500000000000)
      (quartic_const_mul u (quartic_horner_three 130549320000000000 (-197588160000000000) 110261250000000000 (-22052250000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-1180349327520000000000) 403653698870400000000 (-96244345929600000000) 1862974080000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-423464875732800000000) (-319601742055200000000) 101206843135200000000 (-2794461120000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-8107818444000000000) 62874210841200000000 (-29023583688000000000) 1397230560000000000)
      (quartic_const_mul u (quartic_horner_three 924500887200000000 (-1993382265600000000) 1240624301400000000 (-232871760000000000))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-834012510186240000000) (-43600300178688000000) 6873256570752000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 75753369825408000000 30914285032224000000 (-6873256570752000000))
      (quartic_const_mul u (quartic_horner_two 1933487648928000000 (-4557067471440000000) 1718314142688000000)))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_one 106892295998146560000 4495773761233920000)
      (quartic_const_mul u (quartic_horner_one (-121726726387200000) (-2247886880616960000))))
      (quartic_const_mul z (quartic_const (-1756760115220070400))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_three 19710000000000000000 1980853650000000000000 (-1284913800000000000000) 292207500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 4673261925000000000000 (-1485749925000000000000) 1533997575000000000000 (-335272500000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 1328414850000000000000 250626487500000000000 (-302026725000000000000) 64597500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 65743481250000000000 226498612500000000000 (-206453306250000000000) 40753125000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 62734331250000000000 (-114868040625000000000) 67510125000000000000 (-12879843750000000000))
      (quartic_const_mul u (quartic_horner_two (-438750000000000000) 438750000000000000 (-109687500000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-751747392000000000000) 741837690000000000000 (-558218628000000000000) 297326700000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 5454677943000000000000 (-1674850122000000000000) 1759149414000000000000 (-470670750000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-93186126000000000000) 1890088101000000000000 (-1401077898000000000000) 260016075000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 333253824750000000000 (-667831675500000000000) 360905341500000000000 (-55676362500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-12858689250000000000) 24545602125000000000 (-15228303750000000000) 3085087500000000000)
      (quartic_const_mul u (quartic_horner_two 80190000000000000 (-80190000000000000) 20047500000000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-1995633359280000000000) (-1918302293160000000000) 1277912009880000000000 (-110320056000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-1402283759580000000000) 2848718769930000000000 (-1605308828310000000000) 166538592000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 248995483110000000000 (-1219683043755000000000) 649521090900000000000 (-84327804000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-59342016690000000000) 139820673960000000000 (-84495474607500000000) 14583888000000000000)
      (quartic_const_mul u (quartic_horner_three 783295920000000000 (-1185528960000000000) 661567500000000000 (-132313500000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-1158940650384000000000) 678710954433600000000 (-280155594628800000000) 8383383360000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-520818467479200000000) (-679249276318800000000) 302486832054000000000 (-12575075040000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-19642344836400000000) 187887339941400000000 (-92370136082400000000) 6287537520000000000)
      (quartic_const_mul u (quartic_horner_three 4160253992400000000 (-8970220195200000000) 5582809356300000000 (-1047922920000000000))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 156797958632832000000 (-64127852673984000000) 20619769712256000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 113479433283744000000 59406331165632000000 (-20619769712256000000))
      (quartic_const_mul u (quartic_horner_two 5800462946784000000 (-13671202414320000000) 5154942428064000000)))))
      (quartic_const_mul z (quartic_add (quartic_horner_one (-2320922916449280000) 6743660641850880000)
      (quartic_const_mul u (quartic_horner_one (-182590089580800000) (-3371830320925440000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_three (-428522400000000000000) 194643000000000000000 (-964143675000000000000) 393592500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-276198187500000000000) (-397730081250000000000) 1219106193750000000000 (-372895312500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 915628387500000000000 39760621875000000000 70129968750000000000 (-31045781250000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 55746815625000000000 536751900000000000000 (-503673651562500000000) 113921015625000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 132895096875000000000 (-243336782812500000000) 142817976562500000000 (-27186679687500000000))
      (quartic_const_mul u (quartic_horner_two (-1285875000000000000) 1285875000000000000 (-321468750000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-1057689171000000000000) (-213370888500000000000) (-495406246500000000000) 393643800000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-1168876392750000000000) (-1198296210375000000000) 2133644621625000000000 (-644326650000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-353170904625000000000) 2358581636812500000000 (-1894055946750000000000) 376024275000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 460485172125000000000 (-958975726500000000000) 541766173781250000000 (-89601187500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-27825261750000000000) 53446300875000000000 (-33232072500000000000) 6732618750000000000)
      (quartic_const_mul u (quartic_horner_two 240570000000000000 (-240570000000000000) 60142500000000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-554464132200000000000) (-548054866260000000000) 872553430980000000000 (-156659184000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-939794269590000000000) 1595870318295000000000 (-1337276813895000000000) 237370419000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 189855023985000000000 (-1048547072182500000000) 688815848160000000000 (-121066852500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-81810760185000000000) 199147695120000000000 (-122134953228750000000) 21368630250000000000)
      (quartic_const_mul u (quartic_horner_three 1762415820000000000 (-2667440160000000000) 1488526875000000000 (-297705375000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 122616296510400000000 97463817712800000000 (-190817448861600000000) 12575075040000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 160703637217200000000 (-273432780977400000000) 224314304999400000000 (-18862612560000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-4199260012200000000) 139261096646100000000 (-81201218353200000000) 9431306280000000000)
      (quartic_const_mul u (quartic_horner_three 6240380988600000000 (-13455330292800000000) 8374214034450000000 (-1571884380000000000))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two (-3723526293696000000) 1908896391072000000 15464827284192000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-225932181552000000) 19552355425944000000 (-15464827284192000000))
      (quartic_const_mul u (quartic_horner_two 4350347210088000000 (-10253401810740000000) 3866206821048000000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_three 7131037500000000000 (-247629993750000000000) 39074231250000000000 131827500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-433166990625000000000) 184988517187500000000 (-71635007812500000000) (-8302500000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-139619742187500000000) (-230143253906250000000) 535006771875000000000 (-185287500000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-24701920312500000000) 519733125000000000000 (-502670506640625000000) 125600625000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 116716190625000000000 (-213683189062500000000) 125022234375000000000 (-23679843750000000000))
      (quartic_const_mul u (quartic_horner_two (-1852875000000000000) 1852875000000000000 (-463218750000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 21716788500000000000 (-209747414250000000000) (-26445548250000000000) 121086900000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-436817316375000000000) (-91144232437500000000) 607455677812500000000 (-232150050000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-206920661062500000000) 729062170031250000000 (-710853499125000000000) 166594725000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 171999029812500000000 (-413850566250000000000) 268845369890625000000 (-53025637500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-25611683625000000000) 49883693062500000000 (-31168850625000000000) 6314962500000000000)
      (quartic_const_mul u (quartic_horner_two 360855000000000000 (-360855000000000000) 90213750000000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 20056962420000000000 140533696710000000000 (-88370422470000000000) (-65098242000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 165805134165000000000 (-175896905332500000000) (-104433501892500000000) 100029006000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-3817464997500000000) (-103912958531250000000) 176665426245000000000 (-52396146000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-30101982817500000000) 83698873830000000000 (-54155088590625000000) 9923512500000000000)
      (quartic_const_mul u (quartic_horner_three 1762415820000000000 (-2667440160000000000) 1488526875000000000 (-297705375000000000))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_three 5037016168800000000 (-18572687218800000000) 19299247110000000000 6287537520000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-16296947944200000000) 39505820814900000000 (-2550819041100000000) (-9431306280000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 10532498615100000000 (-1654408309950000000) (-11923616291400000000) 4715653140000000000)
      (quartic_const_mul u (quartic_horner_three 3120190494300000000 (-6727665146400000000) 4187107017225000000 (-785942190000000000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_three 2976750000000000000 1700746875000000000 40536450000000000000 (-45562500000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 5322839062500000000 (-18529762500000000000) (-134820260156250000000) 109008281250000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-68874679687500000000) (-59491905468750000000) 209496438281250000000 (-95168671875000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-22759417968750000000) 124775943750000000000 (-129925218164062500000) 36193710937500000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 26196159375000000000 (-47856571875000000000) 27545378906250000000 (-5083066406250000000))
      (quartic_const_mul u (quartic_horner_two (-1275750000000000000) 1275750000000000000 (-318937500000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 7858620000000000000 (-3786304500000000000) 51386086125000000000 (-52624687500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 3767927625000000000 138206880281250000000 (-220026407906250000000) 63751050000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 80492800781250000000 (-227680334578125000000) 145100630812500000000 (-16689543750000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-42407980312500000000) 51447398062500000000 (-5503226695312500000) (-4811400000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-7114105968750000000) 14698451109375000000 (-9367194375000000000) 1898247656250000000)
      (quartic_const_mul u (quartic_horner_two 270641250000000000 (-270641250000000000) 67660312500000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_three 5186689200000000000 (-7961303295000000000) (-2801076795000000000) 9923512500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-4300850317500000000) (-7603726061250000000) 32469402116250000000 (-13992152625000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-7791611231250000000) 33605809689375000000 (-28135804207500000000) 6102960187500000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 8102547956250000000 (-11906230297500000000) 5184291017812500000 (-570601968750000000))
      (quartic_const_mul u (quartic_horner_three 660905932500000000 (-1000290060000000000) 558197578125000000 (-111639515625000000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_three 0 2327484375000000000 (-4725210937500000000) 2847656250000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 3348843750000000000 (-8301962109375000000) 26126201953125000000 (-21072656250000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-2414907421875000000) 36371262304687500000 (-66839428125000000000) 27337500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 13626604687500000000 (-53645857031250000000) 49327172753906250000 (-12956835937500000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-9788818359375000000) 18061971679687500000 (-10784074218750000000) 2100146484375000000)
      (quartic_const_mul u (quartic_horner_two (-280209375000000000) 280209375000000000 (-70052343750000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_three 0 3072279375000000000 (-6237278437500000000) 3758906250000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 4420473750000000000 (-14830263421875000000) 15184602984375000000 (-3383015625000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-6495515296875000000) 12920676398437500000 (-4611175593750000000) (-563835937500000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 1147218187500000000 1997482781250000000 (-3577445050781250000) 1221644531250000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 1494165234375000000 (-2404760273437500000) 1392674765625000000 (-281917968750000000))
      (quartic_const_mul u (quartic_horner_two 81192375000000000 (-81192375000000000) 20298093750000000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_const 0)
      (quartic_const_mul u (quartic_add (quartic_horner_three 0 872806640625000000 (-1771954101562500000) 1067871093750000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 837210937500000000 (-3561706054687500000) 4433088867187500000 (-1601806640625000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-1378265625000000000) 3721886718750000000 (-3052865478515625000) 800903320312500000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 565971679687500000 (-977102050781250000) 614025878906250000 (-133483886718750000))
      (quartic_const_mul u (quartic_horner_two 51257812500000000 (-51257812500000000) 12814453125000000)))))))))))))))))))))))
      (quartic_const_mul x (quartic_add (quartic_add (quartic_add (quartic_add (quartic_horner (-149422320000000000000) (-354311820000000000000) (-76729680000000000000) 16929000000000000000 (-1782000000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-41369130000000000000) 45415890000000000000 87487290000000000000 (-26284500000000000000) 3118500000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 20868840000000000000 63022860000000000000 (-26631585000000000000) 12696750000000000000 (-1782000000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 2083927500000000000 3833527500000000000 (-1955542500000000000) (-779625000000000000) 222750000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-7492500000000000) (-1650476250000000000) 2163611250000000000 (-891000000000000000) 111375000000000000)
      (quartic_const_mul u (quartic_horner 0 222750000000000000 (-334125000000000000) 167062500000000000 (-27843750000000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-360713865600000000000) (-579152494800000000000) 5944752000000000000 7537860000000000000 (-2031480000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 52708887000000000000 296601960600000000000 31856279400000000000 (-20849400000000000000) 4143150000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 45459711000000000000 23727151800000000000 (-49236927300000000000) 20207880000000000000 (-3207600000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-2485221750000000000) (-18938873250000000000) 22612911750000000000 (-8460045000000000000) 1136025000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 92084850000000000 2739624525000000000 (-3471090975000000000) 1373253750000000000 (-167062500000000000))
      (quartic_const_mul u (quartic_horner 0 (-40095000000000000) 60142500000000000 (-30071250000000000) 5011875000000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-83622132000000000000) 54994430304000000000 94650374016000000000 (-17430098400000000000) 423403200000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 184536756360000000000 94882540104000000000 (-139961573136000000000) 27891685800000000000 (-846806400000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-8785969236000000000) (-89611875936000000000) 71168079708000000000 (-15692381100000000000) 635104800000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-479151288000000000) 15053571522000000000 (-13522086864000000000) 3488665950000000000 (-211701600000000000))
      (quartic_const_mul u (quartic_horner (-28579716000000000) (-421286184000000000) 548571771000000000 (-218317275000000000) 26462700000000000)))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three 265768156304640000000 202330162932480000000 (-56893365429120000000) 2794461120000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 29003711964480000000 (-177147876549600000000) 63512046591840000000 (-4191691680000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-9305089786080000000) 41824000967760000000 (-20842022520000000000) 2095845840000000000)
      (quartic_const_mul u (quartic_horner_three 8383383360000000 (-1916301713040000000) 1654670290680000000 (-349307640000000000))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 89817110193254400000 (-80049462572851200000) 6602752734336000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-34004791363276800000) 48363012043948800000 (-6602752734336000000))
      (quartic_const_mul u (quartic_horner_two 1082630127110400000 (-4169140378761600000) 1650688183584000000)))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_one (-38686376668870656000) 6670624606018560000)
      (quartic_const_mul u (quartic_horner_one 3198978369455616000 (-3335312303009280000))))
      (quartic_const_mul z (quartic_const 2442325038232780800)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner 302813640000000000000 (-367703145000000000000) (-281274120000000000000) 77375250000000000000 (-10489500000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 134813767500000000000 (-234492772500000000000) 319949392500000000000 (-120528000000000000000) 17688375000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 76678447500000000000 181558867500000000000 (-87853511250000000000) 54857250000000000000 (-9153000000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 5336938125000000000 29021844375000000000 (-21343348125000000000) 1787062500000000000 308812500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 99275625000000000 (-10898220937500000000) 15156947812500000000 (-6845765625000000000) 989718750000000000)
      (quartic_const_mul u (quartic_horner 0 1645312500000000000 (-2467968750000000000) 1233984375000000000 (-205664062500000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 766178028000000000000 (-801745500600000000000) (-39273854400000000000) 36272610000000000000 (-11921580000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 275713267500000000000 312886143900000000000 217310355900000000000 (-110702295000000000000) 24444585000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 104096777400000000000 173646900900000000000 (-264318669450000000000) 113448802500000000000 (-19085220000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-9686216925000000000) (-96418384425000000000) 122777104725000000000 (-49460523750000000000) 6862927500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 500318775000000000 16397217787500000000 (-20920201087500000000) 8389878750000000000 (-1045811250000000000))
      (quartic_const_mul u (quartic_horner 0 (-300712500000000000) 451068750000000000 (-225534375000000000) 37589062500000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 431841625776000000000 (-97482941424000000000) 298202168088000000000 (-77412218400000000000) 2540419200000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 190152846972000000000 437573623014000000000 (-500175903150000000000) 126597556800000000000 (-5080838400000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-22948629858000000000) (-321658793577000000000) 289689999588000000000 (-73778007600000000000) 3810628800000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-2398931964000000000) 68676792921000000000 (-63659156269500000000) 17535949200000000000 (-1270209600000000000))
      (quartic_const_mul u (quartic_horner (-171478296000000000) (-2527717104000000000) 3291430626000000000 (-1309903650000000000) 158776200000000000)))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-78846651987840000000) 325944082062720000000 (-169857593231040000000) 12575075040000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 40251883716000000000 (-390162428702640000000) 199641658463280000000 (-18862612560000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-27754354972080000000) 130841909253000000000 (-72248463540000000000) 9431306280000000000)
      (quartic_const_mul u (quartic_horner_three 37725225120000000 (-8623357708680000000) 7446016308060000000 (-1571884380000000000))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-13385021651020800000) (-119977058390745600000) 19808258203008000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-49711842537350400000) 85003371467942400000 (-19808258203008000000))
      (quartic_const_mul u (quartic_horner_two 3247890381331200000 (-12507421136284800000) 4952064550752000000)))))
      (quartic_const_mul z (quartic_add (quartic_horner_one 366803202180096000 10005936909027840000)
      (quartic_const_mul u (quartic_horner_one 4798467554183424000 (-5002968454513920000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner 57281175000000000000 280913872500000000000 (-324879660000000000000) 119292750000000000000 (-22842000000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 335534400000000000000 (-497877840000000000000) 353184603750000000000 (-185770968750000000000) 36039937500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 94369100625000000000 92398016250000000000 (-57319548750000000000) 70785140625000000000 (-14974875000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-4455480937500000000) 80095736250000000000 (-74061261562500000000) 23362804687500000000 (-3045093750000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 744364687500000000 (-28113821718750000000) 41983515000000000000 (-20845160156250000000) 3394406250000000000)
      (quartic_const_mul u (quartic_horner 0 4822031250000000000 (-7233046875000000000) 3616523437500000000 (-602753906250000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 134271739800000000000 142160832000000000000 (-157397199300000000000) 60997860000000000000 (-25821180000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 332602592850000000000 (-384781891725000000000) 447045951825000000000 (-214548345000000000000) 53446635000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 1193427675000000000 371791947037500000000 (-497033390700000000000) 235738552500000000000 (-42340320000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-10066050225000000000) (-177345564412500000000) 245860351481250000000 (-108032636250000000000) 15617002500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 930003525000000000 36741754912500000000 (-47421659587500000000) 19441063125000000000 (-2515961250000000000))
      (quartic_const_mul u (quartic_horner 0 (-902137500000000000) 1353206250000000000 (-676603125000000000) 112767187500000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner 55161674568000000000 (-275935393800000000000) 254671732260000000000 (-113048654400000000000) 5715943200000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-149233926798000000000) 477843060321000000000 (-551852351919000000000) 193151247300000000000 (-11431886400000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-8914489749000000000) (-358832932969500000000) 390471428358000000000 (-120153889350000000000) 8573914800000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-4326651450000000000) 105822352597500000000 (-103918030548750000000) 31814781075000000000 (-2857971600000000000))
      (quartic_const_mul u (quartic_horner (-385826166000000000) (-5687363484000000000) 7405718908500000000 (-2947283212500000000) 357246450000000000)))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_three (-29258939413440000000) 34267545227520000000 (-125542563046560000000) 18862612560000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three (-3325175861040000000) (-185821068814920000000) 170218660894920000000 (-28293918840000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three (-20453708860200000000) 110213721226620000000 (-76061738610000000000) 14146959420000000000)
      (quartic_const_mul u (quartic_horner_three 56587837680000000 (-12935036563020000000) 11169024462090000000 (-2357826570000000000))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two 181975308134400000 145703202796800000 14856193652256000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 1943016761347200000 18688280103028800000 (-14856193652256000000))
      (quartic_const_mul u (quartic_horner_two 2435917785998400000 (-9380565852213600000) 3714048413064000000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner (-4321957500000000000) 50972895000000000000 (-111356268750000000000) 63605250000000000000 (-21323250000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 57646231875000000000 (-52096238437500000000) 79814944687500000000 (-96076125000000000000) 28749937500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 47134532812500000000 (-98205450468750000000) 64597601250000000000 7016625000000000000 (-4191750000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-21691420312500000000) 97722260156250000000 (-110470362890625000000) 54082687500000000000 (-10183218750000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1726742812500000000 (-34880106093750000000) 56913523593750000000 (-31183734375000000000) 5615578125000000000)
      (quartic_const_mul u (quartic_horner 0 6948281250000000000 (-10422421875000000000) 5211210937500000000 (-868535156250000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-11854487700000000000) 61139529000000000000 (-126135261450000000000) 39212910000000000000 (-23816430000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 53249434425000000000 (-281571715012500000000) 301846687312500000000 (-174653820000000000000) 50339272500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-84871124662500000000) 261763131093750000000 (-367264586700000000000) 211280602500000000000 (-41137470000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1590468412500000000 (-135593822306250000000) 212066439440625000000 (-103956311250000000000) 15967833750000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 538576087500000000 36437784693750000000 (-48124073868750000000) 20568735000000000000 (-2841733125000000000))
      (quartic_const_mul u (quartic_horner 0 (-1353206250000000000) 2029809375000000000 (-1014904687500000000) 169150781250000000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-8704111284000000000) (-7435665864000000000) 28930611402000000000 (-51919817400000000000) 5715943200000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-28386097245000000000) 50853591112500000000 (-168850946830500000000) 101457991800000000000 (-11431886400000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 9549197608500000000 (-115062267399750000000) 176775863913000000000 (-74307261600000000000) 8573914800000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-3255705981000000000) 57121921122750000000 (-64602959491125000000) 24173676450000000000 (-2857971600000000000))
      (quartic_const_mul u (quartic_horner (-385826166000000000) (-5687363484000000000) 7405718908500000000 (-2947283212500000000) 357246450000000000)))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_three (-774531473760000000) 891433097280000000 1850631876720000000 9431306280000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_three 2333025727560000000 1259778003660000000 20487417047460000000 (-14146959420000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_three 362057368860000000 12082289286870000000 (-21875390955000000000) 7073479710000000000)
      (quartic_const_mul u (quartic_horner_three 28293918840000000 (-6467518281510000000) 5584512231045000000 (-1178913285000000000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner (-521943750000000000) (-3184008750000000000) 3888303750000000000 1640250000000000000 (-6287625000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-4446824062500000000) 21301177500000000000 (-39556565156250000000) 3724734375000000000 3007125000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 11263455000000000000 (-62176852968750000000) 68147489531250000000 (-36751851562500000000) 9704812500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-15588981562500000000) 46836484453125000000 (-69128592539062500000) 47490363281250000000 (-11208375000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1640933437500000000 (-19905800625000000000) 36581163046875000000 (-22301419921875000000) 4391085937500000000)
      (quartic_const_mul u (quartic_horner 0 4784062500000000000 (-7176093750000000000) 3588046875000000000 (-598007812500000000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner (-1377931500000000000) (-2470386600000000000) 3351741525000000000 4781328750000000000 (-6675817500000000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-5304869212500000000) 56751131250000000 15307619456250000000 (-42490676250000000000) 15381444375000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-8061450581250000000) 19333382990625000000 (-68810688168750000000) 62653449375000000000 (-14073345000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 4860491315625000000 (-31956867731250000000) 61743530939062500000 (-36220820625000000000) 6382622812500000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-238389834375000000) 13322202764062500000 (-18836743767187500000) 8981906484375000000 (-1432143281250000000))
      (quartic_const_mul u (quartic_horner 0 (-1014904687500000000) 1522357031250000000 (-761178515625000000) 126863085937500000)))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner (-909434790000000000) 2286906534000000000 (-2350681641000000000) 3453382350000000000 2143478700000000000)
      (quartic_const_mul u (quartic_add (quartic_horner 745718886000000000 (-2398380657750000000) 8853162441750000000 3661776112500000000 (-4286957400000000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1408741834500000000 2842391685375000000 4018427151750000000 (-10672737693750000000) 3215218050000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-819285192000000000) 3158058618000000000 (-9482958162562500000) 6199714434375000000 (-1071739350000000000))
      (quartic_const_mul u (quartic_horner (-144684812250000000) (-2132761306500000000) 2777144590687500000 (-1105231204687500000) 133967418750000000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner 0 (-438918750000000000) 1199432812500000000 (-1196015625000000000) 1025156250000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-587186718750000000) 717438515625000000 (-2007768515625000000) 5057437500000000000 (-4151882812500000000))
      (quartic_const_mul u (quartic_add (quartic_horner (-471552890625000000) (-500323710937500000) 4985163984375000000 (-12096843750000000000) 5740875000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-641149804687500000) 2226297656250000000 (-10383764941406250000) 12054128906250000000 (-3664933593750000000))
      (quartic_const_mul u (quartic_add (quartic_horner 461918320312500000 (-3151885605468750000) 7273953457031250000 (-5136459960937500000) 1114857421875000000)
      (quartic_const_mul u (quartic_horner 0 1050785156250000000 (-1576177734375000000) 788088867187500000 (-131348144531250000))))))))))))
      (quartic_const_mul z (quartic_add (quartic_horner 0 (-579372750000000000) 1583251312500000000 (-1578740625000000000) 1353206250000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-775086468750000000) 3317635715625000000 (-5638584909375000000) 7239653437500000000 (-2097469687500000000))
      (quartic_const_mul u (quartic_add (quartic_horner 1115417840625000000 (-4078526048437500000) 9861941615625000000 (-6664540781250000000) 811923750000000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-96415945312500000) 2910521109375000000 (-4597800152343750000) 1110756796875000000 236811093750000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-264213520312500000) (-205179897656250000) (-474129639843750000) 761178515625000000 (-219896015625000000))
      (quartic_const_mul u (quartic_horner 0 (-304471406250000000) 456707109375000000 (-228353554687500000) 38058925781250000)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_const 0)
      (quartic_const_mul u (quartic_add (quartic_horner 0 (-164594531250000000) 449787304687500000 (-448505859375000000) 384433593750000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-146796679687500000) 781966406250000000 (-1444188867187500000) 1826059570312500000 (-768867187500000000))
      (quartic_const_mul u (quartic_add (quartic_horner 250949707031250000 (-996323730468750000) 2260149169921875000 (-2066330566406250000) 576650390625000000)
      (quartic_const_mul u (quartic_add (quartic_horner (-100593457031250000) 707678173828125000 (-1401901171875000000) 921038818359375000 (-192216796875000000))
      (quartic_const_mul u (quartic_horner 0 (-192216796875000000) 288325195312500000 (-144162597656250000) 24027099609375000)))))))))))))))))))))))
      (quartic_const_mul x (quartic_add (quartic_add (quartic_add (quartic_horner_two (-3335904000000000000) (-1411344000000000000) 128304000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-2245320000000000000) 609444000000000000 (-96228000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_one (-224532000000000000) 112266000000000000)
      (quartic_const_mul u (quartic_horner_two 32076000000000000 (-32076000000000000) 8019000000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-12270994560000000000) (-2963822400000000000) 315627840000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-4930722720000000000) 1837954800000000000 (-279061200000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 40415760000000000 (-104888520000000000) 42340320000000000)
      (quartic_const_mul u (quartic_horner_two 36566640000000000 (-36566640000000000) 9141660000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-15232353523200000000) (-1153350316800000000) 218476051200000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-2365130275200000000) 1088569627200000000 (-212125003200000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 293418417600000000 (-243245138400000000) 48267964800000000)
      (quartic_const_mul u (quartic_horner_two 6351048000000000 (-6351048000000000) 1587762000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-6431731713792000000) 606956955264000000 23473473408000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 598573571904000000 (-203716215648000000) (-25988488416000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 76288788576000000 (-54911161008000000) 8383383360000000)
      (quartic_const_mul u (quartic_horner_two (-2515015008000000) 2515015008000000 (-628753752000000))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 362966965954560000 239027026360320000 (-13279279242240000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 340834833884160000 (-156031531096320000) 13279279242240000)
      (quartic_const_mul u (quartic_horner_two (-23238738673920000) 18259008958080000 (-3319819810560000))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_one 502487926526361600 (-52585945799270400))
      (quartic_const_mul u (quartic_horner_one (-61350270099148800) 26292972899635200)))
      (quartic_const_mul z (quartic_const (-46275632303357952))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_two (-4881384000000000000) (-4201956000000000000) 562788000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-6673266000000000000) 1646811000000000000 (-373977000000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two (-1016955000000000000) 604705500000000000 (-48114000000000000))
      (quartic_const_mul u (quartic_horner_two 188811000000000000 (-188811000000000000) 47202750000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-14611259520000000000) (-7444198080000000000) 1254813120000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-12436506720000000000) 5344503120000000000 (-1071979920000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 367590960000000000 (-445535640000000000) 130870080000000000)
      (quartic_const_mul u (quartic_horner_two 182833200000000000 (-182833200000000000) 45708300000000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-12155905872000000000) (-1469632507200000000) 722749262400000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-3630894141600000000) 2551533534000000000 (-701473251600000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 1093968018000000000 (-865806618600000000) 159411304800000000)
      (quartic_const_mul u (quartic_horner_two 21276010800000000 (-21276010800000000) 5319002700000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-680730728832000000) 1577752748352000000 31856856768000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 1848536030880000000 (-593124372720000000) (-43174424304000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 163895144688000000 (-120511135800000000) 19281781728000000)
      (quartic_const_mul u (quartic_horner_two (-11317567536000000) 11317567536000000 (-2829391884000000))))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 1420882878919680000 219108107496960000 (-39837837726720000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 353007506522880000 (-219108107496960000) 39837837726720000)
      (quartic_const_mul u (quartic_horner_two (-69716216021760000) 54777026874240000 (-9959459431680000))))))
      (quartic_const_mul z (quartic_add (quartic_horner_one (-99329008731955200) (-78878918698905600))
      (quartic_const_mul u (quartic_horner_one (-92025405148723200) 39439459349452800)))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_two (-1663578000000000000) (-3858597000000000000) 872613000000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-6105010500000000000) 1134141750000000000 (-443414250000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two (-1667769750000000000) 1255975875000000000 (-211045500000000000))
      (quartic_const_mul u (quartic_horner_two 429198750000000000 (-429198750000000000) 107299687500000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-3692268360000000000) (-5035130100000000000) 1672923780000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-8472153690000000000) 5166361035000000000 (-1350680265000000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 975872205000000000 (-679910962500000000) 95987430000000000)
      (quartic_const_mul u (quartic_horner_two 322243515000000000 (-322243515000000000) 80560878750000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two (-1065705854400000000) 875809519200000000 657333468000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 587789492400000000 1464710445000000000 (-647330567400000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 1245281736600000000 (-931301801100000000) 154330466400000000)
      (quartic_const_mul u (quartic_horner_two 10002900600000000 (-10002900600000000) 2500725150000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 1182057053760000000 896183681184000000 (-62875375200000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 1316610356688000000 (-534231104616000000) 45899023896000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-23263888824000000) 9116929404000000 1257507504000000)
      (quartic_const_mul u (quartic_horner_two (-16976351304000000) 16976351304000000 (-4244087826000000))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two (-24345345277440000) (-209148648065280000) (-29878378295040000))
      (quartic_const_mul u (quartic_add (quartic_horner_two (-237367116455040000) 22408783721280000 29878378295040000)
      (quartic_const_mul u (quartic_horner_two (-52287162016320000) 41082770155680000 (-7469594573760000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_two 112630500000000000 (-1056867750000000000) 542922750000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-1652551875000000000) (-96911437500000000) (-79962187500000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two (-1168268062500000000) 1238593781250000000 (-327229875000000000))
      (quartic_const_mul u (quartic_horner_two 462960562500000000 (-462960562500000000) 115740140625000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 330543180000000000 (-758517210000000000) 798932970000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-1274179005000000000) 2158093327500000000 (-582961252500000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 979901752500000000 (-457473926250000000) (-16238475000000000))
      (quartic_const_mul u (quartic_horner_two 215971717500000000 (-215971717500000000) 53992929375000000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 283891845600000000 721161500400000000 42869574000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 1073168335800000000 (-5001450300000000) (-70734797100000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 312709725900000000 (-233520096150000000) 38582616600000000)
      (quartic_const_mul u (quartic_horner_two (-27865223100000000) 27865223100000000 (-6966305775000000))))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two 57845345184000000 (-157188438000000000) (-86768017776000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two (-164104729272000000) (-154359046116000000) 78279842124000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-146185247340000000) 99500281254000000 (-13203828792000000))
      (quartic_const_mul u (quartic_horner_two (-8488175652000000) 8488175652000000 (-2122043913000000))))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_two 16402500000000000 68070375000000000 88573500000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 114407437500000000 (-236196000000000000) 137165906250000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-290734312500000000) 552559218750000000 (-203596031250000000))
      (quartic_const_mul u (quartic_horner_two 225739406250000000 (-225739406250000000) 56434851562500000)))))))
      (quartic_const_mul z (quartic_add (quartic_add (quartic_horner_two 43302600000000000 82274940000000000 55210815000000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 155889360000000000 306095253750000000 (-39784263750000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 292021908750000000 (-142763259375000000) (-1623847500000000))
      (quartic_const_mul u (quartic_horner_two 15426551250000000 (-15426551250000000) 3856637812500000)))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two 28579716000000000 (-10002900600000000) (-81452190600000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 6430436100000000 (-202558737150000000) 56802185550000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-126107996850000000) 54480083625000000 4286957400000000)
      (quartic_const_mul u (quartic_horner_two (-24650005050000000) 24650005050000000 (-6162501262500000))))))))))))
      (quartic_const_mul y (quartic_add (quartic_add (quartic_add (quartic_horner_two 0 12301875000000000 (-18452812500000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 18452812500000000 (-14454703125000000) 47054671875000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two 10149046875000000 61355601562500000 (-33215062500000000))
      (quartic_const_mul u (quartic_horner_two 28601859375000000 (-28601859375000000) 7150464843750000)))))))
      (quartic_const_mul z (quartic_add (quartic_horner_two 0 16238475000000000 (-24357712500000000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 24357712500000000 (-59676395625000000) 1217885625000000)
      (quartic_const_mul u (quartic_add (quartic_horner_two (-27199445625000000) (-20501074687500000) 17050398750000000)
      (quartic_const_mul u (quartic_horner_two (-23139826875000000) 23139826875000000 (-5784956718750000))))))))))
      (quartic_const_mul y (quartic_add (quartic_const 0)
      (quartic_const_mul u (quartic_add (quartic_horner_two 0 4613203125000000 (-6919804687500000))
      (quartic_const_mul u (quartic_add (quartic_horner_two 4613203125000000 (-16146210937500000) 6919804687500000)
      (quartic_const_mul u (quartic_horner_two (-6919804687500000) 6919804687500000 (-1729951171875000))))))))))))))))))))))))))
private theorem clearedMomentEndpoint_cubic (A E L j x : ℝ) :
    clearedMomentEndpoint (hardDelta x) A E L j =
      cubicInterpolation (clearedMomentEndpoint (hardDelta 0) A E L j)
        (clearedMomentEndpoint (hardDelta 1) A E L j)
        (clearedMomentEndpoint (hardDelta 2) A E L j)
        (clearedMomentEndpoint (hardDelta 3) A E L j) x := by
  simp only [cubicInterpolation, clearedMomentEndpoint, hardDelta, gamma, en, Nmax,
    P0, baseCredit, edgeMoment]
  ring
private theorem clearedMomentEndpoint_quartic (δ A E L j t : ℝ) :
    QuarticInterpolates (fun w => clearedMomentEndpoint δ A E L (j + t * w)) := by
  intro w
  simp only [quarticInterpolation, cubicInterpolation, clearedMomentEndpoint, edgeMoment]
  ring
private theorem momentStage5_cubic (x y z u w : ℝ) :
    momentStage5 x y z u w =
      cubicInterpolation (momentStage5 0 y z u w) (momentStage5 1 y z u w)
        (momentStage5 2 y z u w) (momentStage5 3 y z u w) x := by
  unfold momentStage5
  exact cubic_horner_interpolation _ _ _ _ x
private theorem cubic_scale (t a b c d x : ℝ) :
    t * cubicInterpolation a b c d x =
      cubicInterpolation (t * a) (t * b) (t * c) (t * d) x := by
  unfold cubicInterpolation
  ring
private theorem quartic_scale (t a b c d e x : ℝ) :
    t * quarticInterpolation a b c d e x =
      quarticInterpolation (t * a) (t * b) (t * c) (t * d) (t * e) x := by
  unfold quarticInterpolation cubicInterpolation
  ring
private theorem moment_x_0 (y z u w : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
      momentStage5 0 y z u w := by
  have h := congrArg (fun t : ℝ => (230400000000000000000000000 : ℝ) * t)
    (clearedMomentEndpoint_quartic (hardDelta 0) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u) (2 * hardL (hardA y) (hardE z) u)
      (baseDifference (hardA y) (hardA y + hardE z) - hardL (hardA y) (hardE z) u) w)
  dsimp only at h
  rw [quartic_scale] at h
  change (230400000000000000000000000 : ℝ) *
    clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u)
      (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
    quarticInterpolation
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 0) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4)) w at h
  rw [moment_slice_0_0, moment_slice_0_1, moment_slice_0_2, moment_slice_0_3,
    moment_slice_0_4] at h
  exact h.trans (momentStage5_quartic 0 y z u w).symm
private theorem moment_x_1 (y z u w : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
      momentStage5 1 y z u w := by
  have h := congrArg (fun t : ℝ => (230400000000000000000000000 : ℝ) * t)
    (clearedMomentEndpoint_quartic (hardDelta 1) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u) (2 * hardL (hardA y) (hardE z) u)
      (baseDifference (hardA y) (hardA y + hardE z) - hardL (hardA y) (hardE z) u) w)
  dsimp only at h
  rw [quartic_scale] at h
  change (230400000000000000000000000 : ℝ) *
    clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u)
      (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
    quarticInterpolation
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 1) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4)) w at h
  rw [moment_slice_1_0, moment_slice_1_1, moment_slice_1_2, moment_slice_1_3,
    moment_slice_1_4] at h
  exact h.trans (momentStage5_quartic 1 y z u w).symm
private theorem moment_x_2 (y z u w : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
      momentStage5 2 y z u w := by
  have h := congrArg (fun t : ℝ => (230400000000000000000000000 : ℝ) * t)
    (clearedMomentEndpoint_quartic (hardDelta 2) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u) (2 * hardL (hardA y) (hardE z) u)
      (baseDifference (hardA y) (hardA y + hardE z) - hardL (hardA y) (hardE z) u) w)
  dsimp only at h
  rw [quartic_scale] at h
  change (230400000000000000000000000 : ℝ) *
    clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u)
      (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
    quarticInterpolation
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 2) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4)) w at h
  rw [moment_slice_2_0, moment_slice_2_1, moment_slice_2_2, moment_slice_2_3,
    moment_slice_2_4] at h
  exact h.trans (momentStage5_quartic 2 y z u w).symm
private theorem moment_x_3 (y z u w : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
      momentStage5 3 y z u w := by
  have h := congrArg (fun t : ℝ => (230400000000000000000000000 : ℝ) * t)
    (clearedMomentEndpoint_quartic (hardDelta 3) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u) (2 * hardL (hardA y) (hardE z) u)
      (baseDifference (hardA y) (hardA y + hardE z) - hardL (hardA y) (hardE z) u) w)
  dsimp only at h
  rw [quartic_scale] at h
  change (230400000000000000000000000 : ℝ) *
    clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u)
      (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
    quarticInterpolation
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 0))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 1))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 2))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 3))
      ((230400000000000000000000000 : ℝ) *
        clearedMomentEndpoint (hardDelta 3) (hardA y) (hardE z)
          (hardL (hardA y) (hardE z) u)
          (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) 4)) w at h
  rw [moment_slice_3_0, moment_slice_3_1, moment_slice_3_2, moment_slice_3_3,
    moment_slice_3_4] at h
  exact h.trans (momentStage5_quartic 3 y z u w).symm
theorem moment_chart_identity (x y z u w : ℝ) :
    (230400000000000000000000000 : ℝ) *
      clearedMomentEndpoint (hardDelta x) (hardA y) (hardE z)
        (hardL (hardA y) (hardE z) u)
        (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) =
      momentStage5 x y z u w := by
  have h := congrArg (fun t : ℝ => (230400000000000000000000000 : ℝ) * t)
    (clearedMomentEndpoint_cubic (hardA y) (hardE z) (hardL (hardA y) (hardE z) u)
      (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) x)
  rw [cubic_scale, moment_x_0, moment_x_1, moment_x_2, moment_x_3] at h
  exact h.trans (momentStage5_cubic x y z u w).symm
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
theorem moment_chart (x y z u w : I) :
    0 < clearedMomentEndpoint (hardDelta x) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u)
      (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) := by
  have hpos := momentStage5_one_le x y z u w
  have hid := moment_chart_identity x y z u w
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp (lt_of_lt_of_le (by norm_num) hpos)
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardCertificates
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private theorem interval_parameter {a b v : ℝ} (hv : v ∈ Icc a b) :
    ∃ x : I, a + (b - a) * x = v := by
  by_cases heq : a = b
  · have he : v = a := by rw [← heq] at hv; linarith only [hv.1, hv.2]
    exact ⟨0, by rw [he]; norm_num⟩
  · have hw : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hv.1.trans hv.2) heq)
    let x : I := ⟨(v - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hv.1) hw.le,
      (div_le_one hw).mpr (by linarith only [hv.2])⟩
    refine ⟨x, ?_⟩
    change a + (b - a) * ((v - a) / (b - a)) = v
    rw [mul_div_cancel₀ _ hw.ne']
    ring
private theorem positive_en {δ A E : ℝ}
    (hδ : δ ∈ Icc (1 / 4 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (1 / 20 : ℝ) (29 / 250)) : 0 < en δ A E := by
  rw [en_eq]
  apply mul_pos (by linarith only [hδ.1])
  dsimp [enFactor]
  linarith only [hA.2, hE.2]
theorem enclosure_positive_factors {δ A E L : ℝ}
    (hδ : δ ∈ Icc (1 / 4 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (1 / 20 : ℝ) (29 / 250))
    (hL : L ∈ Icc E (E + (3 * A - 1) / 2)) :
    0 < δ ∧ 0 < E ∧ 0 < en δ A E ∧ 0 < L + E ∧
      0 < 3 * A - 1 ∧ 0 < baseDifference A (A + E) - L := by
  refine ⟨by linarith only [hδ.1], by linarith only [hE.1],
    positive_en hδ hA hE, by linarith only [hE.1, hL.1],
    by linarith only [hA.1], ?_⟩
  unfold baseDifference
  linarith only [hA.1, hL.2]
theorem selector_guard_pos {δ A E : ℝ}
    (hδ : δ ∈ Icc (1 / 4 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (1 / 20 : ℝ) (29 / 250)) :
    0 < 2 * en δ A E * (2 * A * E - A ^ 2 + 123 / 1000) -
      A * (2 - 5 * A - 2 * E) * Nmax δ A E := by
  obtain ⟨x, hx⟩ := interval_parameter hδ
  obtain ⟨y, hy⟩ := interval_parameter hA
  obtain ⟨z, hz⟩ := interval_parameter hE
  have hx' : hardDelta x = δ := by dsimp [hardDelta]; nlinarith only [hx]
  have hy' : hardA y = A := by dsimp [hardA]; nlinarith only [hy]
  have hz' : hardE z = E := by dsimp [hardE]; nlinarith only [hz]
  have hp := guard_chart x y z
  rw [hx', hy', hz'] at hp
  exact hp
theorem zero_derivative_pos {δ A E L j : ℝ}
    (hδ : δ ∈ Icc (1 / 4 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (1 / 20 : ℝ) (29 / 250))
    (hL : L ∈ Icc E (E + (3 * A - 1) / 2))
    (hj : j ∈ Icc (2 * L) (baseDifference A (A + E) + L)) :
    0 < PhiZeroDerivative δ A E L j := by
  have hδ0 : 0 < δ := by linarith only [hδ.1]
  have hen := positive_en hδ hA hE
  obtain ⟨x, hx⟩ := interval_parameter hδ
  obtain ⟨y, hy⟩ := interval_parameter hA
  obtain ⟨z, hz⟩ := interval_parameter hE
  obtain ⟨u, hu⟩ := interval_parameter hL
  obtain ⟨w, hw⟩ := interval_parameter hj
  have hx' : hardDelta x = δ := by dsimp [hardDelta]; nlinarith only [hx]
  have hy' : hardA y = A := by dsimp [hardA]; nlinarith only [hy]
  have hz' : hardE z = E := by dsimp [hardE]; nlinarith only [hz]
  have hu' : hardL A E u = L := by dsimp [hardL]; nlinarith only [hu]
  have hw' : hardJ A E L w = j := by dsimp [hardJ]; nlinarith only [hw]
  have hp := derivative_chart x y z u w
  rw [hx', hy', hz', hu', hw', clearedDerivative_eq hδ0.ne' hen.ne'] at hp
  exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) hen)).mp hp
theorem zero_lower_endpoint_pos {δ A E L : ℝ}
    (hδ : δ ∈ Icc (1 / 4 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (1 / 20 : ℝ) (29 / 250))
    (hL : L ∈ Icc E (E + (3 * A - 1) / 2)) :
    0 < Phi δ A E L 0 ((L + E) * L / E) := by
  have hδ0 : 0 < δ := by linarith only [hδ.1]
  have hE0 : 0 < E := by linarith only [hE.1]
  have hen := positive_en hδ hA hE
  obtain ⟨x, hx⟩ := interval_parameter hδ
  obtain ⟨y, hy⟩ := interval_parameter hA
  obtain ⟨z, hz⟩ := interval_parameter hE
  obtain ⟨u, hu⟩ := interval_parameter hL
  have hx' : hardDelta x = δ := by dsimp [hardDelta]; nlinarith only [hx]
  have hy' : hardA y = A := by dsimp [hardA]; nlinarith only [hy]
  have hz' : hardE z = E := by dsimp [hardE]; nlinarith only [hz]
  have hu' : hardL A E u = L := by dsimp [hardL]; nlinarith only [hu]
  have hp := lower_chart x y z u
  rw [hx', hy', hz', hu', homogeneousZero_eq hδ0.ne' hen.ne' hE0.ne'] at hp
  exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos (by norm_num) hen) (pow_pos hE0 4))).mp hp
theorem moment_endpoint_pos {δ A E L j : ℝ}
    (hδ : δ ∈ Icc (1 / 4 : ℝ) (2 / 5))
    (hA : A ∈ Icc (7 / 20 : ℝ) (3 / 8))
    (hE : E ∈ Icc (1 / 20 : ℝ) (29 / 250))
    (hL : L ∈ Icc E (E + (3 * A - 1) / 2))
    (hj : j ∈ Icc (2 * L) (baseDifference A (A + E) + L)) :
    0 < Phi δ A E L E j := by
  have hδ0 : 0 < δ := by linarith only [hδ.1]
  have hE0 : 0 < E := by linarith only [hE.1]
  have hC : 0 < L + E := by linarith only [hL.1, hE0]
  have hen := positive_en hδ hA hE
  obtain ⟨x, hx⟩ := interval_parameter hδ
  obtain ⟨y, hy⟩ := interval_parameter hA
  obtain ⟨z, hz⟩ := interval_parameter hE
  obtain ⟨u, hu⟩ := interval_parameter hL
  obtain ⟨w, hw⟩ := interval_parameter hj
  have hx' : hardDelta x = δ := by dsimp [hardDelta]; nlinarith only [hx]
  have hy' : hardA y = A := by dsimp [hardA]; nlinarith only [hy]
  have hz' : hardE z = E := by dsimp [hardE]; nlinarith only [hz]
  have hu' : hardL A E u = L := by dsimp [hardL]; nlinarith only [hu]
  have hw' : hardJ A E L w = j := by dsimp [hardJ]; nlinarith only [hw]
  have hp := moment_chart x y z u w
  rw [hx', hy', hz', hu', hw', clearedMomentEndpoint_eq hδ0.ne' hen.ne' hC.ne'] at hp
  exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos (by norm_num) hen) hC)).mp hp
end Erdos1017.EmptySatCornerHard
end
end
