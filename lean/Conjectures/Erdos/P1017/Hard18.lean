import Conjectures.Erdos.P1017.Hard17

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- EmptySatCornerHardLower2
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_0 (u : I) :
    lowerStage1 2 0 0 u = bEval 8 (fun l => (lowerPred 2 0 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_1 (u : I) :
    lowerStage1 2 0 1 u = bEval 8 (fun l => (lowerPred 2 0 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_2 (u : I) :
    lowerStage1 2 0 2 u = bEval 8 (fun l => (lowerPred 2 0 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_3 (u : I) :
    lowerStage1 2 0 3 u = bEval 8 (fun l => (lowerPred 2 0 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_4 (u : I) :
    lowerStage1 2 0 4 u = bEval 8 (fun l => (lowerPred 2 0 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_5 (u : I) :
    lowerStage1 2 0 5 u = bEval 8 (fun l => (lowerPred 2 0 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_6 (u : I) :
    lowerStage1 2 0 6 u = bEval 8 (fun l => (lowerPred 2 0 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_7 (u : I) :
    lowerStage1 2 0 7 u = bEval 8 (fun l => (lowerPred 2 0 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_8 (u : I) :
    lowerStage1 2 0 8 u = bEval 8 (fun l => (lowerPred 2 0 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_0_9 (u : I) :
    lowerStage1 2 0 9 u = bEval 8 (fun l => (lowerPred 2 0 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 0 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_0 (u : I) :
    lowerStage1 2 1 0 u = bEval 8 (fun l => (lowerPred 2 1 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_1 (u : I) :
    lowerStage1 2 1 1 u = bEval 8 (fun l => (lowerPred 2 1 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_2 (u : I) :
    lowerStage1 2 1 2 u = bEval 8 (fun l => (lowerPred 2 1 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_3 (u : I) :
    lowerStage1 2 1 3 u = bEval 8 (fun l => (lowerPred 2 1 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_4 (u : I) :
    lowerStage1 2 1 4 u = bEval 8 (fun l => (lowerPred 2 1 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_5 (u : I) :
    lowerStage1 2 1 5 u = bEval 8 (fun l => (lowerPred 2 1 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_6 (u : I) :
    lowerStage1 2 1 6 u = bEval 8 (fun l => (lowerPred 2 1 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_7 (u : I) :
    lowerStage1 2 1 7 u = bEval 8 (fun l => (lowerPred 2 1 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_8 (u : I) :
    lowerStage1 2 1 8 u = bEval 8 (fun l => (lowerPred 2 1 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_1_9 (u : I) :
    lowerStage1 2 1 9 u = bEval 8 (fun l => (lowerPred 2 1 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 1 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_0 (u : I) :
    lowerStage1 2 2 0 u = bEval 8 (fun l => (lowerPred 2 2 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_1 (u : I) :
    lowerStage1 2 2 1 u = bEval 8 (fun l => (lowerPred 2 2 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_2 (u : I) :
    lowerStage1 2 2 2 u = bEval 8 (fun l => (lowerPred 2 2 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_3 (u : I) :
    lowerStage1 2 2 3 u = bEval 8 (fun l => (lowerPred 2 2 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_4 (u : I) :
    lowerStage1 2 2 4 u = bEval 8 (fun l => (lowerPred 2 2 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_5 (u : I) :
    lowerStage1 2 2 5 u = bEval 8 (fun l => (lowerPred 2 2 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_6 (u : I) :
    lowerStage1 2 2 6 u = bEval 8 (fun l => (lowerPred 2 2 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_7 (u : I) :
    lowerStage1 2 2 7 u = bEval 8 (fun l => (lowerPred 2 2 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_8 (u : I) :
    lowerStage1 2 2 8 u = bEval 8 (fun l => (lowerPred 2 2 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_2_9 (u : I) :
    lowerStage1 2 2 9 u = bEval 8 (fun l => (lowerPred 2 2 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 2 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_0 (u : I) :
    lowerStage1 2 3 0 u = bEval 8 (fun l => (lowerPred 2 3 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_1 (u : I) :
    lowerStage1 2 3 1 u = bEval 8 (fun l => (lowerPred 2 3 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_2 (u : I) :
    lowerStage1 2 3 2 u = bEval 8 (fun l => (lowerPred 2 3 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_3 (u : I) :
    lowerStage1 2 3 3 u = bEval 8 (fun l => (lowerPred 2 3 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_4 (u : I) :
    lowerStage1 2 3 4 u = bEval 8 (fun l => (lowerPred 2 3 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_5 (u : I) :
    lowerStage1 2 3 5 u = bEval 8 (fun l => (lowerPred 2 3 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_6 (u : I) :
    lowerStage1 2 3 6 u = bEval 8 (fun l => (lowerPred 2 3 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_7 (u : I) :
    lowerStage1 2 3 7 u = bEval 8 (fun l => (lowerPred 2 3 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_8 (u : I) :
    lowerStage1 2 3 8 u = bEval 8 (fun l => (lowerPred 2 3 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_3_9 (u : I) :
    lowerStage1 2 3 9 u = bEval 8 (fun l => (lowerPred 2 3 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 3 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_0 (u : I) :
    lowerStage1 2 4 0 u = bEval 8 (fun l => (lowerPred 2 4 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_1 (u : I) :
    lowerStage1 2 4 1 u = bEval 8 (fun l => (lowerPred 2 4 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_2 (u : I) :
    lowerStage1 2 4 2 u = bEval 8 (fun l => (lowerPred 2 4 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_3 (u : I) :
    lowerStage1 2 4 3 u = bEval 8 (fun l => (lowerPred 2 4 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_4 (u : I) :
    lowerStage1 2 4 4 u = bEval 8 (fun l => (lowerPred 2 4 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_5 (u : I) :
    lowerStage1 2 4 5 u = bEval 8 (fun l => (lowerPred 2 4 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_6 (u : I) :
    lowerStage1 2 4 6 u = bEval 8 (fun l => (lowerPred 2 4 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_7 (u : I) :
    lowerStage1 2 4 7 u = bEval 8 (fun l => (lowerPred 2 4 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_8 (u : I) :
    lowerStage1 2 4 8 u = bEval 8 (fun l => (lowerPred 2 4 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_4_9 (u : I) :
    lowerStage1 2 4 9 u = bEval 8 (fun l => (lowerPred 2 4 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 4 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_0 (u : I) :
    lowerStage1 2 5 0 u = bEval 8 (fun l => (lowerPred 2 5 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_1 (u : I) :
    lowerStage1 2 5 1 u = bEval 8 (fun l => (lowerPred 2 5 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_2 (u : I) :
    lowerStage1 2 5 2 u = bEval 8 (fun l => (lowerPred 2 5 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_3 (u : I) :
    lowerStage1 2 5 3 u = bEval 8 (fun l => (lowerPred 2 5 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_4 (u : I) :
    lowerStage1 2 5 4 u = bEval 8 (fun l => (lowerPred 2 5 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_5 (u : I) :
    lowerStage1 2 5 5 u = bEval 8 (fun l => (lowerPred 2 5 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_6 (u : I) :
    lowerStage1 2 5 6 u = bEval 8 (fun l => (lowerPred 2 5 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_7 (u : I) :
    lowerStage1 2 5 7 u = bEval 8 (fun l => (lowerPred 2 5 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_8 (u : I) :
    lowerStage1 2 5 8 u = bEval 8 (fun l => (lowerPred 2 5 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_5_9 (u : I) :
    lowerStage1 2 5 9 u = bEval 8 (fun l => (lowerPred 2 5 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 5 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_0 (u : I) :
    lowerStage1 2 6 0 u = bEval 8 (fun l => (lowerPred 2 6 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_1 (u : I) :
    lowerStage1 2 6 1 u = bEval 8 (fun l => (lowerPred 2 6 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_2 (u : I) :
    lowerStage1 2 6 2 u = bEval 8 (fun l => (lowerPred 2 6 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_3 (u : I) :
    lowerStage1 2 6 3 u = bEval 8 (fun l => (lowerPred 2 6 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_4 (u : I) :
    lowerStage1 2 6 4 u = bEval 8 (fun l => (lowerPred 2 6 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_5 (u : I) :
    lowerStage1 2 6 5 u = bEval 8 (fun l => (lowerPred 2 6 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_6 (u : I) :
    lowerStage1 2 6 6 u = bEval 8 (fun l => (lowerPred 2 6 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_7 (u : I) :
    lowerStage1 2 6 7 u = bEval 8 (fun l => (lowerPred 2 6 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_8 (u : I) :
    lowerStage1 2 6 8 u = bEval 8 (fun l => (lowerPred 2 6 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_6_9 (u : I) :
    lowerStage1 2 6 9 u = bEval 8 (fun l => (lowerPred 2 6 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 6 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_0 (u : I) :
    lowerStage1 2 7 0 u = bEval 8 (fun l => (lowerPred 2 7 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_1 (u : I) :
    lowerStage1 2 7 1 u = bEval 8 (fun l => (lowerPred 2 7 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_2 (u : I) :
    lowerStage1 2 7 2 u = bEval 8 (fun l => (lowerPred 2 7 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_3 (u : I) :
    lowerStage1 2 7 3 u = bEval 8 (fun l => (lowerPred 2 7 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_4 (u : I) :
    lowerStage1 2 7 4 u = bEval 8 (fun l => (lowerPred 2 7 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_5 (u : I) :
    lowerStage1 2 7 5 u = bEval 8 (fun l => (lowerPred 2 7 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_6 (u : I) :
    lowerStage1 2 7 6 u = bEval 8 (fun l => (lowerPred 2 7 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_7 (u : I) :
    lowerStage1 2 7 7 u = bEval 8 (fun l => (lowerPred 2 7 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_8 (u : I) :
    lowerStage1 2 7 8 u = bEval 8 (fun l => (lowerPred 2 7 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_7_9 (u : I) :
    lowerStage1 2 7 9 u = bEval 8 (fun l => (lowerPred 2 7 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 7 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_0 (u : I) :
    lowerStage1 2 8 0 u = bEval 8 (fun l => (lowerPred 2 8 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_1 (u : I) :
    lowerStage1 2 8 1 u = bEval 8 (fun l => (lowerPred 2 8 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_2 (u : I) :
    lowerStage1 2 8 2 u = bEval 8 (fun l => (lowerPred 2 8 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_3 (u : I) :
    lowerStage1 2 8 3 u = bEval 8 (fun l => (lowerPred 2 8 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_4 (u : I) :
    lowerStage1 2 8 4 u = bEval 8 (fun l => (lowerPred 2 8 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_5 (u : I) :
    lowerStage1 2 8 5 u = bEval 8 (fun l => (lowerPred 2 8 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_6 (u : I) :
    lowerStage1 2 8 6 u = bEval 8 (fun l => (lowerPred 2 8 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_7 (u : I) :
    lowerStage1 2 8 7 u = bEval 8 (fun l => (lowerPred 2 8 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_8 (u : I) :
    lowerStage1 2 8 8 u = bEval 8 (fun l => (lowerPred 2 8 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_8_9 (u : I) :
    lowerStage1 2 8 9 u = bEval 8 (fun l => (lowerPred 2 8 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 8 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_0 (u : I) :
    lowerStage1 2 9 0 u = bEval 8 (fun l => (lowerPred 2 9 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 0 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_1 (u : I) :
    lowerStage1 2 9 1 u = bEval 8 (fun l => (lowerPred 2 9 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 1 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_2 (u : I) :
    lowerStage1 2 9 2 u = bEval 8 (fun l => (lowerPred 2 9 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 2 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_3 (u : I) :
    lowerStage1 2 9 3 u = bEval 8 (fun l => (lowerPred 2 9 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 3 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_4 (u : I) :
    lowerStage1 2 9 4 u = bEval 8 (fun l => (lowerPred 2 9 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 4 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_5 (u : I) :
    lowerStage1 2 9 5 u = bEval 8 (fun l => (lowerPred 2 9 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 5 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_6 (u : I) :
    lowerStage1 2 9 6 u = bEval 8 (fun l => (lowerPred 2 9 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 6 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_7 (u : I) :
    lowerStage1 2 9 7 u = bEval 8 (fun l => (lowerPred 2 9 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 7 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_8 (u : I) :
    lowerStage1 2 9 8 u = bEval 8 (fun l => (lowerPred 2 9 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 8 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow2_9_9 (u : I) :
    lowerStage1 2 9 9 u = bEval 8 (fun l => (lowerPred 2 9 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 2 9 9 l) u]
  simp only [lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem lowerStage1_slice2 (j k : Fin 10) (u : I) :
    lowerStage1 2 j k u = bEval 8 (fun l => (lowerPred 2 j k l : ℝ) + 1) u := by
  fin_cases j <;> fin_cases k
  · exact lowerRow2_0_0 u
  · exact lowerRow2_0_1 u
  · exact lowerRow2_0_2 u
  · exact lowerRow2_0_3 u
  · exact lowerRow2_0_4 u
  · exact lowerRow2_0_5 u
  · exact lowerRow2_0_6 u
  · exact lowerRow2_0_7 u
  · exact lowerRow2_0_8 u
  · exact lowerRow2_0_9 u
  · exact lowerRow2_1_0 u
  · exact lowerRow2_1_1 u
  · exact lowerRow2_1_2 u
  · exact lowerRow2_1_3 u
  · exact lowerRow2_1_4 u
  · exact lowerRow2_1_5 u
  · exact lowerRow2_1_6 u
  · exact lowerRow2_1_7 u
  · exact lowerRow2_1_8 u
  · exact lowerRow2_1_9 u
  · exact lowerRow2_2_0 u
  · exact lowerRow2_2_1 u
  · exact lowerRow2_2_2 u
  · exact lowerRow2_2_3 u
  · exact lowerRow2_2_4 u
  · exact lowerRow2_2_5 u
  · exact lowerRow2_2_6 u
  · exact lowerRow2_2_7 u
  · exact lowerRow2_2_8 u
  · exact lowerRow2_2_9 u
  · exact lowerRow2_3_0 u
  · exact lowerRow2_3_1 u
  · exact lowerRow2_3_2 u
  · exact lowerRow2_3_3 u
  · exact lowerRow2_3_4 u
  · exact lowerRow2_3_5 u
  · exact lowerRow2_3_6 u
  · exact lowerRow2_3_7 u
  · exact lowerRow2_3_8 u
  · exact lowerRow2_3_9 u
  · exact lowerRow2_4_0 u
  · exact lowerRow2_4_1 u
  · exact lowerRow2_4_2 u
  · exact lowerRow2_4_3 u
  · exact lowerRow2_4_4 u
  · exact lowerRow2_4_5 u
  · exact lowerRow2_4_6 u
  · exact lowerRow2_4_7 u
  · exact lowerRow2_4_8 u
  · exact lowerRow2_4_9 u
  · exact lowerRow2_5_0 u
  · exact lowerRow2_5_1 u
  · exact lowerRow2_5_2 u
  · exact lowerRow2_5_3 u
  · exact lowerRow2_5_4 u
  · exact lowerRow2_5_5 u
  · exact lowerRow2_5_6 u
  · exact lowerRow2_5_7 u
  · exact lowerRow2_5_8 u
  · exact lowerRow2_5_9 u
  · exact lowerRow2_6_0 u
  · exact lowerRow2_6_1 u
  · exact lowerRow2_6_2 u
  · exact lowerRow2_6_3 u
  · exact lowerRow2_6_4 u
  · exact lowerRow2_6_5 u
  · exact lowerRow2_6_6 u
  · exact lowerRow2_6_7 u
  · exact lowerRow2_6_8 u
  · exact lowerRow2_6_9 u
  · exact lowerRow2_7_0 u
  · exact lowerRow2_7_1 u
  · exact lowerRow2_7_2 u
  · exact lowerRow2_7_3 u
  · exact lowerRow2_7_4 u
  · exact lowerRow2_7_5 u
  · exact lowerRow2_7_6 u
  · exact lowerRow2_7_7 u
  · exact lowerRow2_7_8 u
  · exact lowerRow2_7_9 u
  · exact lowerRow2_8_0 u
  · exact lowerRow2_8_1 u
  · exact lowerRow2_8_2 u
  · exact lowerRow2_8_3 u
  · exact lowerRow2_8_4 u
  · exact lowerRow2_8_5 u
  · exact lowerRow2_8_6 u
  · exact lowerRow2_8_7 u
  · exact lowerRow2_8_8 u
  · exact lowerRow2_8_9 u
  · exact lowerRow2_9_0 u
  · exact lowerRow2_9_1 u
  · exact lowerRow2_9_2 u
  · exact lowerRow2_9_3 u
  · exact lowerRow2_9_4 u
  · exact lowerRow2_9_5 u
  · exact lowerRow2_9_6 u
  · exact lowerRow2_9_7 u
  · exact lowerRow2_9_8 u
  · exact lowerRow2_9_9 u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLower3
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_0 (u : I) :
    lowerStage1 3 0 0 u = bEval 8 (fun l => (lowerPred 3 0 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_1 (u : I) :
    lowerStage1 3 0 1 u = bEval 8 (fun l => (lowerPred 3 0 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_2 (u : I) :
    lowerStage1 3 0 2 u = bEval 8 (fun l => (lowerPred 3 0 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_3 (u : I) :
    lowerStage1 3 0 3 u = bEval 8 (fun l => (lowerPred 3 0 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_4 (u : I) :
    lowerStage1 3 0 4 u = bEval 8 (fun l => (lowerPred 3 0 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_5 (u : I) :
    lowerStage1 3 0 5 u = bEval 8 (fun l => (lowerPred 3 0 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_6 (u : I) :
    lowerStage1 3 0 6 u = bEval 8 (fun l => (lowerPred 3 0 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_7 (u : I) :
    lowerStage1 3 0 7 u = bEval 8 (fun l => (lowerPred 3 0 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_8 (u : I) :
    lowerStage1 3 0 8 u = bEval 8 (fun l => (lowerPred 3 0 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_0_9 (u : I) :
    lowerStage1 3 0 9 u = bEval 8 (fun l => (lowerPred 3 0 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 0 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_0 (u : I) :
    lowerStage1 3 1 0 u = bEval 8 (fun l => (lowerPred 3 1 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_1 (u : I) :
    lowerStage1 3 1 1 u = bEval 8 (fun l => (lowerPred 3 1 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_2 (u : I) :
    lowerStage1 3 1 2 u = bEval 8 (fun l => (lowerPred 3 1 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_3 (u : I) :
    lowerStage1 3 1 3 u = bEval 8 (fun l => (lowerPred 3 1 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_4 (u : I) :
    lowerStage1 3 1 4 u = bEval 8 (fun l => (lowerPred 3 1 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_5 (u : I) :
    lowerStage1 3 1 5 u = bEval 8 (fun l => (lowerPred 3 1 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_6 (u : I) :
    lowerStage1 3 1 6 u = bEval 8 (fun l => (lowerPred 3 1 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_7 (u : I) :
    lowerStage1 3 1 7 u = bEval 8 (fun l => (lowerPred 3 1 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_8 (u : I) :
    lowerStage1 3 1 8 u = bEval 8 (fun l => (lowerPred 3 1 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_1_9 (u : I) :
    lowerStage1 3 1 9 u = bEval 8 (fun l => (lowerPred 3 1 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 1 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_0 (u : I) :
    lowerStage1 3 2 0 u = bEval 8 (fun l => (lowerPred 3 2 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_1 (u : I) :
    lowerStage1 3 2 1 u = bEval 8 (fun l => (lowerPred 3 2 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_2 (u : I) :
    lowerStage1 3 2 2 u = bEval 8 (fun l => (lowerPred 3 2 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_3 (u : I) :
    lowerStage1 3 2 3 u = bEval 8 (fun l => (lowerPred 3 2 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_4 (u : I) :
    lowerStage1 3 2 4 u = bEval 8 (fun l => (lowerPred 3 2 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_5 (u : I) :
    lowerStage1 3 2 5 u = bEval 8 (fun l => (lowerPred 3 2 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_6 (u : I) :
    lowerStage1 3 2 6 u = bEval 8 (fun l => (lowerPred 3 2 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_7 (u : I) :
    lowerStage1 3 2 7 u = bEval 8 (fun l => (lowerPred 3 2 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_8 (u : I) :
    lowerStage1 3 2 8 u = bEval 8 (fun l => (lowerPred 3 2 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_2_9 (u : I) :
    lowerStage1 3 2 9 u = bEval 8 (fun l => (lowerPred 3 2 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 2 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_0 (u : I) :
    lowerStage1 3 3 0 u = bEval 8 (fun l => (lowerPred 3 3 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_1 (u : I) :
    lowerStage1 3 3 1 u = bEval 8 (fun l => (lowerPred 3 3 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_2 (u : I) :
    lowerStage1 3 3 2 u = bEval 8 (fun l => (lowerPred 3 3 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_3 (u : I) :
    lowerStage1 3 3 3 u = bEval 8 (fun l => (lowerPred 3 3 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_4 (u : I) :
    lowerStage1 3 3 4 u = bEval 8 (fun l => (lowerPred 3 3 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_5 (u : I) :
    lowerStage1 3 3 5 u = bEval 8 (fun l => (lowerPred 3 3 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_6 (u : I) :
    lowerStage1 3 3 6 u = bEval 8 (fun l => (lowerPred 3 3 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_7 (u : I) :
    lowerStage1 3 3 7 u = bEval 8 (fun l => (lowerPred 3 3 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_8 (u : I) :
    lowerStage1 3 3 8 u = bEval 8 (fun l => (lowerPred 3 3 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_3_9 (u : I) :
    lowerStage1 3 3 9 u = bEval 8 (fun l => (lowerPred 3 3 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 3 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_0 (u : I) :
    lowerStage1 3 4 0 u = bEval 8 (fun l => (lowerPred 3 4 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_1 (u : I) :
    lowerStage1 3 4 1 u = bEval 8 (fun l => (lowerPred 3 4 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_2 (u : I) :
    lowerStage1 3 4 2 u = bEval 8 (fun l => (lowerPred 3 4 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_3 (u : I) :
    lowerStage1 3 4 3 u = bEval 8 (fun l => (lowerPred 3 4 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_4 (u : I) :
    lowerStage1 3 4 4 u = bEval 8 (fun l => (lowerPred 3 4 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_5 (u : I) :
    lowerStage1 3 4 5 u = bEval 8 (fun l => (lowerPred 3 4 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_6 (u : I) :
    lowerStage1 3 4 6 u = bEval 8 (fun l => (lowerPred 3 4 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_7 (u : I) :
    lowerStage1 3 4 7 u = bEval 8 (fun l => (lowerPred 3 4 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_8 (u : I) :
    lowerStage1 3 4 8 u = bEval 8 (fun l => (lowerPred 3 4 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_4_9 (u : I) :
    lowerStage1 3 4 9 u = bEval 8 (fun l => (lowerPred 3 4 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 4 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_0 (u : I) :
    lowerStage1 3 5 0 u = bEval 8 (fun l => (lowerPred 3 5 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_1 (u : I) :
    lowerStage1 3 5 1 u = bEval 8 (fun l => (lowerPred 3 5 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_2 (u : I) :
    lowerStage1 3 5 2 u = bEval 8 (fun l => (lowerPred 3 5 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_3 (u : I) :
    lowerStage1 3 5 3 u = bEval 8 (fun l => (lowerPred 3 5 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_4 (u : I) :
    lowerStage1 3 5 4 u = bEval 8 (fun l => (lowerPred 3 5 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_5 (u : I) :
    lowerStage1 3 5 5 u = bEval 8 (fun l => (lowerPred 3 5 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_6 (u : I) :
    lowerStage1 3 5 6 u = bEval 8 (fun l => (lowerPred 3 5 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_7 (u : I) :
    lowerStage1 3 5 7 u = bEval 8 (fun l => (lowerPred 3 5 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_8 (u : I) :
    lowerStage1 3 5 8 u = bEval 8 (fun l => (lowerPred 3 5 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_5_9 (u : I) :
    lowerStage1 3 5 9 u = bEval 8 (fun l => (lowerPred 3 5 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 5 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_0 (u : I) :
    lowerStage1 3 6 0 u = bEval 8 (fun l => (lowerPred 3 6 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_1 (u : I) :
    lowerStage1 3 6 1 u = bEval 8 (fun l => (lowerPred 3 6 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_2 (u : I) :
    lowerStage1 3 6 2 u = bEval 8 (fun l => (lowerPred 3 6 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_3 (u : I) :
    lowerStage1 3 6 3 u = bEval 8 (fun l => (lowerPred 3 6 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_4 (u : I) :
    lowerStage1 3 6 4 u = bEval 8 (fun l => (lowerPred 3 6 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_5 (u : I) :
    lowerStage1 3 6 5 u = bEval 8 (fun l => (lowerPred 3 6 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_6 (u : I) :
    lowerStage1 3 6 6 u = bEval 8 (fun l => (lowerPred 3 6 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_7 (u : I) :
    lowerStage1 3 6 7 u = bEval 8 (fun l => (lowerPred 3 6 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_8 (u : I) :
    lowerStage1 3 6 8 u = bEval 8 (fun l => (lowerPred 3 6 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_6_9 (u : I) :
    lowerStage1 3 6 9 u = bEval 8 (fun l => (lowerPred 3 6 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 6 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_0 (u : I) :
    lowerStage1 3 7 0 u = bEval 8 (fun l => (lowerPred 3 7 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_1 (u : I) :
    lowerStage1 3 7 1 u = bEval 8 (fun l => (lowerPred 3 7 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_2 (u : I) :
    lowerStage1 3 7 2 u = bEval 8 (fun l => (lowerPred 3 7 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_3 (u : I) :
    lowerStage1 3 7 3 u = bEval 8 (fun l => (lowerPred 3 7 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_4 (u : I) :
    lowerStage1 3 7 4 u = bEval 8 (fun l => (lowerPred 3 7 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_5 (u : I) :
    lowerStage1 3 7 5 u = bEval 8 (fun l => (lowerPred 3 7 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_6 (u : I) :
    lowerStage1 3 7 6 u = bEval 8 (fun l => (lowerPred 3 7 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_7 (u : I) :
    lowerStage1 3 7 7 u = bEval 8 (fun l => (lowerPred 3 7 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_8 (u : I) :
    lowerStage1 3 7 8 u = bEval 8 (fun l => (lowerPred 3 7 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_7_9 (u : I) :
    lowerStage1 3 7 9 u = bEval 8 (fun l => (lowerPred 3 7 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 7 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_0 (u : I) :
    lowerStage1 3 8 0 u = bEval 8 (fun l => (lowerPred 3 8 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_1 (u : I) :
    lowerStage1 3 8 1 u = bEval 8 (fun l => (lowerPred 3 8 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_2 (u : I) :
    lowerStage1 3 8 2 u = bEval 8 (fun l => (lowerPred 3 8 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_3 (u : I) :
    lowerStage1 3 8 3 u = bEval 8 (fun l => (lowerPred 3 8 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_4 (u : I) :
    lowerStage1 3 8 4 u = bEval 8 (fun l => (lowerPred 3 8 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_5 (u : I) :
    lowerStage1 3 8 5 u = bEval 8 (fun l => (lowerPred 3 8 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_6 (u : I) :
    lowerStage1 3 8 6 u = bEval 8 (fun l => (lowerPred 3 8 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_7 (u : I) :
    lowerStage1 3 8 7 u = bEval 8 (fun l => (lowerPred 3 8 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_8 (u : I) :
    lowerStage1 3 8 8 u = bEval 8 (fun l => (lowerPred 3 8 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_8_9 (u : I) :
    lowerStage1 3 8 9 u = bEval 8 (fun l => (lowerPred 3 8 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 8 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_0 (u : I) :
    lowerStage1 3 9 0 u = bEval 8 (fun l => (lowerPred 3 9 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 0 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_1 (u : I) :
    lowerStage1 3 9 1 u = bEval 8 (fun l => (lowerPred 3 9 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 1 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_2 (u : I) :
    lowerStage1 3 9 2 u = bEval 8 (fun l => (lowerPred 3 9 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 2 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_3 (u : I) :
    lowerStage1 3 9 3 u = bEval 8 (fun l => (lowerPred 3 9 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 3 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_4 (u : I) :
    lowerStage1 3 9 4 u = bEval 8 (fun l => (lowerPred 3 9 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 4 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_5 (u : I) :
    lowerStage1 3 9 5 u = bEval 8 (fun l => (lowerPred 3 9 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 5 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_6 (u : I) :
    lowerStage1 3 9 6 u = bEval 8 (fun l => (lowerPred 3 9 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 6 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_7 (u : I) :
    lowerStage1 3 9 7 u = bEval 8 (fun l => (lowerPred 3 9 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 7 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_8 (u : I) :
    lowerStage1 3 9 8 u = bEval 8 (fun l => (lowerPred 3 9 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 8 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow3_9_9 (u : I) :
    lowerStage1 3 9 9 u = bEval 8 (fun l => (lowerPred 3 9 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 3 9 9 l) u]
  simp only [lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem lowerStage1_slice3 (j k : Fin 10) (u : I) :
    lowerStage1 3 j k u = bEval 8 (fun l => (lowerPred 3 j k l : ℝ) + 1) u := by
  fin_cases j <;> fin_cases k
  · exact lowerRow3_0_0 u
  · exact lowerRow3_0_1 u
  · exact lowerRow3_0_2 u
  · exact lowerRow3_0_3 u
  · exact lowerRow3_0_4 u
  · exact lowerRow3_0_5 u
  · exact lowerRow3_0_6 u
  · exact lowerRow3_0_7 u
  · exact lowerRow3_0_8 u
  · exact lowerRow3_0_9 u
  · exact lowerRow3_1_0 u
  · exact lowerRow3_1_1 u
  · exact lowerRow3_1_2 u
  · exact lowerRow3_1_3 u
  · exact lowerRow3_1_4 u
  · exact lowerRow3_1_5 u
  · exact lowerRow3_1_6 u
  · exact lowerRow3_1_7 u
  · exact lowerRow3_1_8 u
  · exact lowerRow3_1_9 u
  · exact lowerRow3_2_0 u
  · exact lowerRow3_2_1 u
  · exact lowerRow3_2_2 u
  · exact lowerRow3_2_3 u
  · exact lowerRow3_2_4 u
  · exact lowerRow3_2_5 u
  · exact lowerRow3_2_6 u
  · exact lowerRow3_2_7 u
  · exact lowerRow3_2_8 u
  · exact lowerRow3_2_9 u
  · exact lowerRow3_3_0 u
  · exact lowerRow3_3_1 u
  · exact lowerRow3_3_2 u
  · exact lowerRow3_3_3 u
  · exact lowerRow3_3_4 u
  · exact lowerRow3_3_5 u
  · exact lowerRow3_3_6 u
  · exact lowerRow3_3_7 u
  · exact lowerRow3_3_8 u
  · exact lowerRow3_3_9 u
  · exact lowerRow3_4_0 u
  · exact lowerRow3_4_1 u
  · exact lowerRow3_4_2 u
  · exact lowerRow3_4_3 u
  · exact lowerRow3_4_4 u
  · exact lowerRow3_4_5 u
  · exact lowerRow3_4_6 u
  · exact lowerRow3_4_7 u
  · exact lowerRow3_4_8 u
  · exact lowerRow3_4_9 u
  · exact lowerRow3_5_0 u
  · exact lowerRow3_5_1 u
  · exact lowerRow3_5_2 u
  · exact lowerRow3_5_3 u
  · exact lowerRow3_5_4 u
  · exact lowerRow3_5_5 u
  · exact lowerRow3_5_6 u
  · exact lowerRow3_5_7 u
  · exact lowerRow3_5_8 u
  · exact lowerRow3_5_9 u
  · exact lowerRow3_6_0 u
  · exact lowerRow3_6_1 u
  · exact lowerRow3_6_2 u
  · exact lowerRow3_6_3 u
  · exact lowerRow3_6_4 u
  · exact lowerRow3_6_5 u
  · exact lowerRow3_6_6 u
  · exact lowerRow3_6_7 u
  · exact lowerRow3_6_8 u
  · exact lowerRow3_6_9 u
  · exact lowerRow3_7_0 u
  · exact lowerRow3_7_1 u
  · exact lowerRow3_7_2 u
  · exact lowerRow3_7_3 u
  · exact lowerRow3_7_4 u
  · exact lowerRow3_7_5 u
  · exact lowerRow3_7_6 u
  · exact lowerRow3_7_7 u
  · exact lowerRow3_7_8 u
  · exact lowerRow3_7_9 u
  · exact lowerRow3_8_0 u
  · exact lowerRow3_8_1 u
  · exact lowerRow3_8_2 u
  · exact lowerRow3_8_3 u
  · exact lowerRow3_8_4 u
  · exact lowerRow3_8_5 u
  · exact lowerRow3_8_6 u
  · exact lowerRow3_8_7 u
  · exact lowerRow3_8_8 u
  · exact lowerRow3_8_9 u
  · exact lowerRow3_9_0 u
  · exact lowerRow3_9_1 u
  · exact lowerRow3_9_2 u
  · exact lowerRow3_9_3 u
  · exact lowerRow3_9_4 u
  · exact lowerRow3_9_5 u
  · exact lowerRow3_9_6 u
  · exact lowerRow3_9_7 u
  · exact lowerRow3_9_8 u
  · exact lowerRow3_9_9 u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLowerFirst
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage1_eq (i : Fin 4) (j : Fin 10) (k : Fin 10) (u : I) :
    lowerStage1 i j k u = bEval 8 (fun l => (lowerPred i j k l : ℝ) + 1) u := by
  fin_cases i
  · exact lowerStage1_slice0 j k u
  · exact lowerStage1_slice1 j k u
  · exact lowerStage1_slice2 j k u
  · exact lowerStage1_slice3 j k u
theorem lowerStage1_one_le (i : Fin 4) (j : Fin 10) (k : Fin 10) (u : I) :
    1 ≤ lowerStage1 i j k u := by
  rw [lowerStage1_eq]
  apply bEval_one_le
  intro l
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLowerSecond
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_0 (z u : I) :
    lowerStage2 0 0 z u = bEval 9 (fun k => lowerStage1 0 0 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_1 (z u : I) :
    lowerStage2 0 1 z u = bEval 9 (fun k => lowerStage1 0 1 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_2 (z u : I) :
    lowerStage2 0 2 z u = bEval 9 (fun k => lowerStage1 0 2 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_3 (z u : I) :
    lowerStage2 0 3 z u = bEval 9 (fun k => lowerStage1 0 3 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_4 (z u : I) :
    lowerStage2 0 4 z u = bEval 9 (fun k => lowerStage1 0 4 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_5 (z u : I) :
    lowerStage2 0 5 z u = bEval 9 (fun k => lowerStage1 0 5 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_6 (z u : I) :
    lowerStage2 0 6 z u = bEval 9 (fun k => lowerStage1 0 6 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_7 (z u : I) :
    lowerStage2 0 7 z u = bEval 9 (fun k => lowerStage1 0 7 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_8 (z u : I) :
    lowerStage2 0 8 z u = bEval 9 (fun k => lowerStage1 0 8 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_0_9 (z u : I) :
    lowerStage2 0 9 z u = bEval 9 (fun k => lowerStage1 0 9 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_0 (z u : I) :
    lowerStage2 1 0 z u = bEval 9 (fun k => lowerStage1 1 0 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_1 (z u : I) :
    lowerStage2 1 1 z u = bEval 9 (fun k => lowerStage1 1 1 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_2 (z u : I) :
    lowerStage2 1 2 z u = bEval 9 (fun k => lowerStage1 1 2 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_3 (z u : I) :
    lowerStage2 1 3 z u = bEval 9 (fun k => lowerStage1 1 3 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_4 (z u : I) :
    lowerStage2 1 4 z u = bEval 9 (fun k => lowerStage1 1 4 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_5 (z u : I) :
    lowerStage2 1 5 z u = bEval 9 (fun k => lowerStage1 1 5 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_6 (z u : I) :
    lowerStage2 1 6 z u = bEval 9 (fun k => lowerStage1 1 6 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_7 (z u : I) :
    lowerStage2 1 7 z u = bEval 9 (fun k => lowerStage1 1 7 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_8 (z u : I) :
    lowerStage2 1 8 z u = bEval 9 (fun k => lowerStage1 1 8 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_1_9 (z u : I) :
    lowerStage2 1 9 z u = bEval 9 (fun k => lowerStage1 1 9 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_0 (z u : I) :
    lowerStage2 2 0 z u = bEval 9 (fun k => lowerStage1 2 0 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_1 (z u : I) :
    lowerStage2 2 1 z u = bEval 9 (fun k => lowerStage1 2 1 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_2 (z u : I) :
    lowerStage2 2 2 z u = bEval 9 (fun k => lowerStage1 2 2 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_3 (z u : I) :
    lowerStage2 2 3 z u = bEval 9 (fun k => lowerStage1 2 3 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_4 (z u : I) :
    lowerStage2 2 4 z u = bEval 9 (fun k => lowerStage1 2 4 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_5 (z u : I) :
    lowerStage2 2 5 z u = bEval 9 (fun k => lowerStage1 2 5 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_6 (z u : I) :
    lowerStage2 2 6 z u = bEval 9 (fun k => lowerStage1 2 6 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_7 (z u : I) :
    lowerStage2 2 7 z u = bEval 9 (fun k => lowerStage1 2 7 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_8 (z u : I) :
    lowerStage2 2 8 z u = bEval 9 (fun k => lowerStage1 2 8 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_2_9 (z u : I) :
    lowerStage2 2 9 z u = bEval 9 (fun k => lowerStage1 2 9 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_0 (z u : I) :
    lowerStage2 3 0 z u = bEval 9 (fun k => lowerStage1 3 0 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_1 (z u : I) :
    lowerStage2 3 1 z u = bEval 9 (fun k => lowerStage1 3 1 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_2 (z u : I) :
    lowerStage2 3 2 z u = bEval 9 (fun k => lowerStage1 3 2 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_3 (z u : I) :
    lowerStage2 3 3 z u = bEval 9 (fun k => lowerStage1 3 3 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_4 (z u : I) :
    lowerStage2 3 4 z u = bEval 9 (fun k => lowerStage1 3 4 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_5 (z u : I) :
    lowerStage2 3 5 z u = bEval 9 (fun k => lowerStage1 3 5 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_6 (z u : I) :
    lowerStage2 3 6 z u = bEval 9 (fun k => lowerStage1 3 6 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_7 (z u : I) :
    lowerStage2 3 7 z u = bEval 9 (fun k => lowerStage1 3 7 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_8 (z u : I) :
    lowerStage2 3 8 z u = bEval 9 (fun k => lowerStage1 3 8 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_row_3_9 (z u : I) :
    lowerStage2 3 9 z u = bEval 9 (fun k => lowerStage1 3 9 k u) z := by
  simp only [lowerStage2, bEval, lowerStage1, lowerStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage2_eq (i : Fin 4) (j : Fin 10) (z u : I) :
    lowerStage2 i j z u = bEval 9 (fun k => lowerStage1 i j k u) z := by
  fin_cases i <;> fin_cases j
  · exact lowerStage2_row_0_0 z u
  · exact lowerStage2_row_0_1 z u
  · exact lowerStage2_row_0_2 z u
  · exact lowerStage2_row_0_3 z u
  · exact lowerStage2_row_0_4 z u
  · exact lowerStage2_row_0_5 z u
  · exact lowerStage2_row_0_6 z u
  · exact lowerStage2_row_0_7 z u
  · exact lowerStage2_row_0_8 z u
  · exact lowerStage2_row_0_9 z u
  · exact lowerStage2_row_1_0 z u
  · exact lowerStage2_row_1_1 z u
  · exact lowerStage2_row_1_2 z u
  · exact lowerStage2_row_1_3 z u
  · exact lowerStage2_row_1_4 z u
  · exact lowerStage2_row_1_5 z u
  · exact lowerStage2_row_1_6 z u
  · exact lowerStage2_row_1_7 z u
  · exact lowerStage2_row_1_8 z u
  · exact lowerStage2_row_1_9 z u
  · exact lowerStage2_row_2_0 z u
  · exact lowerStage2_row_2_1 z u
  · exact lowerStage2_row_2_2 z u
  · exact lowerStage2_row_2_3 z u
  · exact lowerStage2_row_2_4 z u
  · exact lowerStage2_row_2_5 z u
  · exact lowerStage2_row_2_6 z u
  · exact lowerStage2_row_2_7 z u
  · exact lowerStage2_row_2_8 z u
  · exact lowerStage2_row_2_9 z u
  · exact lowerStage2_row_3_0 z u
  · exact lowerStage2_row_3_1 z u
  · exact lowerStage2_row_3_2 z u
  · exact lowerStage2_row_3_3 z u
  · exact lowerStage2_row_3_4 z u
  · exact lowerStage2_row_3_5 z u
  · exact lowerStage2_row_3_6 z u
  · exact lowerStage2_row_3_7 z u
  · exact lowerStage2_row_3_8 z u
  · exact lowerStage2_row_3_9 z u
theorem lowerStage2_one_le (i : Fin 4) (j : Fin 10) (z u : I) :
    1 ≤ lowerStage2 i j z u := by
  rw [lowerStage2_eq]
  apply bEval_one_le
  intro k
  exact lowerStage1_one_le i j k u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLowerThird
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage3_row_0 (y z u : I) :
    lowerStage3 0 y z u = bEval 9 (fun j => lowerStage2 0 j z u) y := by
  simp only [lowerStage3, bEval, lowerStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage3_row_1 (y z u : I) :
    lowerStage3 1 y z u = bEval 9 (fun j => lowerStage2 1 j z u) y := by
  simp only [lowerStage3, bEval, lowerStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage3_row_2 (y z u : I) :
    lowerStage3 2 y z u = bEval 9 (fun j => lowerStage2 2 j z u) y := by
  simp only [lowerStage3, bEval, lowerStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage3_row_3 (y z u : I) :
    lowerStage3 3 y z u = bEval 9 (fun j => lowerStage2 3 j z u) y := by
  simp only [lowerStage3, bEval, lowerStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage3_eq (i : Fin 4) (y z u : I) :
    lowerStage3 i y z u = bEval 9 (fun j => lowerStage2 i j z u) y := by
  fin_cases i
  · exact lowerStage3_row_0 y z u
  · exact lowerStage3_row_1 y z u
  · exact lowerStage3_row_2 y z u
  · exact lowerStage3_row_3 y z u
theorem lowerStage3_one_le (i : Fin 4) (y z u : I) :
    1 ≤ lowerStage3 i y z u := by
  rw [lowerStage3_eq]
  apply bEval_one_le
  intro j
  exact lowerStage2_one_le i j z u
end Erdos1017.EmptySatCornerHard
end
end
