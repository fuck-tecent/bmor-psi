import Conjectures.Erdos.P1017.Hard16

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- EmptySatCornerHardLower0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_0 (u : I) :
    lowerStage1 0 0 0 u = bEval 8 (fun l => (lowerPred 0 0 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_1 (u : I) :
    lowerStage1 0 0 1 u = bEval 8 (fun l => (lowerPred 0 0 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_2 (u : I) :
    lowerStage1 0 0 2 u = bEval 8 (fun l => (lowerPred 0 0 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_3 (u : I) :
    lowerStage1 0 0 3 u = bEval 8 (fun l => (lowerPred 0 0 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_4 (u : I) :
    lowerStage1 0 0 4 u = bEval 8 (fun l => (lowerPred 0 0 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_5 (u : I) :
    lowerStage1 0 0 5 u = bEval 8 (fun l => (lowerPred 0 0 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_6 (u : I) :
    lowerStage1 0 0 6 u = bEval 8 (fun l => (lowerPred 0 0 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_7 (u : I) :
    lowerStage1 0 0 7 u = bEval 8 (fun l => (lowerPred 0 0 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_8 (u : I) :
    lowerStage1 0 0 8 u = bEval 8 (fun l => (lowerPred 0 0 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_0_9 (u : I) :
    lowerStage1 0 0 9 u = bEval 8 (fun l => (lowerPred 0 0 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 0 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_0 (u : I) :
    lowerStage1 0 1 0 u = bEval 8 (fun l => (lowerPred 0 1 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_1 (u : I) :
    lowerStage1 0 1 1 u = bEval 8 (fun l => (lowerPred 0 1 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_2 (u : I) :
    lowerStage1 0 1 2 u = bEval 8 (fun l => (lowerPred 0 1 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_3 (u : I) :
    lowerStage1 0 1 3 u = bEval 8 (fun l => (lowerPred 0 1 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_4 (u : I) :
    lowerStage1 0 1 4 u = bEval 8 (fun l => (lowerPred 0 1 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_5 (u : I) :
    lowerStage1 0 1 5 u = bEval 8 (fun l => (lowerPred 0 1 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_6 (u : I) :
    lowerStage1 0 1 6 u = bEval 8 (fun l => (lowerPred 0 1 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_7 (u : I) :
    lowerStage1 0 1 7 u = bEval 8 (fun l => (lowerPred 0 1 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_8 (u : I) :
    lowerStage1 0 1 8 u = bEval 8 (fun l => (lowerPred 0 1 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_1_9 (u : I) :
    lowerStage1 0 1 9 u = bEval 8 (fun l => (lowerPred 0 1 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 1 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_0 (u : I) :
    lowerStage1 0 2 0 u = bEval 8 (fun l => (lowerPred 0 2 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_1 (u : I) :
    lowerStage1 0 2 1 u = bEval 8 (fun l => (lowerPred 0 2 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_2 (u : I) :
    lowerStage1 0 2 2 u = bEval 8 (fun l => (lowerPred 0 2 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_3 (u : I) :
    lowerStage1 0 2 3 u = bEval 8 (fun l => (lowerPred 0 2 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_4 (u : I) :
    lowerStage1 0 2 4 u = bEval 8 (fun l => (lowerPred 0 2 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_5 (u : I) :
    lowerStage1 0 2 5 u = bEval 8 (fun l => (lowerPred 0 2 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_6 (u : I) :
    lowerStage1 0 2 6 u = bEval 8 (fun l => (lowerPred 0 2 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_7 (u : I) :
    lowerStage1 0 2 7 u = bEval 8 (fun l => (lowerPred 0 2 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_8 (u : I) :
    lowerStage1 0 2 8 u = bEval 8 (fun l => (lowerPred 0 2 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_2_9 (u : I) :
    lowerStage1 0 2 9 u = bEval 8 (fun l => (lowerPred 0 2 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 2 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_0 (u : I) :
    lowerStage1 0 3 0 u = bEval 8 (fun l => (lowerPred 0 3 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_1 (u : I) :
    lowerStage1 0 3 1 u = bEval 8 (fun l => (lowerPred 0 3 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_2 (u : I) :
    lowerStage1 0 3 2 u = bEval 8 (fun l => (lowerPred 0 3 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_3 (u : I) :
    lowerStage1 0 3 3 u = bEval 8 (fun l => (lowerPred 0 3 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_4 (u : I) :
    lowerStage1 0 3 4 u = bEval 8 (fun l => (lowerPred 0 3 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_5 (u : I) :
    lowerStage1 0 3 5 u = bEval 8 (fun l => (lowerPred 0 3 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_6 (u : I) :
    lowerStage1 0 3 6 u = bEval 8 (fun l => (lowerPred 0 3 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_7 (u : I) :
    lowerStage1 0 3 7 u = bEval 8 (fun l => (lowerPred 0 3 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_8 (u : I) :
    lowerStage1 0 3 8 u = bEval 8 (fun l => (lowerPred 0 3 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_3_9 (u : I) :
    lowerStage1 0 3 9 u = bEval 8 (fun l => (lowerPred 0 3 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 3 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_0 (u : I) :
    lowerStage1 0 4 0 u = bEval 8 (fun l => (lowerPred 0 4 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_1 (u : I) :
    lowerStage1 0 4 1 u = bEval 8 (fun l => (lowerPred 0 4 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_2 (u : I) :
    lowerStage1 0 4 2 u = bEval 8 (fun l => (lowerPred 0 4 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_3 (u : I) :
    lowerStage1 0 4 3 u = bEval 8 (fun l => (lowerPred 0 4 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_4 (u : I) :
    lowerStage1 0 4 4 u = bEval 8 (fun l => (lowerPred 0 4 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_5 (u : I) :
    lowerStage1 0 4 5 u = bEval 8 (fun l => (lowerPred 0 4 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_6 (u : I) :
    lowerStage1 0 4 6 u = bEval 8 (fun l => (lowerPred 0 4 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_7 (u : I) :
    lowerStage1 0 4 7 u = bEval 8 (fun l => (lowerPred 0 4 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_8 (u : I) :
    lowerStage1 0 4 8 u = bEval 8 (fun l => (lowerPred 0 4 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_4_9 (u : I) :
    lowerStage1 0 4 9 u = bEval 8 (fun l => (lowerPred 0 4 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 4 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_0 (u : I) :
    lowerStage1 0 5 0 u = bEval 8 (fun l => (lowerPred 0 5 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_1 (u : I) :
    lowerStage1 0 5 1 u = bEval 8 (fun l => (lowerPred 0 5 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_2 (u : I) :
    lowerStage1 0 5 2 u = bEval 8 (fun l => (lowerPred 0 5 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_3 (u : I) :
    lowerStage1 0 5 3 u = bEval 8 (fun l => (lowerPred 0 5 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_4 (u : I) :
    lowerStage1 0 5 4 u = bEval 8 (fun l => (lowerPred 0 5 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_5 (u : I) :
    lowerStage1 0 5 5 u = bEval 8 (fun l => (lowerPred 0 5 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_6 (u : I) :
    lowerStage1 0 5 6 u = bEval 8 (fun l => (lowerPred 0 5 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_7 (u : I) :
    lowerStage1 0 5 7 u = bEval 8 (fun l => (lowerPred 0 5 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_8 (u : I) :
    lowerStage1 0 5 8 u = bEval 8 (fun l => (lowerPred 0 5 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_5_9 (u : I) :
    lowerStage1 0 5 9 u = bEval 8 (fun l => (lowerPred 0 5 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 5 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_0 (u : I) :
    lowerStage1 0 6 0 u = bEval 8 (fun l => (lowerPred 0 6 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_1 (u : I) :
    lowerStage1 0 6 1 u = bEval 8 (fun l => (lowerPred 0 6 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_2 (u : I) :
    lowerStage1 0 6 2 u = bEval 8 (fun l => (lowerPred 0 6 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_3 (u : I) :
    lowerStage1 0 6 3 u = bEval 8 (fun l => (lowerPred 0 6 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_4 (u : I) :
    lowerStage1 0 6 4 u = bEval 8 (fun l => (lowerPred 0 6 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_5 (u : I) :
    lowerStage1 0 6 5 u = bEval 8 (fun l => (lowerPred 0 6 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_6 (u : I) :
    lowerStage1 0 6 6 u = bEval 8 (fun l => (lowerPred 0 6 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_7 (u : I) :
    lowerStage1 0 6 7 u = bEval 8 (fun l => (lowerPred 0 6 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_8 (u : I) :
    lowerStage1 0 6 8 u = bEval 8 (fun l => (lowerPred 0 6 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_6_9 (u : I) :
    lowerStage1 0 6 9 u = bEval 8 (fun l => (lowerPred 0 6 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 6 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_0 (u : I) :
    lowerStage1 0 7 0 u = bEval 8 (fun l => (lowerPred 0 7 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_1 (u : I) :
    lowerStage1 0 7 1 u = bEval 8 (fun l => (lowerPred 0 7 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_2 (u : I) :
    lowerStage1 0 7 2 u = bEval 8 (fun l => (lowerPred 0 7 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_3 (u : I) :
    lowerStage1 0 7 3 u = bEval 8 (fun l => (lowerPred 0 7 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_4 (u : I) :
    lowerStage1 0 7 4 u = bEval 8 (fun l => (lowerPred 0 7 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_5 (u : I) :
    lowerStage1 0 7 5 u = bEval 8 (fun l => (lowerPred 0 7 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_6 (u : I) :
    lowerStage1 0 7 6 u = bEval 8 (fun l => (lowerPred 0 7 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_7 (u : I) :
    lowerStage1 0 7 7 u = bEval 8 (fun l => (lowerPred 0 7 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_8 (u : I) :
    lowerStage1 0 7 8 u = bEval 8 (fun l => (lowerPred 0 7 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_7_9 (u : I) :
    lowerStage1 0 7 9 u = bEval 8 (fun l => (lowerPred 0 7 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 7 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_0 (u : I) :
    lowerStage1 0 8 0 u = bEval 8 (fun l => (lowerPred 0 8 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_1 (u : I) :
    lowerStage1 0 8 1 u = bEval 8 (fun l => (lowerPred 0 8 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_2 (u : I) :
    lowerStage1 0 8 2 u = bEval 8 (fun l => (lowerPred 0 8 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_3 (u : I) :
    lowerStage1 0 8 3 u = bEval 8 (fun l => (lowerPred 0 8 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_4 (u : I) :
    lowerStage1 0 8 4 u = bEval 8 (fun l => (lowerPred 0 8 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_5 (u : I) :
    lowerStage1 0 8 5 u = bEval 8 (fun l => (lowerPred 0 8 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_6 (u : I) :
    lowerStage1 0 8 6 u = bEval 8 (fun l => (lowerPred 0 8 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_7 (u : I) :
    lowerStage1 0 8 7 u = bEval 8 (fun l => (lowerPred 0 8 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_8 (u : I) :
    lowerStage1 0 8 8 u = bEval 8 (fun l => (lowerPred 0 8 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_8_9 (u : I) :
    lowerStage1 0 8 9 u = bEval 8 (fun l => (lowerPred 0 8 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 8 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_0 (u : I) :
    lowerStage1 0 9 0 u = bEval 8 (fun l => (lowerPred 0 9 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 0 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_1 (u : I) :
    lowerStage1 0 9 1 u = bEval 8 (fun l => (lowerPred 0 9 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 1 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_2 (u : I) :
    lowerStage1 0 9 2 u = bEval 8 (fun l => (lowerPred 0 9 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 2 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_3 (u : I) :
    lowerStage1 0 9 3 u = bEval 8 (fun l => (lowerPred 0 9 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 3 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_4 (u : I) :
    lowerStage1 0 9 4 u = bEval 8 (fun l => (lowerPred 0 9 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 4 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_5 (u : I) :
    lowerStage1 0 9 5 u = bEval 8 (fun l => (lowerPred 0 9 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 5 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_6 (u : I) :
    lowerStage1 0 9 6 u = bEval 8 (fun l => (lowerPred 0 9 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 6 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_7 (u : I) :
    lowerStage1 0 9 7 u = bEval 8 (fun l => (lowerPred 0 9 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 7 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_8 (u : I) :
    lowerStage1 0 9 8 u = bEval 8 (fun l => (lowerPred 0 9 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 8 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow0_9_9 (u : I) :
    lowerStage1 0 9 9 u = bEval 8 (fun l => (lowerPred 0 9 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 0 9 9 l) u]
  simp only [lowerStage1, lowerStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem lowerStage1_slice0 (j k : Fin 10) (u : I) :
    lowerStage1 0 j k u = bEval 8 (fun l => (lowerPred 0 j k l : ℝ) + 1) u := by
  fin_cases j <;> fin_cases k
  · exact lowerRow0_0_0 u
  · exact lowerRow0_0_1 u
  · exact lowerRow0_0_2 u
  · exact lowerRow0_0_3 u
  · exact lowerRow0_0_4 u
  · exact lowerRow0_0_5 u
  · exact lowerRow0_0_6 u
  · exact lowerRow0_0_7 u
  · exact lowerRow0_0_8 u
  · exact lowerRow0_0_9 u
  · exact lowerRow0_1_0 u
  · exact lowerRow0_1_1 u
  · exact lowerRow0_1_2 u
  · exact lowerRow0_1_3 u
  · exact lowerRow0_1_4 u
  · exact lowerRow0_1_5 u
  · exact lowerRow0_1_6 u
  · exact lowerRow0_1_7 u
  · exact lowerRow0_1_8 u
  · exact lowerRow0_1_9 u
  · exact lowerRow0_2_0 u
  · exact lowerRow0_2_1 u
  · exact lowerRow0_2_2 u
  · exact lowerRow0_2_3 u
  · exact lowerRow0_2_4 u
  · exact lowerRow0_2_5 u
  · exact lowerRow0_2_6 u
  · exact lowerRow0_2_7 u
  · exact lowerRow0_2_8 u
  · exact lowerRow0_2_9 u
  · exact lowerRow0_3_0 u
  · exact lowerRow0_3_1 u
  · exact lowerRow0_3_2 u
  · exact lowerRow0_3_3 u
  · exact lowerRow0_3_4 u
  · exact lowerRow0_3_5 u
  · exact lowerRow0_3_6 u
  · exact lowerRow0_3_7 u
  · exact lowerRow0_3_8 u
  · exact lowerRow0_3_9 u
  · exact lowerRow0_4_0 u
  · exact lowerRow0_4_1 u
  · exact lowerRow0_4_2 u
  · exact lowerRow0_4_3 u
  · exact lowerRow0_4_4 u
  · exact lowerRow0_4_5 u
  · exact lowerRow0_4_6 u
  · exact lowerRow0_4_7 u
  · exact lowerRow0_4_8 u
  · exact lowerRow0_4_9 u
  · exact lowerRow0_5_0 u
  · exact lowerRow0_5_1 u
  · exact lowerRow0_5_2 u
  · exact lowerRow0_5_3 u
  · exact lowerRow0_5_4 u
  · exact lowerRow0_5_5 u
  · exact lowerRow0_5_6 u
  · exact lowerRow0_5_7 u
  · exact lowerRow0_5_8 u
  · exact lowerRow0_5_9 u
  · exact lowerRow0_6_0 u
  · exact lowerRow0_6_1 u
  · exact lowerRow0_6_2 u
  · exact lowerRow0_6_3 u
  · exact lowerRow0_6_4 u
  · exact lowerRow0_6_5 u
  · exact lowerRow0_6_6 u
  · exact lowerRow0_6_7 u
  · exact lowerRow0_6_8 u
  · exact lowerRow0_6_9 u
  · exact lowerRow0_7_0 u
  · exact lowerRow0_7_1 u
  · exact lowerRow0_7_2 u
  · exact lowerRow0_7_3 u
  · exact lowerRow0_7_4 u
  · exact lowerRow0_7_5 u
  · exact lowerRow0_7_6 u
  · exact lowerRow0_7_7 u
  · exact lowerRow0_7_8 u
  · exact lowerRow0_7_9 u
  · exact lowerRow0_8_0 u
  · exact lowerRow0_8_1 u
  · exact lowerRow0_8_2 u
  · exact lowerRow0_8_3 u
  · exact lowerRow0_8_4 u
  · exact lowerRow0_8_5 u
  · exact lowerRow0_8_6 u
  · exact lowerRow0_8_7 u
  · exact lowerRow0_8_8 u
  · exact lowerRow0_8_9 u
  · exact lowerRow0_9_0 u
  · exact lowerRow0_9_1 u
  · exact lowerRow0_9_2 u
  · exact lowerRow0_9_3 u
  · exact lowerRow0_9_4 u
  · exact lowerRow0_9_5 u
  · exact lowerRow0_9_6 u
  · exact lowerRow0_9_7 u
  · exact lowerRow0_9_8 u
  · exact lowerRow0_9_9 u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLower1
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_0 (u : I) :
    lowerStage1 1 0 0 u = bEval 8 (fun l => (lowerPred 1 0 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_1 (u : I) :
    lowerStage1 1 0 1 u = bEval 8 (fun l => (lowerPred 1 0 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_2 (u : I) :
    lowerStage1 1 0 2 u = bEval 8 (fun l => (lowerPred 1 0 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_3 (u : I) :
    lowerStage1 1 0 3 u = bEval 8 (fun l => (lowerPred 1 0 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_4 (u : I) :
    lowerStage1 1 0 4 u = bEval 8 (fun l => (lowerPred 1 0 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_5 (u : I) :
    lowerStage1 1 0 5 u = bEval 8 (fun l => (lowerPred 1 0 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_6 (u : I) :
    lowerStage1 1 0 6 u = bEval 8 (fun l => (lowerPred 1 0 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_7 (u : I) :
    lowerStage1 1 0 7 u = bEval 8 (fun l => (lowerPred 1 0 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_8 (u : I) :
    lowerStage1 1 0 8 u = bEval 8 (fun l => (lowerPred 1 0 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_0_9 (u : I) :
    lowerStage1 1 0 9 u = bEval 8 (fun l => (lowerPred 1 0 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 0 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_0 (u : I) :
    lowerStage1 1 1 0 u = bEval 8 (fun l => (lowerPred 1 1 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_1 (u : I) :
    lowerStage1 1 1 1 u = bEval 8 (fun l => (lowerPred 1 1 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_2 (u : I) :
    lowerStage1 1 1 2 u = bEval 8 (fun l => (lowerPred 1 1 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_3 (u : I) :
    lowerStage1 1 1 3 u = bEval 8 (fun l => (lowerPred 1 1 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_4 (u : I) :
    lowerStage1 1 1 4 u = bEval 8 (fun l => (lowerPred 1 1 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_5 (u : I) :
    lowerStage1 1 1 5 u = bEval 8 (fun l => (lowerPred 1 1 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_6 (u : I) :
    lowerStage1 1 1 6 u = bEval 8 (fun l => (lowerPred 1 1 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_7 (u : I) :
    lowerStage1 1 1 7 u = bEval 8 (fun l => (lowerPred 1 1 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_8 (u : I) :
    lowerStage1 1 1 8 u = bEval 8 (fun l => (lowerPred 1 1 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_1_9 (u : I) :
    lowerStage1 1 1 9 u = bEval 8 (fun l => (lowerPred 1 1 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 1 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_0 (u : I) :
    lowerStage1 1 2 0 u = bEval 8 (fun l => (lowerPred 1 2 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_1 (u : I) :
    lowerStage1 1 2 1 u = bEval 8 (fun l => (lowerPred 1 2 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_2 (u : I) :
    lowerStage1 1 2 2 u = bEval 8 (fun l => (lowerPred 1 2 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_3 (u : I) :
    lowerStage1 1 2 3 u = bEval 8 (fun l => (lowerPred 1 2 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_4 (u : I) :
    lowerStage1 1 2 4 u = bEval 8 (fun l => (lowerPred 1 2 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_5 (u : I) :
    lowerStage1 1 2 5 u = bEval 8 (fun l => (lowerPred 1 2 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_6 (u : I) :
    lowerStage1 1 2 6 u = bEval 8 (fun l => (lowerPred 1 2 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_7 (u : I) :
    lowerStage1 1 2 7 u = bEval 8 (fun l => (lowerPred 1 2 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_8 (u : I) :
    lowerStage1 1 2 8 u = bEval 8 (fun l => (lowerPred 1 2 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_2_9 (u : I) :
    lowerStage1 1 2 9 u = bEval 8 (fun l => (lowerPred 1 2 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 2 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_0 (u : I) :
    lowerStage1 1 3 0 u = bEval 8 (fun l => (lowerPred 1 3 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_1 (u : I) :
    lowerStage1 1 3 1 u = bEval 8 (fun l => (lowerPred 1 3 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_2 (u : I) :
    lowerStage1 1 3 2 u = bEval 8 (fun l => (lowerPred 1 3 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_3 (u : I) :
    lowerStage1 1 3 3 u = bEval 8 (fun l => (lowerPred 1 3 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_4 (u : I) :
    lowerStage1 1 3 4 u = bEval 8 (fun l => (lowerPred 1 3 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_5 (u : I) :
    lowerStage1 1 3 5 u = bEval 8 (fun l => (lowerPred 1 3 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_6 (u : I) :
    lowerStage1 1 3 6 u = bEval 8 (fun l => (lowerPred 1 3 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_7 (u : I) :
    lowerStage1 1 3 7 u = bEval 8 (fun l => (lowerPred 1 3 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_8 (u : I) :
    lowerStage1 1 3 8 u = bEval 8 (fun l => (lowerPred 1 3 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_3_9 (u : I) :
    lowerStage1 1 3 9 u = bEval 8 (fun l => (lowerPred 1 3 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 3 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_0 (u : I) :
    lowerStage1 1 4 0 u = bEval 8 (fun l => (lowerPred 1 4 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_1 (u : I) :
    lowerStage1 1 4 1 u = bEval 8 (fun l => (lowerPred 1 4 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_2 (u : I) :
    lowerStage1 1 4 2 u = bEval 8 (fun l => (lowerPred 1 4 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_3 (u : I) :
    lowerStage1 1 4 3 u = bEval 8 (fun l => (lowerPred 1 4 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_4 (u : I) :
    lowerStage1 1 4 4 u = bEval 8 (fun l => (lowerPred 1 4 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_5 (u : I) :
    lowerStage1 1 4 5 u = bEval 8 (fun l => (lowerPred 1 4 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_6 (u : I) :
    lowerStage1 1 4 6 u = bEval 8 (fun l => (lowerPred 1 4 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_7 (u : I) :
    lowerStage1 1 4 7 u = bEval 8 (fun l => (lowerPred 1 4 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_8 (u : I) :
    lowerStage1 1 4 8 u = bEval 8 (fun l => (lowerPred 1 4 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_4_9 (u : I) :
    lowerStage1 1 4 9 u = bEval 8 (fun l => (lowerPred 1 4 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 4 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_0 (u : I) :
    lowerStage1 1 5 0 u = bEval 8 (fun l => (lowerPred 1 5 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_1 (u : I) :
    lowerStage1 1 5 1 u = bEval 8 (fun l => (lowerPred 1 5 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_2 (u : I) :
    lowerStage1 1 5 2 u = bEval 8 (fun l => (lowerPred 1 5 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_3 (u : I) :
    lowerStage1 1 5 3 u = bEval 8 (fun l => (lowerPred 1 5 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_4 (u : I) :
    lowerStage1 1 5 4 u = bEval 8 (fun l => (lowerPred 1 5 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_5 (u : I) :
    lowerStage1 1 5 5 u = bEval 8 (fun l => (lowerPred 1 5 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_6 (u : I) :
    lowerStage1 1 5 6 u = bEval 8 (fun l => (lowerPred 1 5 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_7 (u : I) :
    lowerStage1 1 5 7 u = bEval 8 (fun l => (lowerPred 1 5 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_8 (u : I) :
    lowerStage1 1 5 8 u = bEval 8 (fun l => (lowerPred 1 5 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_5_9 (u : I) :
    lowerStage1 1 5 9 u = bEval 8 (fun l => (lowerPred 1 5 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 5 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_0 (u : I) :
    lowerStage1 1 6 0 u = bEval 8 (fun l => (lowerPred 1 6 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_1 (u : I) :
    lowerStage1 1 6 1 u = bEval 8 (fun l => (lowerPred 1 6 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_2 (u : I) :
    lowerStage1 1 6 2 u = bEval 8 (fun l => (lowerPred 1 6 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_3 (u : I) :
    lowerStage1 1 6 3 u = bEval 8 (fun l => (lowerPred 1 6 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_4 (u : I) :
    lowerStage1 1 6 4 u = bEval 8 (fun l => (lowerPred 1 6 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_5 (u : I) :
    lowerStage1 1 6 5 u = bEval 8 (fun l => (lowerPred 1 6 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_6 (u : I) :
    lowerStage1 1 6 6 u = bEval 8 (fun l => (lowerPred 1 6 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_7 (u : I) :
    lowerStage1 1 6 7 u = bEval 8 (fun l => (lowerPred 1 6 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_8 (u : I) :
    lowerStage1 1 6 8 u = bEval 8 (fun l => (lowerPred 1 6 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_6_9 (u : I) :
    lowerStage1 1 6 9 u = bEval 8 (fun l => (lowerPred 1 6 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 6 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_0 (u : I) :
    lowerStage1 1 7 0 u = bEval 8 (fun l => (lowerPred 1 7 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_1 (u : I) :
    lowerStage1 1 7 1 u = bEval 8 (fun l => (lowerPred 1 7 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_2 (u : I) :
    lowerStage1 1 7 2 u = bEval 8 (fun l => (lowerPred 1 7 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_3 (u : I) :
    lowerStage1 1 7 3 u = bEval 8 (fun l => (lowerPred 1 7 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_4 (u : I) :
    lowerStage1 1 7 4 u = bEval 8 (fun l => (lowerPred 1 7 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_5 (u : I) :
    lowerStage1 1 7 5 u = bEval 8 (fun l => (lowerPred 1 7 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_6 (u : I) :
    lowerStage1 1 7 6 u = bEval 8 (fun l => (lowerPred 1 7 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_7 (u : I) :
    lowerStage1 1 7 7 u = bEval 8 (fun l => (lowerPred 1 7 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_8 (u : I) :
    lowerStage1 1 7 8 u = bEval 8 (fun l => (lowerPred 1 7 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_7_9 (u : I) :
    lowerStage1 1 7 9 u = bEval 8 (fun l => (lowerPred 1 7 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 7 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_0 (u : I) :
    lowerStage1 1 8 0 u = bEval 8 (fun l => (lowerPred 1 8 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_1 (u : I) :
    lowerStage1 1 8 1 u = bEval 8 (fun l => (lowerPred 1 8 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_2 (u : I) :
    lowerStage1 1 8 2 u = bEval 8 (fun l => (lowerPred 1 8 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_3 (u : I) :
    lowerStage1 1 8 3 u = bEval 8 (fun l => (lowerPred 1 8 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_4 (u : I) :
    lowerStage1 1 8 4 u = bEval 8 (fun l => (lowerPred 1 8 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_5 (u : I) :
    lowerStage1 1 8 5 u = bEval 8 (fun l => (lowerPred 1 8 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_6 (u : I) :
    lowerStage1 1 8 6 u = bEval 8 (fun l => (lowerPred 1 8 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_7 (u : I) :
    lowerStage1 1 8 7 u = bEval 8 (fun l => (lowerPred 1 8 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_8 (u : I) :
    lowerStage1 1 8 8 u = bEval 8 (fun l => (lowerPred 1 8 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_8_9 (u : I) :
    lowerStage1 1 8 9 u = bEval 8 (fun l => (lowerPred 1 8 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 8 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_0 (u : I) :
    lowerStage1 1 9 0 u = bEval 8 (fun l => (lowerPred 1 9 0 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 0 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_1 (u : I) :
    lowerStage1 1 9 1 u = bEval 8 (fun l => (lowerPred 1 9 1 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 1 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_2 (u : I) :
    lowerStage1 1 9 2 u = bEval 8 (fun l => (lowerPred 1 9 2 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 2 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_3 (u : I) :
    lowerStage1 1 9 3 u = bEval 8 (fun l => (lowerPred 1 9 3 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 3 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_4 (u : I) :
    lowerStage1 1 9 4 u = bEval 8 (fun l => (lowerPred 1 9 4 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 4 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_5 (u : I) :
    lowerStage1 1 9 5 u = bEval 8 (fun l => (lowerPred 1 9 5 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 5 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_6 (u : I) :
    lowerStage1 1 9 6 u = bEval 8 (fun l => (lowerPred 1 9 6 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 6 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_7 (u : I) :
    lowerStage1 1 9 7 u = bEval 8 (fun l => (lowerPred 1 9 7 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 7 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_8 (u : I) :
    lowerStage1 1 9 8 u = bEval 8 (fun l => (lowerPred 1 9 8 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 8 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerRow1_9_9 (u : I) :
    lowerStage1 1 9 9 u = bEval 8 (fun l => (lowerPred 1 9 9 l : ℝ) + 1) u := by
  rw [bEval_nat_power 8 (fun l => lowerPred 1 9 9 l) u]
  simp only [lowerStage1, lowerStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (lowerPred _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem lowerStage1_slice1 (j k : Fin 10) (u : I) :
    lowerStage1 1 j k u = bEval 8 (fun l => (lowerPred 1 j k l : ℝ) + 1) u := by
  fin_cases j <;> fin_cases k
  · exact lowerRow1_0_0 u
  · exact lowerRow1_0_1 u
  · exact lowerRow1_0_2 u
  · exact lowerRow1_0_3 u
  · exact lowerRow1_0_4 u
  · exact lowerRow1_0_5 u
  · exact lowerRow1_0_6 u
  · exact lowerRow1_0_7 u
  · exact lowerRow1_0_8 u
  · exact lowerRow1_0_9 u
  · exact lowerRow1_1_0 u
  · exact lowerRow1_1_1 u
  · exact lowerRow1_1_2 u
  · exact lowerRow1_1_3 u
  · exact lowerRow1_1_4 u
  · exact lowerRow1_1_5 u
  · exact lowerRow1_1_6 u
  · exact lowerRow1_1_7 u
  · exact lowerRow1_1_8 u
  · exact lowerRow1_1_9 u
  · exact lowerRow1_2_0 u
  · exact lowerRow1_2_1 u
  · exact lowerRow1_2_2 u
  · exact lowerRow1_2_3 u
  · exact lowerRow1_2_4 u
  · exact lowerRow1_2_5 u
  · exact lowerRow1_2_6 u
  · exact lowerRow1_2_7 u
  · exact lowerRow1_2_8 u
  · exact lowerRow1_2_9 u
  · exact lowerRow1_3_0 u
  · exact lowerRow1_3_1 u
  · exact lowerRow1_3_2 u
  · exact lowerRow1_3_3 u
  · exact lowerRow1_3_4 u
  · exact lowerRow1_3_5 u
  · exact lowerRow1_3_6 u
  · exact lowerRow1_3_7 u
  · exact lowerRow1_3_8 u
  · exact lowerRow1_3_9 u
  · exact lowerRow1_4_0 u
  · exact lowerRow1_4_1 u
  · exact lowerRow1_4_2 u
  · exact lowerRow1_4_3 u
  · exact lowerRow1_4_4 u
  · exact lowerRow1_4_5 u
  · exact lowerRow1_4_6 u
  · exact lowerRow1_4_7 u
  · exact lowerRow1_4_8 u
  · exact lowerRow1_4_9 u
  · exact lowerRow1_5_0 u
  · exact lowerRow1_5_1 u
  · exact lowerRow1_5_2 u
  · exact lowerRow1_5_3 u
  · exact lowerRow1_5_4 u
  · exact lowerRow1_5_5 u
  · exact lowerRow1_5_6 u
  · exact lowerRow1_5_7 u
  · exact lowerRow1_5_8 u
  · exact lowerRow1_5_9 u
  · exact lowerRow1_6_0 u
  · exact lowerRow1_6_1 u
  · exact lowerRow1_6_2 u
  · exact lowerRow1_6_3 u
  · exact lowerRow1_6_4 u
  · exact lowerRow1_6_5 u
  · exact lowerRow1_6_6 u
  · exact lowerRow1_6_7 u
  · exact lowerRow1_6_8 u
  · exact lowerRow1_6_9 u
  · exact lowerRow1_7_0 u
  · exact lowerRow1_7_1 u
  · exact lowerRow1_7_2 u
  · exact lowerRow1_7_3 u
  · exact lowerRow1_7_4 u
  · exact lowerRow1_7_5 u
  · exact lowerRow1_7_6 u
  · exact lowerRow1_7_7 u
  · exact lowerRow1_7_8 u
  · exact lowerRow1_7_9 u
  · exact lowerRow1_8_0 u
  · exact lowerRow1_8_1 u
  · exact lowerRow1_8_2 u
  · exact lowerRow1_8_3 u
  · exact lowerRow1_8_4 u
  · exact lowerRow1_8_5 u
  · exact lowerRow1_8_6 u
  · exact lowerRow1_8_7 u
  · exact lowerRow1_8_8 u
  · exact lowerRow1_8_9 u
  · exact lowerRow1_9_0 u
  · exact lowerRow1_9_1 u
  · exact lowerRow1_9_2 u
  · exact lowerRow1_9_3 u
  · exact lowerRow1_9_4 u
  · exact lowerRow1_9_5 u
  · exact lowerRow1_9_6 u
  · exact lowerRow1_9_7 u
  · exact lowerRow1_9_8 u
  · exact lowerRow1_9_9 u
end Erdos1017.EmptySatCornerHard
end
end
