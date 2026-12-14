import Conjectures.Erdos.P1017.Hard14

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_2_0 (w : I) :
    derivativeStage1 1 1 2 0 w = bEval 3 (fun o => (derivativePred 1 1 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_2_1 (w : I) :
    derivativeStage1 1 1 2 1 w = bEval 3 (fun o => (derivativePred 1 1 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_2_2 (w : I) :
    derivativeStage1 1 1 2 2 w = bEval 3 (fun o => (derivativePred 1 1 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_2_3 (w : I) :
    derivativeStage1 1 1 2 3 w = bEval 3 (fun o => (derivativePred 1 1 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_3_0 (w : I) :
    derivativeStage1 1 1 3 0 w = bEval 3 (fun o => (derivativePred 1 1 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_3_1 (w : I) :
    derivativeStage1 1 1 3 1 w = bEval 3 (fun o => (derivativePred 1 1 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_3_2 (w : I) :
    derivativeStage1 1 1 3 2 w = bEval 3 (fun o => (derivativePred 1 1 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_3_3 (w : I) :
    derivativeStage1 1 1 3 3 w = bEval 3 (fun o => (derivativePred 1 1 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_4_0 (w : I) :
    derivativeStage1 1 1 4 0 w = bEval 3 (fun o => (derivativePred 1 1 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_4_1 (w : I) :
    derivativeStage1 1 1 4 1 w = bEval 3 (fun o => (derivativePred 1 1 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_4_2 (w : I) :
    derivativeStage1 1 1 4 2 w = bEval 3 (fun o => (derivativePred 1 1 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_1_4_3 (w : I) :
    derivativeStage1 1 1 4 3 w = bEval 3 (fun o => (derivativePred 1 1 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 1 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_0_0 (w : I) :
    derivativeStage1 1 2 0 0 w = bEval 3 (fun o => (derivativePred 1 2 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_0_1 (w : I) :
    derivativeStage1 1 2 0 1 w = bEval 3 (fun o => (derivativePred 1 2 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_0_2 (w : I) :
    derivativeStage1 1 2 0 2 w = bEval 3 (fun o => (derivativePred 1 2 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_0_3 (w : I) :
    derivativeStage1 1 2 0 3 w = bEval 3 (fun o => (derivativePred 1 2 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_1_0 (w : I) :
    derivativeStage1 1 2 1 0 w = bEval 3 (fun o => (derivativePred 1 2 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_1_1 (w : I) :
    derivativeStage1 1 2 1 1 w = bEval 3 (fun o => (derivativePred 1 2 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_1_2 (w : I) :
    derivativeStage1 1 2 1 2 w = bEval 3 (fun o => (derivativePred 1 2 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_1_3 (w : I) :
    derivativeStage1 1 2 1 3 w = bEval 3 (fun o => (derivativePred 1 2 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_2_0 (w : I) :
    derivativeStage1 1 2 2 0 w = bEval 3 (fun o => (derivativePred 1 2 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_2_1 (w : I) :
    derivativeStage1 1 2 2 1 w = bEval 3 (fun o => (derivativePred 1 2 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_2_2 (w : I) :
    derivativeStage1 1 2 2 2 w = bEval 3 (fun o => (derivativePred 1 2 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_2_3 (w : I) :
    derivativeStage1 1 2 2 3 w = bEval 3 (fun o => (derivativePred 1 2 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_3_0 (w : I) :
    derivativeStage1 1 2 3 0 w = bEval 3 (fun o => (derivativePred 1 2 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_3_1 (w : I) :
    derivativeStage1 1 2 3 1 w = bEval 3 (fun o => (derivativePred 1 2 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_3_2 (w : I) :
    derivativeStage1 1 2 3 2 w = bEval 3 (fun o => (derivativePred 1 2 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_3_3 (w : I) :
    derivativeStage1 1 2 3 3 w = bEval 3 (fun o => (derivativePred 1 2 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_4_0 (w : I) :
    derivativeStage1 1 2 4 0 w = bEval 3 (fun o => (derivativePred 1 2 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_4_1 (w : I) :
    derivativeStage1 1 2 4 1 w = bEval 3 (fun o => (derivativePred 1 2 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_4_2 (w : I) :
    derivativeStage1 1 2 4 2 w = bEval 3 (fun o => (derivativePred 1 2 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_2_4_3 (w : I) :
    derivativeStage1 1 2 4 3 w = bEval 3 (fun o => (derivativePred 1 2 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 2 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_0_0 (w : I) :
    derivativeStage1 1 3 0 0 w = bEval 3 (fun o => (derivativePred 1 3 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_0_1 (w : I) :
    derivativeStage1 1 3 0 1 w = bEval 3 (fun o => (derivativePred 1 3 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_0_2 (w : I) :
    derivativeStage1 1 3 0 2 w = bEval 3 (fun o => (derivativePred 1 3 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_0_3 (w : I) :
    derivativeStage1 1 3 0 3 w = bEval 3 (fun o => (derivativePred 1 3 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_1_0 (w : I) :
    derivativeStage1 1 3 1 0 w = bEval 3 (fun o => (derivativePred 1 3 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_1_1 (w : I) :
    derivativeStage1 1 3 1 1 w = bEval 3 (fun o => (derivativePred 1 3 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_1_2 (w : I) :
    derivativeStage1 1 3 1 2 w = bEval 3 (fun o => (derivativePred 1 3 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_1_3 (w : I) :
    derivativeStage1 1 3 1 3 w = bEval 3 (fun o => (derivativePred 1 3 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_2_0 (w : I) :
    derivativeStage1 1 3 2 0 w = bEval 3 (fun o => (derivativePred 1 3 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_2_1 (w : I) :
    derivativeStage1 1 3 2 1 w = bEval 3 (fun o => (derivativePred 1 3 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_2_2 (w : I) :
    derivativeStage1 1 3 2 2 w = bEval 3 (fun o => (derivativePred 1 3 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_2_3 (w : I) :
    derivativeStage1 1 3 2 3 w = bEval 3 (fun o => (derivativePred 1 3 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_3_0 (w : I) :
    derivativeStage1 1 3 3 0 w = bEval 3 (fun o => (derivativePred 1 3 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_3_1 (w : I) :
    derivativeStage1 1 3 3 1 w = bEval 3 (fun o => (derivativePred 1 3 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_3_2 (w : I) :
    derivativeStage1 1 3 3 2 w = bEval 3 (fun o => (derivativePred 1 3 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_3_3 (w : I) :
    derivativeStage1 1 3 3 3 w = bEval 3 (fun o => (derivativePred 1 3 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_4_0 (w : I) :
    derivativeStage1 1 3 4 0 w = bEval 3 (fun o => (derivativePred 1 3 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_4_1 (w : I) :
    derivativeStage1 1 3 4 1 w = bEval 3 (fun o => (derivativePred 1 3 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_4_2 (w : I) :
    derivativeStage1 1 3 4 2 w = bEval 3 (fun o => (derivativePred 1 3 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_3_4_3 (w : I) :
    derivativeStage1 1 3 4 3 w = bEval 3 (fun o => (derivativePred 1 3 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 3 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_0_0 (w : I) :
    derivativeStage1 1 4 0 0 w = bEval 3 (fun o => (derivativePred 1 4 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_0_1 (w : I) :
    derivativeStage1 1 4 0 1 w = bEval 3 (fun o => (derivativePred 1 4 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_0_2 (w : I) :
    derivativeStage1 1 4 0 2 w = bEval 3 (fun o => (derivativePred 1 4 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_0_3 (w : I) :
    derivativeStage1 1 4 0 3 w = bEval 3 (fun o => (derivativePred 1 4 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_1_0 (w : I) :
    derivativeStage1 1 4 1 0 w = bEval 3 (fun o => (derivativePred 1 4 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_1_1 (w : I) :
    derivativeStage1 1 4 1 1 w = bEval 3 (fun o => (derivativePred 1 4 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_1_2 (w : I) :
    derivativeStage1 1 4 1 2 w = bEval 3 (fun o => (derivativePred 1 4 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_1_3 (w : I) :
    derivativeStage1 1 4 1 3 w = bEval 3 (fun o => (derivativePred 1 4 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_2_0 (w : I) :
    derivativeStage1 1 4 2 0 w = bEval 3 (fun o => (derivativePred 1 4 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_2_1 (w : I) :
    derivativeStage1 1 4 2 1 w = bEval 3 (fun o => (derivativePred 1 4 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_2_2 (w : I) :
    derivativeStage1 1 4 2 2 w = bEval 3 (fun o => (derivativePred 1 4 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_2_3 (w : I) :
    derivativeStage1 1 4 2 3 w = bEval 3 (fun o => (derivativePred 1 4 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_3_0 (w : I) :
    derivativeStage1 1 4 3 0 w = bEval 3 (fun o => (derivativePred 1 4 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_3_1 (w : I) :
    derivativeStage1 1 4 3 1 w = bEval 3 (fun o => (derivativePred 1 4 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_3_2 (w : I) :
    derivativeStage1 1 4 3 2 w = bEval 3 (fun o => (derivativePred 1 4 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_3_3 (w : I) :
    derivativeStage1 1 4 3 3 w = bEval 3 (fun o => (derivativePred 1 4 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_4_0 (w : I) :
    derivativeStage1 1 4 4 0 w = bEval 3 (fun o => (derivativePred 1 4 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_4_1 (w : I) :
    derivativeStage1 1 4 4 1 w = bEval 3 (fun o => (derivativePred 1 4 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_4_2 (w : I) :
    derivativeStage1 1 4 4 2 w = bEval 3 (fun o => (derivativePred 1 4 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow1_4_4_3 (w : I) :
    derivativeStage1 1 4 4 3 w = bEval 3 (fun o => (derivativePred 1 4 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 1 4 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_0_0 (w : I) :
    derivativeStage1 2 0 0 0 w = bEval 3 (fun o => (derivativePred 2 0 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_0_1 (w : I) :
    derivativeStage1 2 0 0 1 w = bEval 3 (fun o => (derivativePred 2 0 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_0_2 (w : I) :
    derivativeStage1 2 0 0 2 w = bEval 3 (fun o => (derivativePred 2 0 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_0_3 (w : I) :
    derivativeStage1 2 0 0 3 w = bEval 3 (fun o => (derivativePred 2 0 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_1_0 (w : I) :
    derivativeStage1 2 0 1 0 w = bEval 3 (fun o => (derivativePred 2 0 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_1_1 (w : I) :
    derivativeStage1 2 0 1 1 w = bEval 3 (fun o => (derivativePred 2 0 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_1_2 (w : I) :
    derivativeStage1 2 0 1 2 w = bEval 3 (fun o => (derivativePred 2 0 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_1_3 (w : I) :
    derivativeStage1 2 0 1 3 w = bEval 3 (fun o => (derivativePred 2 0 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_2_0 (w : I) :
    derivativeStage1 2 0 2 0 w = bEval 3 (fun o => (derivativePred 2 0 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_2_1 (w : I) :
    derivativeStage1 2 0 2 1 w = bEval 3 (fun o => (derivativePred 2 0 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_2_2 (w : I) :
    derivativeStage1 2 0 2 2 w = bEval 3 (fun o => (derivativePred 2 0 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_2_3 (w : I) :
    derivativeStage1 2 0 2 3 w = bEval 3 (fun o => (derivativePred 2 0 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_3_0 (w : I) :
    derivativeStage1 2 0 3 0 w = bEval 3 (fun o => (derivativePred 2 0 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_3_1 (w : I) :
    derivativeStage1 2 0 3 1 w = bEval 3 (fun o => (derivativePred 2 0 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_3_2 (w : I) :
    derivativeStage1 2 0 3 2 w = bEval 3 (fun o => (derivativePred 2 0 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_3_3 (w : I) :
    derivativeStage1 2 0 3 3 w = bEval 3 (fun o => (derivativePred 2 0 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_4_0 (w : I) :
    derivativeStage1 2 0 4 0 w = bEval 3 (fun o => (derivativePred 2 0 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_4_1 (w : I) :
    derivativeStage1 2 0 4 1 w = bEval 3 (fun o => (derivativePred 2 0 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_4_2 (w : I) :
    derivativeStage1 2 0 4 2 w = bEval 3 (fun o => (derivativePred 2 0 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_0_4_3 (w : I) :
    derivativeStage1 2 0 4 3 w = bEval 3 (fun o => (derivativePred 2 0 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 0 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_0_0 (w : I) :
    derivativeStage1 2 1 0 0 w = bEval 3 (fun o => (derivativePred 2 1 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_0_1 (w : I) :
    derivativeStage1 2 1 0 1 w = bEval 3 (fun o => (derivativePred 2 1 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_0_2 (w : I) :
    derivativeStage1 2 1 0 2 w = bEval 3 (fun o => (derivativePred 2 1 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_0_3 (w : I) :
    derivativeStage1 2 1 0 3 w = bEval 3 (fun o => (derivativePred 2 1 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_1_0 (w : I) :
    derivativeStage1 2 1 1 0 w = bEval 3 (fun o => (derivativePred 2 1 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_1_1 (w : I) :
    derivativeStage1 2 1 1 1 w = bEval 3 (fun o => (derivativePred 2 1 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_1_2 (w : I) :
    derivativeStage1 2 1 1 2 w = bEval 3 (fun o => (derivativePred 2 1 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_1_3 (w : I) :
    derivativeStage1 2 1 1 3 w = bEval 3 (fun o => (derivativePred 2 1 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_2_0 (w : I) :
    derivativeStage1 2 1 2 0 w = bEval 3 (fun o => (derivativePred 2 1 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_2_1 (w : I) :
    derivativeStage1 2 1 2 1 w = bEval 3 (fun o => (derivativePred 2 1 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_2_2 (w : I) :
    derivativeStage1 2 1 2 2 w = bEval 3 (fun o => (derivativePred 2 1 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_2_3 (w : I) :
    derivativeStage1 2 1 2 3 w = bEval 3 (fun o => (derivativePred 2 1 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_3_0 (w : I) :
    derivativeStage1 2 1 3 0 w = bEval 3 (fun o => (derivativePred 2 1 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_3_1 (w : I) :
    derivativeStage1 2 1 3 1 w = bEval 3 (fun o => (derivativePred 2 1 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_3_2 (w : I) :
    derivativeStage1 2 1 3 2 w = bEval 3 (fun o => (derivativePred 2 1 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_3_3 (w : I) :
    derivativeStage1 2 1 3 3 w = bEval 3 (fun o => (derivativePred 2 1 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_4_0 (w : I) :
    derivativeStage1 2 1 4 0 w = bEval 3 (fun o => (derivativePred 2 1 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_4_1 (w : I) :
    derivativeStage1 2 1 4 1 w = bEval 3 (fun o => (derivativePred 2 1 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_4_2 (w : I) :
    derivativeStage1 2 1 4 2 w = bEval 3 (fun o => (derivativePred 2 1 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_1_4_3 (w : I) :
    derivativeStage1 2 1 4 3 w = bEval 3 (fun o => (derivativePred 2 1 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 1 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_0_0 (w : I) :
    derivativeStage1 2 2 0 0 w = bEval 3 (fun o => (derivativePred 2 2 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_0_1 (w : I) :
    derivativeStage1 2 2 0 1 w = bEval 3 (fun o => (derivativePred 2 2 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_0_2 (w : I) :
    derivativeStage1 2 2 0 2 w = bEval 3 (fun o => (derivativePred 2 2 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_0_3 (w : I) :
    derivativeStage1 2 2 0 3 w = bEval 3 (fun o => (derivativePred 2 2 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_1_0 (w : I) :
    derivativeStage1 2 2 1 0 w = bEval 3 (fun o => (derivativePred 2 2 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_1_1 (w : I) :
    derivativeStage1 2 2 1 1 w = bEval 3 (fun o => (derivativePred 2 2 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_1_2 (w : I) :
    derivativeStage1 2 2 1 2 w = bEval 3 (fun o => (derivativePred 2 2 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_1_3 (w : I) :
    derivativeStage1 2 2 1 3 w = bEval 3 (fun o => (derivativePred 2 2 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_2_0 (w : I) :
    derivativeStage1 2 2 2 0 w = bEval 3 (fun o => (derivativePred 2 2 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_2_1 (w : I) :
    derivativeStage1 2 2 2 1 w = bEval 3 (fun o => (derivativePred 2 2 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_2_2 (w : I) :
    derivativeStage1 2 2 2 2 w = bEval 3 (fun o => (derivativePred 2 2 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_2_3 (w : I) :
    derivativeStage1 2 2 2 3 w = bEval 3 (fun o => (derivativePred 2 2 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_3_0 (w : I) :
    derivativeStage1 2 2 3 0 w = bEval 3 (fun o => (derivativePred 2 2 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_3_1 (w : I) :
    derivativeStage1 2 2 3 1 w = bEval 3 (fun o => (derivativePred 2 2 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_3_2 (w : I) :
    derivativeStage1 2 2 3 2 w = bEval 3 (fun o => (derivativePred 2 2 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_3_3 (w : I) :
    derivativeStage1 2 2 3 3 w = bEval 3 (fun o => (derivativePred 2 2 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_4_0 (w : I) :
    derivativeStage1 2 2 4 0 w = bEval 3 (fun o => (derivativePred 2 2 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_4_1 (w : I) :
    derivativeStage1 2 2 4 1 w = bEval 3 (fun o => (derivativePred 2 2 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_4_2 (w : I) :
    derivativeStage1 2 2 4 2 w = bEval 3 (fun o => (derivativePred 2 2 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_2_4_3 (w : I) :
    derivativeStage1 2 2 4 3 w = bEval 3 (fun o => (derivativePred 2 2 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 2 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_0_0 (w : I) :
    derivativeStage1 2 3 0 0 w = bEval 3 (fun o => (derivativePred 2 3 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_0_1 (w : I) :
    derivativeStage1 2 3 0 1 w = bEval 3 (fun o => (derivativePred 2 3 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_0_2 (w : I) :
    derivativeStage1 2 3 0 2 w = bEval 3 (fun o => (derivativePred 2 3 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_0_3 (w : I) :
    derivativeStage1 2 3 0 3 w = bEval 3 (fun o => (derivativePred 2 3 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_1_0 (w : I) :
    derivativeStage1 2 3 1 0 w = bEval 3 (fun o => (derivativePred 2 3 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_1_1 (w : I) :
    derivativeStage1 2 3 1 1 w = bEval 3 (fun o => (derivativePred 2 3 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_1_2 (w : I) :
    derivativeStage1 2 3 1 2 w = bEval 3 (fun o => (derivativePred 2 3 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_1_3 (w : I) :
    derivativeStage1 2 3 1 3 w = bEval 3 (fun o => (derivativePred 2 3 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_2_0 (w : I) :
    derivativeStage1 2 3 2 0 w = bEval 3 (fun o => (derivativePred 2 3 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_2_1 (w : I) :
    derivativeStage1 2 3 2 1 w = bEval 3 (fun o => (derivativePred 2 3 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_2_2 (w : I) :
    derivativeStage1 2 3 2 2 w = bEval 3 (fun o => (derivativePred 2 3 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_2_3 (w : I) :
    derivativeStage1 2 3 2 3 w = bEval 3 (fun o => (derivativePred 2 3 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_3_0 (w : I) :
    derivativeStage1 2 3 3 0 w = bEval 3 (fun o => (derivativePred 2 3 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_3_1 (w : I) :
    derivativeStage1 2 3 3 1 w = bEval 3 (fun o => (derivativePred 2 3 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_3_2 (w : I) :
    derivativeStage1 2 3 3 2 w = bEval 3 (fun o => (derivativePred 2 3 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_3_3 (w : I) :
    derivativeStage1 2 3 3 3 w = bEval 3 (fun o => (derivativePred 2 3 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_4_0 (w : I) :
    derivativeStage1 2 3 4 0 w = bEval 3 (fun o => (derivativePred 2 3 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_4_1 (w : I) :
    derivativeStage1 2 3 4 1 w = bEval 3 (fun o => (derivativePred 2 3 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_4_2 (w : I) :
    derivativeStage1 2 3 4 2 w = bEval 3 (fun o => (derivativePred 2 3 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_3_4_3 (w : I) :
    derivativeStage1 2 3 4 3 w = bEval 3 (fun o => (derivativePred 2 3 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 3 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_0_0 (w : I) :
    derivativeStage1 2 4 0 0 w = bEval 3 (fun o => (derivativePred 2 4 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_0_1 (w : I) :
    derivativeStage1 2 4 0 1 w = bEval 3 (fun o => (derivativePred 2 4 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_0_2 (w : I) :
    derivativeStage1 2 4 0 2 w = bEval 3 (fun o => (derivativePred 2 4 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_0_3 (w : I) :
    derivativeStage1 2 4 0 3 w = bEval 3 (fun o => (derivativePred 2 4 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_1_0 (w : I) :
    derivativeStage1 2 4 1 0 w = bEval 3 (fun o => (derivativePred 2 4 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_1_1 (w : I) :
    derivativeStage1 2 4 1 1 w = bEval 3 (fun o => (derivativePred 2 4 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_1_2 (w : I) :
    derivativeStage1 2 4 1 2 w = bEval 3 (fun o => (derivativePred 2 4 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_1_3 (w : I) :
    derivativeStage1 2 4 1 3 w = bEval 3 (fun o => (derivativePred 2 4 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_2_0 (w : I) :
    derivativeStage1 2 4 2 0 w = bEval 3 (fun o => (derivativePred 2 4 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_2_1 (w : I) :
    derivativeStage1 2 4 2 1 w = bEval 3 (fun o => (derivativePred 2 4 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_2_2 (w : I) :
    derivativeStage1 2 4 2 2 w = bEval 3 (fun o => (derivativePred 2 4 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_2_3 (w : I) :
    derivativeStage1 2 4 2 3 w = bEval 3 (fun o => (derivativePred 2 4 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_3_0 (w : I) :
    derivativeStage1 2 4 3 0 w = bEval 3 (fun o => (derivativePred 2 4 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_3_1 (w : I) :
    derivativeStage1 2 4 3 1 w = bEval 3 (fun o => (derivativePred 2 4 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_3_2 (w : I) :
    derivativeStage1 2 4 3 2 w = bEval 3 (fun o => (derivativePred 2 4 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_3_3 (w : I) :
    derivativeStage1 2 4 3 3 w = bEval 3 (fun o => (derivativePred 2 4 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_4_0 (w : I) :
    derivativeStage1 2 4 4 0 w = bEval 3 (fun o => (derivativePred 2 4 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_4_1 (w : I) :
    derivativeStage1 2 4 4 1 w = bEval 3 (fun o => (derivativePred 2 4 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_4_2 (w : I) :
    derivativeStage1 2 4 4 2 w = bEval 3 (fun o => (derivativePred 2 4 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow2_4_4_3 (w : I) :
    derivativeStage1 2 4 4 3 w = bEval 3 (fun o => (derivativePred 2 4 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 2 4 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_0_0 (w : I) :
    derivativeStage1 3 0 0 0 w = bEval 3 (fun o => (derivativePred 3 0 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_0_1 (w : I) :
    derivativeStage1 3 0 0 1 w = bEval 3 (fun o => (derivativePred 3 0 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_0_2 (w : I) :
    derivativeStage1 3 0 0 2 w = bEval 3 (fun o => (derivativePred 3 0 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_0_3 (w : I) :
    derivativeStage1 3 0 0 3 w = bEval 3 (fun o => (derivativePred 3 0 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_1_0 (w : I) :
    derivativeStage1 3 0 1 0 w = bEval 3 (fun o => (derivativePred 3 0 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_1_1 (w : I) :
    derivativeStage1 3 0 1 1 w = bEval 3 (fun o => (derivativePred 3 0 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_1_2 (w : I) :
    derivativeStage1 3 0 1 2 w = bEval 3 (fun o => (derivativePred 3 0 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_1_3 (w : I) :
    derivativeStage1 3 0 1 3 w = bEval 3 (fun o => (derivativePred 3 0 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_2_0 (w : I) :
    derivativeStage1 3 0 2 0 w = bEval 3 (fun o => (derivativePred 3 0 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_2_1 (w : I) :
    derivativeStage1 3 0 2 1 w = bEval 3 (fun o => (derivativePred 3 0 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_2_2 (w : I) :
    derivativeStage1 3 0 2 2 w = bEval 3 (fun o => (derivativePred 3 0 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_2_3 (w : I) :
    derivativeStage1 3 0 2 3 w = bEval 3 (fun o => (derivativePred 3 0 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_3_0 (w : I) :
    derivativeStage1 3 0 3 0 w = bEval 3 (fun o => (derivativePred 3 0 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_3_1 (w : I) :
    derivativeStage1 3 0 3 1 w = bEval 3 (fun o => (derivativePred 3 0 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_3_2 (w : I) :
    derivativeStage1 3 0 3 2 w = bEval 3 (fun o => (derivativePred 3 0 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_3_3 (w : I) :
    derivativeStage1 3 0 3 3 w = bEval 3 (fun o => (derivativePred 3 0 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_4_0 (w : I) :
    derivativeStage1 3 0 4 0 w = bEval 3 (fun o => (derivativePred 3 0 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_4_1 (w : I) :
    derivativeStage1 3 0 4 1 w = bEval 3 (fun o => (derivativePred 3 0 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_4_2 (w : I) :
    derivativeStage1 3 0 4 2 w = bEval 3 (fun o => (derivativePred 3 0 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_0_4_3 (w : I) :
    derivativeStage1 3 0 4 3 w = bEval 3 (fun o => (derivativePred 3 0 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 0 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardDerivative
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_0_0 (w : I) :
    derivativeStage1 3 1 0 0 w = bEval 3 (fun o => (derivativePred 3 1 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_0_1 (w : I) :
    derivativeStage1 3 1 0 1 w = bEval 3 (fun o => (derivativePred 3 1 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_0_2 (w : I) :
    derivativeStage1 3 1 0 2 w = bEval 3 (fun o => (derivativePred 3 1 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_0_3 (w : I) :
    derivativeStage1 3 1 0 3 w = bEval 3 (fun o => (derivativePred 3 1 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_1_0 (w : I) :
    derivativeStage1 3 1 1 0 w = bEval 3 (fun o => (derivativePred 3 1 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_1_1 (w : I) :
    derivativeStage1 3 1 1 1 w = bEval 3 (fun o => (derivativePred 3 1 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_1_2 (w : I) :
    derivativeStage1 3 1 1 2 w = bEval 3 (fun o => (derivativePred 3 1 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_1_3 (w : I) :
    derivativeStage1 3 1 1 3 w = bEval 3 (fun o => (derivativePred 3 1 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_2_0 (w : I) :
    derivativeStage1 3 1 2 0 w = bEval 3 (fun o => (derivativePred 3 1 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_2_1 (w : I) :
    derivativeStage1 3 1 2 1 w = bEval 3 (fun o => (derivativePred 3 1 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_2_2 (w : I) :
    derivativeStage1 3 1 2 2 w = bEval 3 (fun o => (derivativePred 3 1 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_2_3 (w : I) :
    derivativeStage1 3 1 2 3 w = bEval 3 (fun o => (derivativePred 3 1 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_3_0 (w : I) :
    derivativeStage1 3 1 3 0 w = bEval 3 (fun o => (derivativePred 3 1 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_3_1 (w : I) :
    derivativeStage1 3 1 3 1 w = bEval 3 (fun o => (derivativePred 3 1 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_3_2 (w : I) :
    derivativeStage1 3 1 3 2 w = bEval 3 (fun o => (derivativePred 3 1 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_3_3 (w : I) :
    derivativeStage1 3 1 3 3 w = bEval 3 (fun o => (derivativePred 3 1 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_4_0 (w : I) :
    derivativeStage1 3 1 4 0 w = bEval 3 (fun o => (derivativePred 3 1 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_4_1 (w : I) :
    derivativeStage1 3 1 4 1 w = bEval 3 (fun o => (derivativePred 3 1 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_4_2 (w : I) :
    derivativeStage1 3 1 4 2 w = bEval 3 (fun o => (derivativePred 3 1 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_1_4_3 (w : I) :
    derivativeStage1 3 1 4 3 w = bEval 3 (fun o => (derivativePred 3 1 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 1 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_0_0 (w : I) :
    derivativeStage1 3 2 0 0 w = bEval 3 (fun o => (derivativePred 3 2 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_0_1 (w : I) :
    derivativeStage1 3 2 0 1 w = bEval 3 (fun o => (derivativePred 3 2 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_0_2 (w : I) :
    derivativeStage1 3 2 0 2 w = bEval 3 (fun o => (derivativePred 3 2 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_0_3 (w : I) :
    derivativeStage1 3 2 0 3 w = bEval 3 (fun o => (derivativePred 3 2 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_1_0 (w : I) :
    derivativeStage1 3 2 1 0 w = bEval 3 (fun o => (derivativePred 3 2 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_1_1 (w : I) :
    derivativeStage1 3 2 1 1 w = bEval 3 (fun o => (derivativePred 3 2 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_1_2 (w : I) :
    derivativeStage1 3 2 1 2 w = bEval 3 (fun o => (derivativePred 3 2 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_1_3 (w : I) :
    derivativeStage1 3 2 1 3 w = bEval 3 (fun o => (derivativePred 3 2 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_2_0 (w : I) :
    derivativeStage1 3 2 2 0 w = bEval 3 (fun o => (derivativePred 3 2 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_2_1 (w : I) :
    derivativeStage1 3 2 2 1 w = bEval 3 (fun o => (derivativePred 3 2 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_2_2 (w : I) :
    derivativeStage1 3 2 2 2 w = bEval 3 (fun o => (derivativePred 3 2 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_2_3 (w : I) :
    derivativeStage1 3 2 2 3 w = bEval 3 (fun o => (derivativePred 3 2 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
