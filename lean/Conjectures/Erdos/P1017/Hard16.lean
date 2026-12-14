import Conjectures.Erdos.P1017.Hard15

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
theorem derivativeRow3_2_3_0 (w : I) :
    derivativeStage1 3 2 3 0 w = bEval 3 (fun o => (derivativePred 3 2 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_3_1 (w : I) :
    derivativeStage1 3 2 3 1 w = bEval 3 (fun o => (derivativePred 3 2 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_3_2 (w : I) :
    derivativeStage1 3 2 3 2 w = bEval 3 (fun o => (derivativePred 3 2 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_3_3 (w : I) :
    derivativeStage1 3 2 3 3 w = bEval 3 (fun o => (derivativePred 3 2 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_4_0 (w : I) :
    derivativeStage1 3 2 4 0 w = bEval 3 (fun o => (derivativePred 3 2 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_4_1 (w : I) :
    derivativeStage1 3 2 4 1 w = bEval 3 (fun o => (derivativePred 3 2 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_4_2 (w : I) :
    derivativeStage1 3 2 4 2 w = bEval 3 (fun o => (derivativePred 3 2 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_2_4_3 (w : I) :
    derivativeStage1 3 2 4 3 w = bEval 3 (fun o => (derivativePred 3 2 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 2 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_0_0 (w : I) :
    derivativeStage1 3 3 0 0 w = bEval 3 (fun o => (derivativePred 3 3 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_0_1 (w : I) :
    derivativeStage1 3 3 0 1 w = bEval 3 (fun o => (derivativePred 3 3 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_0_2 (w : I) :
    derivativeStage1 3 3 0 2 w = bEval 3 (fun o => (derivativePred 3 3 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_0_3 (w : I) :
    derivativeStage1 3 3 0 3 w = bEval 3 (fun o => (derivativePred 3 3 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 0 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_1_0 (w : I) :
    derivativeStage1 3 3 1 0 w = bEval 3 (fun o => (derivativePred 3 3 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_1_1 (w : I) :
    derivativeStage1 3 3 1 1 w = bEval 3 (fun o => (derivativePred 3 3 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_1_2 (w : I) :
    derivativeStage1 3 3 1 2 w = bEval 3 (fun o => (derivativePred 3 3 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_1_3 (w : I) :
    derivativeStage1 3 3 1 3 w = bEval 3 (fun o => (derivativePred 3 3 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_2_0 (w : I) :
    derivativeStage1 3 3 2 0 w = bEval 3 (fun o => (derivativePred 3 3 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_2_1 (w : I) :
    derivativeStage1 3 3 2 1 w = bEval 3 (fun o => (derivativePred 3 3 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_2_2 (w : I) :
    derivativeStage1 3 3 2 2 w = bEval 3 (fun o => (derivativePred 3 3 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_2_3 (w : I) :
    derivativeStage1 3 3 2 3 w = bEval 3 (fun o => (derivativePred 3 3 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_3_0 (w : I) :
    derivativeStage1 3 3 3 0 w = bEval 3 (fun o => (derivativePred 3 3 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_3_1 (w : I) :
    derivativeStage1 3 3 3 1 w = bEval 3 (fun o => (derivativePred 3 3 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_3_2 (w : I) :
    derivativeStage1 3 3 3 2 w = bEval 3 (fun o => (derivativePred 3 3 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_3_3 (w : I) :
    derivativeStage1 3 3 3 3 w = bEval 3 (fun o => (derivativePred 3 3 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_4_0 (w : I) :
    derivativeStage1 3 3 4 0 w = bEval 3 (fun o => (derivativePred 3 3 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_4_1 (w : I) :
    derivativeStage1 3 3 4 1 w = bEval 3 (fun o => (derivativePred 3 3 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_4_2 (w : I) :
    derivativeStage1 3 3 4 2 w = bEval 3 (fun o => (derivativePred 3 3 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_3_4_3 (w : I) :
    derivativeStage1 3 3 4 3 w = bEval 3 (fun o => (derivativePred 3 3 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 3 4 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_0_0 (w : I) :
    derivativeStage1 3 4 0 0 w = bEval 3 (fun o => (derivativePred 3 4 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 0 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_0_1 (w : I) :
    derivativeStage1 3 4 0 1 w = bEval 3 (fun o => (derivativePred 3 4 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 0 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_0_2 (w : I) :
    derivativeStage1 3 4 0 2 w = bEval 3 (fun o => (derivativePred 3 4 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 0 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_0_3 (w : I) :
    derivativeStage1 3 4 0 3 w = bEval 3 (fun o => (derivativePred 3 4 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 0 3 o) w]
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
theorem derivativeRow3_4_1_0 (w : I) :
    derivativeStage1 3 4 1 0 w = bEval 3 (fun o => (derivativePred 3 4 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 1 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_1_1 (w : I) :
    derivativeStage1 3 4 1 1 w = bEval 3 (fun o => (derivativePred 3 4 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 1 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_1_2 (w : I) :
    derivativeStage1 3 4 1 2 w = bEval 3 (fun o => (derivativePred 3 4 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 1 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_1_3 (w : I) :
    derivativeStage1 3 4 1 3 w = bEval 3 (fun o => (derivativePred 3 4 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 1 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_2_0 (w : I) :
    derivativeStage1 3 4 2 0 w = bEval 3 (fun o => (derivativePred 3 4 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 2 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_2_1 (w : I) :
    derivativeStage1 3 4 2 1 w = bEval 3 (fun o => (derivativePred 3 4 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 2 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_2_2 (w : I) :
    derivativeStage1 3 4 2 2 w = bEval 3 (fun o => (derivativePred 3 4 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 2 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_2_3 (w : I) :
    derivativeStage1 3 4 2 3 w = bEval 3 (fun o => (derivativePred 3 4 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 2 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_3_0 (w : I) :
    derivativeStage1 3 4 3 0 w = bEval 3 (fun o => (derivativePred 3 4 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 3 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_3_1 (w : I) :
    derivativeStage1 3 4 3 1 w = bEval 3 (fun o => (derivativePred 3 4 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 3 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_3_2 (w : I) :
    derivativeStage1 3 4 3 2 w = bEval 3 (fun o => (derivativePred 3 4 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 3 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_3_3 (w : I) :
    derivativeStage1 3 4 3 3 w = bEval 3 (fun o => (derivativePred 3 4 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 3 3 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_4_0 (w : I) :
    derivativeStage1 3 4 4 0 w = bEval 3 (fun o => (derivativePred 3 4 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 4 0 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_4_1 (w : I) :
    derivativeStage1 3 4 4 1 w = bEval 3 (fun o => (derivativePred 3 4 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 4 1 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_4_2 (w : I) :
    derivativeStage1 3 4 4 2 w = bEval 3 (fun o => (derivativePred 3 4 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 4 2 o) w]
  simp only [derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (derivativePred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeRow3_4_4_3 (w : I) :
    derivativeStage1 3 4 4 3 w = bEval 3 (fun o => (derivativePred 3 4 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 3 (fun o => derivativePred 3 4 4 3 o) w]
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
theorem derivativeStage1_eq (i : Fin 4) (j : Fin 5) (k : Fin 5) (l : Fin 4) (w : I) :
    derivativeStage1 i j k l w = bEval 3 (fun o => (derivativePred i j k l o : ℝ) + 1) w := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · exact derivativeRow0_0_0_0 w
  · exact derivativeRow0_0_0_1 w
  · exact derivativeRow0_0_0_2 w
  · exact derivativeRow0_0_0_3 w
  · exact derivativeRow0_0_1_0 w
  · exact derivativeRow0_0_1_1 w
  · exact derivativeRow0_0_1_2 w
  · exact derivativeRow0_0_1_3 w
  · exact derivativeRow0_0_2_0 w
  · exact derivativeRow0_0_2_1 w
  · exact derivativeRow0_0_2_2 w
  · exact derivativeRow0_0_2_3 w
  · exact derivativeRow0_0_3_0 w
  · exact derivativeRow0_0_3_1 w
  · exact derivativeRow0_0_3_2 w
  · exact derivativeRow0_0_3_3 w
  · exact derivativeRow0_0_4_0 w
  · exact derivativeRow0_0_4_1 w
  · exact derivativeRow0_0_4_2 w
  · exact derivativeRow0_0_4_3 w
  · exact derivativeRow0_1_0_0 w
  · exact derivativeRow0_1_0_1 w
  · exact derivativeRow0_1_0_2 w
  · exact derivativeRow0_1_0_3 w
  · exact derivativeRow0_1_1_0 w
  · exact derivativeRow0_1_1_1 w
  · exact derivativeRow0_1_1_2 w
  · exact derivativeRow0_1_1_3 w
  · exact derivativeRow0_1_2_0 w
  · exact derivativeRow0_1_2_1 w
  · exact derivativeRow0_1_2_2 w
  · exact derivativeRow0_1_2_3 w
  · exact derivativeRow0_1_3_0 w
  · exact derivativeRow0_1_3_1 w
  · exact derivativeRow0_1_3_2 w
  · exact derivativeRow0_1_3_3 w
  · exact derivativeRow0_1_4_0 w
  · exact derivativeRow0_1_4_1 w
  · exact derivativeRow0_1_4_2 w
  · exact derivativeRow0_1_4_3 w
  · exact derivativeRow0_2_0_0 w
  · exact derivativeRow0_2_0_1 w
  · exact derivativeRow0_2_0_2 w
  · exact derivativeRow0_2_0_3 w
  · exact derivativeRow0_2_1_0 w
  · exact derivativeRow0_2_1_1 w
  · exact derivativeRow0_2_1_2 w
  · exact derivativeRow0_2_1_3 w
  · exact derivativeRow0_2_2_0 w
  · exact derivativeRow0_2_2_1 w
  · exact derivativeRow0_2_2_2 w
  · exact derivativeRow0_2_2_3 w
  · exact derivativeRow0_2_3_0 w
  · exact derivativeRow0_2_3_1 w
  · exact derivativeRow0_2_3_2 w
  · exact derivativeRow0_2_3_3 w
  · exact derivativeRow0_2_4_0 w
  · exact derivativeRow0_2_4_1 w
  · exact derivativeRow0_2_4_2 w
  · exact derivativeRow0_2_4_3 w
  · exact derivativeRow0_3_0_0 w
  · exact derivativeRow0_3_0_1 w
  · exact derivativeRow0_3_0_2 w
  · exact derivativeRow0_3_0_3 w
  · exact derivativeRow0_3_1_0 w
  · exact derivativeRow0_3_1_1 w
  · exact derivativeRow0_3_1_2 w
  · exact derivativeRow0_3_1_3 w
  · exact derivativeRow0_3_2_0 w
  · exact derivativeRow0_3_2_1 w
  · exact derivativeRow0_3_2_2 w
  · exact derivativeRow0_3_2_3 w
  · exact derivativeRow0_3_3_0 w
  · exact derivativeRow0_3_3_1 w
  · exact derivativeRow0_3_3_2 w
  · exact derivativeRow0_3_3_3 w
  · exact derivativeRow0_3_4_0 w
  · exact derivativeRow0_3_4_1 w
  · exact derivativeRow0_3_4_2 w
  · exact derivativeRow0_3_4_3 w
  · exact derivativeRow0_4_0_0 w
  · exact derivativeRow0_4_0_1 w
  · exact derivativeRow0_4_0_2 w
  · exact derivativeRow0_4_0_3 w
  · exact derivativeRow0_4_1_0 w
  · exact derivativeRow0_4_1_1 w
  · exact derivativeRow0_4_1_2 w
  · exact derivativeRow0_4_1_3 w
  · exact derivativeRow0_4_2_0 w
  · exact derivativeRow0_4_2_1 w
  · exact derivativeRow0_4_2_2 w
  · exact derivativeRow0_4_2_3 w
  · exact derivativeRow0_4_3_0 w
  · exact derivativeRow0_4_3_1 w
  · exact derivativeRow0_4_3_2 w
  · exact derivativeRow0_4_3_3 w
  · exact derivativeRow0_4_4_0 w
  · exact derivativeRow0_4_4_1 w
  · exact derivativeRow0_4_4_2 w
  · exact derivativeRow0_4_4_3 w
  · exact derivativeRow1_0_0_0 w
  · exact derivativeRow1_0_0_1 w
  · exact derivativeRow1_0_0_2 w
  · exact derivativeRow1_0_0_3 w
  · exact derivativeRow1_0_1_0 w
  · exact derivativeRow1_0_1_1 w
  · exact derivativeRow1_0_1_2 w
  · exact derivativeRow1_0_1_3 w
  · exact derivativeRow1_0_2_0 w
  · exact derivativeRow1_0_2_1 w
  · exact derivativeRow1_0_2_2 w
  · exact derivativeRow1_0_2_3 w
  · exact derivativeRow1_0_3_0 w
  · exact derivativeRow1_0_3_1 w
  · exact derivativeRow1_0_3_2 w
  · exact derivativeRow1_0_3_3 w
  · exact derivativeRow1_0_4_0 w
  · exact derivativeRow1_0_4_1 w
  · exact derivativeRow1_0_4_2 w
  · exact derivativeRow1_0_4_3 w
  · exact derivativeRow1_1_0_0 w
  · exact derivativeRow1_1_0_1 w
  · exact derivativeRow1_1_0_2 w
  · exact derivativeRow1_1_0_3 w
  · exact derivativeRow1_1_1_0 w
  · exact derivativeRow1_1_1_1 w
  · exact derivativeRow1_1_1_2 w
  · exact derivativeRow1_1_1_3 w
  · exact derivativeRow1_1_2_0 w
  · exact derivativeRow1_1_2_1 w
  · exact derivativeRow1_1_2_2 w
  · exact derivativeRow1_1_2_3 w
  · exact derivativeRow1_1_3_0 w
  · exact derivativeRow1_1_3_1 w
  · exact derivativeRow1_1_3_2 w
  · exact derivativeRow1_1_3_3 w
  · exact derivativeRow1_1_4_0 w
  · exact derivativeRow1_1_4_1 w
  · exact derivativeRow1_1_4_2 w
  · exact derivativeRow1_1_4_3 w
  · exact derivativeRow1_2_0_0 w
  · exact derivativeRow1_2_0_1 w
  · exact derivativeRow1_2_0_2 w
  · exact derivativeRow1_2_0_3 w
  · exact derivativeRow1_2_1_0 w
  · exact derivativeRow1_2_1_1 w
  · exact derivativeRow1_2_1_2 w
  · exact derivativeRow1_2_1_3 w
  · exact derivativeRow1_2_2_0 w
  · exact derivativeRow1_2_2_1 w
  · exact derivativeRow1_2_2_2 w
  · exact derivativeRow1_2_2_3 w
  · exact derivativeRow1_2_3_0 w
  · exact derivativeRow1_2_3_1 w
  · exact derivativeRow1_2_3_2 w
  · exact derivativeRow1_2_3_3 w
  · exact derivativeRow1_2_4_0 w
  · exact derivativeRow1_2_4_1 w
  · exact derivativeRow1_2_4_2 w
  · exact derivativeRow1_2_4_3 w
  · exact derivativeRow1_3_0_0 w
  · exact derivativeRow1_3_0_1 w
  · exact derivativeRow1_3_0_2 w
  · exact derivativeRow1_3_0_3 w
  · exact derivativeRow1_3_1_0 w
  · exact derivativeRow1_3_1_1 w
  · exact derivativeRow1_3_1_2 w
  · exact derivativeRow1_3_1_3 w
  · exact derivativeRow1_3_2_0 w
  · exact derivativeRow1_3_2_1 w
  · exact derivativeRow1_3_2_2 w
  · exact derivativeRow1_3_2_3 w
  · exact derivativeRow1_3_3_0 w
  · exact derivativeRow1_3_3_1 w
  · exact derivativeRow1_3_3_2 w
  · exact derivativeRow1_3_3_3 w
  · exact derivativeRow1_3_4_0 w
  · exact derivativeRow1_3_4_1 w
  · exact derivativeRow1_3_4_2 w
  · exact derivativeRow1_3_4_3 w
  · exact derivativeRow1_4_0_0 w
  · exact derivativeRow1_4_0_1 w
  · exact derivativeRow1_4_0_2 w
  · exact derivativeRow1_4_0_3 w
  · exact derivativeRow1_4_1_0 w
  · exact derivativeRow1_4_1_1 w
  · exact derivativeRow1_4_1_2 w
  · exact derivativeRow1_4_1_3 w
  · exact derivativeRow1_4_2_0 w
  · exact derivativeRow1_4_2_1 w
  · exact derivativeRow1_4_2_2 w
  · exact derivativeRow1_4_2_3 w
  · exact derivativeRow1_4_3_0 w
  · exact derivativeRow1_4_3_1 w
  · exact derivativeRow1_4_3_2 w
  · exact derivativeRow1_4_3_3 w
  · exact derivativeRow1_4_4_0 w
  · exact derivativeRow1_4_4_1 w
  · exact derivativeRow1_4_4_2 w
  · exact derivativeRow1_4_4_3 w
  · exact derivativeRow2_0_0_0 w
  · exact derivativeRow2_0_0_1 w
  · exact derivativeRow2_0_0_2 w
  · exact derivativeRow2_0_0_3 w
  · exact derivativeRow2_0_1_0 w
  · exact derivativeRow2_0_1_1 w
  · exact derivativeRow2_0_1_2 w
  · exact derivativeRow2_0_1_3 w
  · exact derivativeRow2_0_2_0 w
  · exact derivativeRow2_0_2_1 w
  · exact derivativeRow2_0_2_2 w
  · exact derivativeRow2_0_2_3 w
  · exact derivativeRow2_0_3_0 w
  · exact derivativeRow2_0_3_1 w
  · exact derivativeRow2_0_3_2 w
  · exact derivativeRow2_0_3_3 w
  · exact derivativeRow2_0_4_0 w
  · exact derivativeRow2_0_4_1 w
  · exact derivativeRow2_0_4_2 w
  · exact derivativeRow2_0_4_3 w
  · exact derivativeRow2_1_0_0 w
  · exact derivativeRow2_1_0_1 w
  · exact derivativeRow2_1_0_2 w
  · exact derivativeRow2_1_0_3 w
  · exact derivativeRow2_1_1_0 w
  · exact derivativeRow2_1_1_1 w
  · exact derivativeRow2_1_1_2 w
  · exact derivativeRow2_1_1_3 w
  · exact derivativeRow2_1_2_0 w
  · exact derivativeRow2_1_2_1 w
  · exact derivativeRow2_1_2_2 w
  · exact derivativeRow2_1_2_3 w
  · exact derivativeRow2_1_3_0 w
  · exact derivativeRow2_1_3_1 w
  · exact derivativeRow2_1_3_2 w
  · exact derivativeRow2_1_3_3 w
  · exact derivativeRow2_1_4_0 w
  · exact derivativeRow2_1_4_1 w
  · exact derivativeRow2_1_4_2 w
  · exact derivativeRow2_1_4_3 w
  · exact derivativeRow2_2_0_0 w
  · exact derivativeRow2_2_0_1 w
  · exact derivativeRow2_2_0_2 w
  · exact derivativeRow2_2_0_3 w
  · exact derivativeRow2_2_1_0 w
  · exact derivativeRow2_2_1_1 w
  · exact derivativeRow2_2_1_2 w
  · exact derivativeRow2_2_1_3 w
  · exact derivativeRow2_2_2_0 w
  · exact derivativeRow2_2_2_1 w
  · exact derivativeRow2_2_2_2 w
  · exact derivativeRow2_2_2_3 w
  · exact derivativeRow2_2_3_0 w
  · exact derivativeRow2_2_3_1 w
  · exact derivativeRow2_2_3_2 w
  · exact derivativeRow2_2_3_3 w
  · exact derivativeRow2_2_4_0 w
  · exact derivativeRow2_2_4_1 w
  · exact derivativeRow2_2_4_2 w
  · exact derivativeRow2_2_4_3 w
  · exact derivativeRow2_3_0_0 w
  · exact derivativeRow2_3_0_1 w
  · exact derivativeRow2_3_0_2 w
  · exact derivativeRow2_3_0_3 w
  · exact derivativeRow2_3_1_0 w
  · exact derivativeRow2_3_1_1 w
  · exact derivativeRow2_3_1_2 w
  · exact derivativeRow2_3_1_3 w
  · exact derivativeRow2_3_2_0 w
  · exact derivativeRow2_3_2_1 w
  · exact derivativeRow2_3_2_2 w
  · exact derivativeRow2_3_2_3 w
  · exact derivativeRow2_3_3_0 w
  · exact derivativeRow2_3_3_1 w
  · exact derivativeRow2_3_3_2 w
  · exact derivativeRow2_3_3_3 w
  · exact derivativeRow2_3_4_0 w
  · exact derivativeRow2_3_4_1 w
  · exact derivativeRow2_3_4_2 w
  · exact derivativeRow2_3_4_3 w
  · exact derivativeRow2_4_0_0 w
  · exact derivativeRow2_4_0_1 w
  · exact derivativeRow2_4_0_2 w
  · exact derivativeRow2_4_0_3 w
  · exact derivativeRow2_4_1_0 w
  · exact derivativeRow2_4_1_1 w
  · exact derivativeRow2_4_1_2 w
  · exact derivativeRow2_4_1_3 w
  · exact derivativeRow2_4_2_0 w
  · exact derivativeRow2_4_2_1 w
  · exact derivativeRow2_4_2_2 w
  · exact derivativeRow2_4_2_3 w
  · exact derivativeRow2_4_3_0 w
  · exact derivativeRow2_4_3_1 w
  · exact derivativeRow2_4_3_2 w
  · exact derivativeRow2_4_3_3 w
  · exact derivativeRow2_4_4_0 w
  · exact derivativeRow2_4_4_1 w
  · exact derivativeRow2_4_4_2 w
  · exact derivativeRow2_4_4_3 w
  · exact derivativeRow3_0_0_0 w
  · exact derivativeRow3_0_0_1 w
  · exact derivativeRow3_0_0_2 w
  · exact derivativeRow3_0_0_3 w
  · exact derivativeRow3_0_1_0 w
  · exact derivativeRow3_0_1_1 w
  · exact derivativeRow3_0_1_2 w
  · exact derivativeRow3_0_1_3 w
  · exact derivativeRow3_0_2_0 w
  · exact derivativeRow3_0_2_1 w
  · exact derivativeRow3_0_2_2 w
  · exact derivativeRow3_0_2_3 w
  · exact derivativeRow3_0_3_0 w
  · exact derivativeRow3_0_3_1 w
  · exact derivativeRow3_0_3_2 w
  · exact derivativeRow3_0_3_3 w
  · exact derivativeRow3_0_4_0 w
  · exact derivativeRow3_0_4_1 w
  · exact derivativeRow3_0_4_2 w
  · exact derivativeRow3_0_4_3 w
  · exact derivativeRow3_1_0_0 w
  · exact derivativeRow3_1_0_1 w
  · exact derivativeRow3_1_0_2 w
  · exact derivativeRow3_1_0_3 w
  · exact derivativeRow3_1_1_0 w
  · exact derivativeRow3_1_1_1 w
  · exact derivativeRow3_1_1_2 w
  · exact derivativeRow3_1_1_3 w
  · exact derivativeRow3_1_2_0 w
  · exact derivativeRow3_1_2_1 w
  · exact derivativeRow3_1_2_2 w
  · exact derivativeRow3_1_2_3 w
  · exact derivativeRow3_1_3_0 w
  · exact derivativeRow3_1_3_1 w
  · exact derivativeRow3_1_3_2 w
  · exact derivativeRow3_1_3_3 w
  · exact derivativeRow3_1_4_0 w
  · exact derivativeRow3_1_4_1 w
  · exact derivativeRow3_1_4_2 w
  · exact derivativeRow3_1_4_3 w
  · exact derivativeRow3_2_0_0 w
  · exact derivativeRow3_2_0_1 w
  · exact derivativeRow3_2_0_2 w
  · exact derivativeRow3_2_0_3 w
  · exact derivativeRow3_2_1_0 w
  · exact derivativeRow3_2_1_1 w
  · exact derivativeRow3_2_1_2 w
  · exact derivativeRow3_2_1_3 w
  · exact derivativeRow3_2_2_0 w
  · exact derivativeRow3_2_2_1 w
  · exact derivativeRow3_2_2_2 w
  · exact derivativeRow3_2_2_3 w
  · exact derivativeRow3_2_3_0 w
  · exact derivativeRow3_2_3_1 w
  · exact derivativeRow3_2_3_2 w
  · exact derivativeRow3_2_3_3 w
  · exact derivativeRow3_2_4_0 w
  · exact derivativeRow3_2_4_1 w
  · exact derivativeRow3_2_4_2 w
  · exact derivativeRow3_2_4_3 w
  · exact derivativeRow3_3_0_0 w
  · exact derivativeRow3_3_0_1 w
  · exact derivativeRow3_3_0_2 w
  · exact derivativeRow3_3_0_3 w
  · exact derivativeRow3_3_1_0 w
  · exact derivativeRow3_3_1_1 w
  · exact derivativeRow3_3_1_2 w
  · exact derivativeRow3_3_1_3 w
  · exact derivativeRow3_3_2_0 w
  · exact derivativeRow3_3_2_1 w
  · exact derivativeRow3_3_2_2 w
  · exact derivativeRow3_3_2_3 w
  · exact derivativeRow3_3_3_0 w
  · exact derivativeRow3_3_3_1 w
  · exact derivativeRow3_3_3_2 w
  · exact derivativeRow3_3_3_3 w
  · exact derivativeRow3_3_4_0 w
  · exact derivativeRow3_3_4_1 w
  · exact derivativeRow3_3_4_2 w
  · exact derivativeRow3_3_4_3 w
  · exact derivativeRow3_4_0_0 w
  · exact derivativeRow3_4_0_1 w
  · exact derivativeRow3_4_0_2 w
  · exact derivativeRow3_4_0_3 w
  · exact derivativeRow3_4_1_0 w
  · exact derivativeRow3_4_1_1 w
  · exact derivativeRow3_4_1_2 w
  · exact derivativeRow3_4_1_3 w
  · exact derivativeRow3_4_2_0 w
  · exact derivativeRow3_4_2_1 w
  · exact derivativeRow3_4_2_2 w
  · exact derivativeRow3_4_2_3 w
  · exact derivativeRow3_4_3_0 w
  · exact derivativeRow3_4_3_1 w
  · exact derivativeRow3_4_3_2 w
  · exact derivativeRow3_4_3_3 w
  · exact derivativeRow3_4_4_0 w
  · exact derivativeRow3_4_4_1 w
  · exact derivativeRow3_4_4_2 w
  · exact derivativeRow3_4_4_3 w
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
theorem derivativeStage1_one_le (i : Fin 4) (j : Fin 5) (k : Fin 5) (l : Fin 4) (w : I) :
    1 ≤ derivativeStage1 i j k l w := by
  rw [derivativeStage1_eq]
  apply bEval_one_le
  intro o
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_0_0 (u w : I) :
    derivativeStage2 0 0 0 u w = bEval 3 (fun l => derivativeStage1 0 0 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_0_1 (u w : I) :
    derivativeStage2 0 0 1 u w = bEval 3 (fun l => derivativeStage1 0 0 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_0_2 (u w : I) :
    derivativeStage2 0 0 2 u w = bEval 3 (fun l => derivativeStage1 0 0 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_0_3 (u w : I) :
    derivativeStage2 0 0 3 u w = bEval 3 (fun l => derivativeStage1 0 0 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_0_4 (u w : I) :
    derivativeStage2 0 0 4 u w = bEval 3 (fun l => derivativeStage1 0 0 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_1_0 (u w : I) :
    derivativeStage2 0 1 0 u w = bEval 3 (fun l => derivativeStage1 0 1 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_1_1 (u w : I) :
    derivativeStage2 0 1 1 u w = bEval 3 (fun l => derivativeStage1 0 1 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_1_2 (u w : I) :
    derivativeStage2 0 1 2 u w = bEval 3 (fun l => derivativeStage1 0 1 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_1_3 (u w : I) :
    derivativeStage2 0 1 3 u w = bEval 3 (fun l => derivativeStage1 0 1 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_1_4 (u w : I) :
    derivativeStage2 0 1 4 u w = bEval 3 (fun l => derivativeStage1 0 1 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_2_0 (u w : I) :
    derivativeStage2 0 2 0 u w = bEval 3 (fun l => derivativeStage1 0 2 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_2_1 (u w : I) :
    derivativeStage2 0 2 1 u w = bEval 3 (fun l => derivativeStage1 0 2 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_2_2 (u w : I) :
    derivativeStage2 0 2 2 u w = bEval 3 (fun l => derivativeStage1 0 2 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_2_3 (u w : I) :
    derivativeStage2 0 2 3 u w = bEval 3 (fun l => derivativeStage1 0 2 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_2_4 (u w : I) :
    derivativeStage2 0 2 4 u w = bEval 3 (fun l => derivativeStage1 0 2 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_3_0 (u w : I) :
    derivativeStage2 0 3 0 u w = bEval 3 (fun l => derivativeStage1 0 3 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_3_1 (u w : I) :
    derivativeStage2 0 3 1 u w = bEval 3 (fun l => derivativeStage1 0 3 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_3_2 (u w : I) :
    derivativeStage2 0 3 2 u w = bEval 3 (fun l => derivativeStage1 0 3 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_3_3 (u w : I) :
    derivativeStage2 0 3 3 u w = bEval 3 (fun l => derivativeStage1 0 3 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_3_4 (u w : I) :
    derivativeStage2 0 3 4 u w = bEval 3 (fun l => derivativeStage1 0 3 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_4_0 (u w : I) :
    derivativeStage2 0 4 0 u w = bEval 3 (fun l => derivativeStage1 0 4 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_4_1 (u w : I) :
    derivativeStage2 0 4 1 u w = bEval 3 (fun l => derivativeStage1 0 4 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_4_2 (u w : I) :
    derivativeStage2 0 4 2 u w = bEval 3 (fun l => derivativeStage1 0 4 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_4_3 (u w : I) :
    derivativeStage2 0 4 3 u w = bEval 3 (fun l => derivativeStage1 0 4 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_0_4_4 (u w : I) :
    derivativeStage2 0 4 4 u w = bEval 3 (fun l => derivativeStage1 0 4 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_0_0 (u w : I) :
    derivativeStage2 1 0 0 u w = bEval 3 (fun l => derivativeStage1 1 0 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_0_1 (u w : I) :
    derivativeStage2 1 0 1 u w = bEval 3 (fun l => derivativeStage1 1 0 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_0_2 (u w : I) :
    derivativeStage2 1 0 2 u w = bEval 3 (fun l => derivativeStage1 1 0 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_0_3 (u w : I) :
    derivativeStage2 1 0 3 u w = bEval 3 (fun l => derivativeStage1 1 0 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_0_4 (u w : I) :
    derivativeStage2 1 0 4 u w = bEval 3 (fun l => derivativeStage1 1 0 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_1_0 (u w : I) :
    derivativeStage2 1 1 0 u w = bEval 3 (fun l => derivativeStage1 1 1 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_1_1 (u w : I) :
    derivativeStage2 1 1 1 u w = bEval 3 (fun l => derivativeStage1 1 1 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_1_2 (u w : I) :
    derivativeStage2 1 1 2 u w = bEval 3 (fun l => derivativeStage1 1 1 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_1_3 (u w : I) :
    derivativeStage2 1 1 3 u w = bEval 3 (fun l => derivativeStage1 1 1 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_1_4 (u w : I) :
    derivativeStage2 1 1 4 u w = bEval 3 (fun l => derivativeStage1 1 1 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_2_0 (u w : I) :
    derivativeStage2 1 2 0 u w = bEval 3 (fun l => derivativeStage1 1 2 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_2_1 (u w : I) :
    derivativeStage2 1 2 1 u w = bEval 3 (fun l => derivativeStage1 1 2 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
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
theorem derivativeStage2_row_1_2_2 (u w : I) :
    derivativeStage2 1 2 2 u w = bEval 3 (fun l => derivativeStage1 1 2 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_2_3 (u w : I) :
    derivativeStage2 1 2 3 u w = bEval 3 (fun l => derivativeStage1 1 2 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_2_4 (u w : I) :
    derivativeStage2 1 2 4 u w = bEval 3 (fun l => derivativeStage1 1 2 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_3_0 (u w : I) :
    derivativeStage2 1 3 0 u w = bEval 3 (fun l => derivativeStage1 1 3 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_3_1 (u w : I) :
    derivativeStage2 1 3 1 u w = bEval 3 (fun l => derivativeStage1 1 3 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_3_2 (u w : I) :
    derivativeStage2 1 3 2 u w = bEval 3 (fun l => derivativeStage1 1 3 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_3_3 (u w : I) :
    derivativeStage2 1 3 3 u w = bEval 3 (fun l => derivativeStage1 1 3 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_3_4 (u w : I) :
    derivativeStage2 1 3 4 u w = bEval 3 (fun l => derivativeStage1 1 3 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_4_0 (u w : I) :
    derivativeStage2 1 4 0 u w = bEval 3 (fun l => derivativeStage1 1 4 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_4_1 (u w : I) :
    derivativeStage2 1 4 1 u w = bEval 3 (fun l => derivativeStage1 1 4 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_4_2 (u w : I) :
    derivativeStage2 1 4 2 u w = bEval 3 (fun l => derivativeStage1 1 4 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_4_3 (u w : I) :
    derivativeStage2 1 4 3 u w = bEval 3 (fun l => derivativeStage1 1 4 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_1_4_4 (u w : I) :
    derivativeStage2 1 4 4 u w = bEval 3 (fun l => derivativeStage1 1 4 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_0_0 (u w : I) :
    derivativeStage2 2 0 0 u w = bEval 3 (fun l => derivativeStage1 2 0 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_0_1 (u w : I) :
    derivativeStage2 2 0 1 u w = bEval 3 (fun l => derivativeStage1 2 0 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_0_2 (u w : I) :
    derivativeStage2 2 0 2 u w = bEval 3 (fun l => derivativeStage1 2 0 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_0_3 (u w : I) :
    derivativeStage2 2 0 3 u w = bEval 3 (fun l => derivativeStage1 2 0 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_0_4 (u w : I) :
    derivativeStage2 2 0 4 u w = bEval 3 (fun l => derivativeStage1 2 0 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_1_0 (u w : I) :
    derivativeStage2 2 1 0 u w = bEval 3 (fun l => derivativeStage1 2 1 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_1_1 (u w : I) :
    derivativeStage2 2 1 1 u w = bEval 3 (fun l => derivativeStage1 2 1 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_1_2 (u w : I) :
    derivativeStage2 2 1 2 u w = bEval 3 (fun l => derivativeStage1 2 1 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_1_3 (u w : I) :
    derivativeStage2 2 1 3 u w = bEval 3 (fun l => derivativeStage1 2 1 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_1_4 (u w : I) :
    derivativeStage2 2 1 4 u w = bEval 3 (fun l => derivativeStage1 2 1 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_2_0 (u w : I) :
    derivativeStage2 2 2 0 u w = bEval 3 (fun l => derivativeStage1 2 2 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_2_1 (u w : I) :
    derivativeStage2 2 2 1 u w = bEval 3 (fun l => derivativeStage1 2 2 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_2_2 (u w : I) :
    derivativeStage2 2 2 2 u w = bEval 3 (fun l => derivativeStage1 2 2 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_2_3 (u w : I) :
    derivativeStage2 2 2 3 u w = bEval 3 (fun l => derivativeStage1 2 2 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_2_4 (u w : I) :
    derivativeStage2 2 2 4 u w = bEval 3 (fun l => derivativeStage1 2 2 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_3_0 (u w : I) :
    derivativeStage2 2 3 0 u w = bEval 3 (fun l => derivativeStage1 2 3 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_3_1 (u w : I) :
    derivativeStage2 2 3 1 u w = bEval 3 (fun l => derivativeStage1 2 3 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_3_2 (u w : I) :
    derivativeStage2 2 3 2 u w = bEval 3 (fun l => derivativeStage1 2 3 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_3_3 (u w : I) :
    derivativeStage2 2 3 3 u w = bEval 3 (fun l => derivativeStage1 2 3 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_3_4 (u w : I) :
    derivativeStage2 2 3 4 u w = bEval 3 (fun l => derivativeStage1 2 3 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_4_0 (u w : I) :
    derivativeStage2 2 4 0 u w = bEval 3 (fun l => derivativeStage1 2 4 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_4_1 (u w : I) :
    derivativeStage2 2 4 1 u w = bEval 3 (fun l => derivativeStage1 2 4 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_4_2 (u w : I) :
    derivativeStage2 2 4 2 u w = bEval 3 (fun l => derivativeStage1 2 4 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_4_3 (u w : I) :
    derivativeStage2 2 4 3 u w = bEval 3 (fun l => derivativeStage1 2 4 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_2_4_4 (u w : I) :
    derivativeStage2 2 4 4 u w = bEval 3 (fun l => derivativeStage1 2 4 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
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
theorem derivativeStage2_row_3_0_0 (u w : I) :
    derivativeStage2 3 0 0 u w = bEval 3 (fun l => derivativeStage1 3 0 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_0_1 (u w : I) :
    derivativeStage2 3 0 1 u w = bEval 3 (fun l => derivativeStage1 3 0 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_0_2 (u w : I) :
    derivativeStage2 3 0 2 u w = bEval 3 (fun l => derivativeStage1 3 0 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_0_3 (u w : I) :
    derivativeStage2 3 0 3 u w = bEval 3 (fun l => derivativeStage1 3 0 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_0_4 (u w : I) :
    derivativeStage2 3 0 4 u w = bEval 3 (fun l => derivativeStage1 3 0 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_1_0 (u w : I) :
    derivativeStage2 3 1 0 u w = bEval 3 (fun l => derivativeStage1 3 1 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_1_1 (u w : I) :
    derivativeStage2 3 1 1 u w = bEval 3 (fun l => derivativeStage1 3 1 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_1_2 (u w : I) :
    derivativeStage2 3 1 2 u w = bEval 3 (fun l => derivativeStage1 3 1 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_1_3 (u w : I) :
    derivativeStage2 3 1 3 u w = bEval 3 (fun l => derivativeStage1 3 1 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_1_4 (u w : I) :
    derivativeStage2 3 1 4 u w = bEval 3 (fun l => derivativeStage1 3 1 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_2_0 (u w : I) :
    derivativeStage2 3 2 0 u w = bEval 3 (fun l => derivativeStage1 3 2 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_2_1 (u w : I) :
    derivativeStage2 3 2 1 u w = bEval 3 (fun l => derivativeStage1 3 2 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_2_2 (u w : I) :
    derivativeStage2 3 2 2 u w = bEval 3 (fun l => derivativeStage1 3 2 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_2_3 (u w : I) :
    derivativeStage2 3 2 3 u w = bEval 3 (fun l => derivativeStage1 3 2 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_2_4 (u w : I) :
    derivativeStage2 3 2 4 u w = bEval 3 (fun l => derivativeStage1 3 2 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_3_0 (u w : I) :
    derivativeStage2 3 3 0 u w = bEval 3 (fun l => derivativeStage1 3 3 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_3_1 (u w : I) :
    derivativeStage2 3 3 1 u w = bEval 3 (fun l => derivativeStage1 3 3 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_3_2 (u w : I) :
    derivativeStage2 3 3 2 u w = bEval 3 (fun l => derivativeStage1 3 3 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_3_3 (u w : I) :
    derivativeStage2 3 3 3 u w = bEval 3 (fun l => derivativeStage1 3 3 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_3_4 (u w : I) :
    derivativeStage2 3 3 4 u w = bEval 3 (fun l => derivativeStage1 3 3 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_4_0 (u w : I) :
    derivativeStage2 3 4 0 u w = bEval 3 (fun l => derivativeStage1 3 4 0 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_4_1 (u w : I) :
    derivativeStage2 3 4 1 u w = bEval 3 (fun l => derivativeStage1 3 4 1 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_4_2 (u w : I) :
    derivativeStage2 3 4 2 u w = bEval 3 (fun l => derivativeStage1 3 4 2 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_4_3 (u w : I) :
    derivativeStage2 3 4 3 u w = bEval 3 (fun l => derivativeStage1 3 4 3 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_row_3_4_4 (u w : I) :
    derivativeStage2 3 4 4 u w = bEval 3 (fun l => derivativeStage1 3 4 4 l w) u := by
  simp only [derivativeStage2, bEval, derivativeStage1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage2_eq (i : Fin 4) (j : Fin 5) (k : Fin 5) (u w : I) :
    derivativeStage2 i j k u w = bEval 3 (fun l => derivativeStage1 i j k l w) u := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact derivativeStage2_row_0_0_0 u w
  · exact derivativeStage2_row_0_0_1 u w
  · exact derivativeStage2_row_0_0_2 u w
  · exact derivativeStage2_row_0_0_3 u w
  · exact derivativeStage2_row_0_0_4 u w
  · exact derivativeStage2_row_0_1_0 u w
  · exact derivativeStage2_row_0_1_1 u w
  · exact derivativeStage2_row_0_1_2 u w
  · exact derivativeStage2_row_0_1_3 u w
  · exact derivativeStage2_row_0_1_4 u w
  · exact derivativeStage2_row_0_2_0 u w
  · exact derivativeStage2_row_0_2_1 u w
  · exact derivativeStage2_row_0_2_2 u w
  · exact derivativeStage2_row_0_2_3 u w
  · exact derivativeStage2_row_0_2_4 u w
  · exact derivativeStage2_row_0_3_0 u w
  · exact derivativeStage2_row_0_3_1 u w
  · exact derivativeStage2_row_0_3_2 u w
  · exact derivativeStage2_row_0_3_3 u w
  · exact derivativeStage2_row_0_3_4 u w
  · exact derivativeStage2_row_0_4_0 u w
  · exact derivativeStage2_row_0_4_1 u w
  · exact derivativeStage2_row_0_4_2 u w
  · exact derivativeStage2_row_0_4_3 u w
  · exact derivativeStage2_row_0_4_4 u w
  · exact derivativeStage2_row_1_0_0 u w
  · exact derivativeStage2_row_1_0_1 u w
  · exact derivativeStage2_row_1_0_2 u w
  · exact derivativeStage2_row_1_0_3 u w
  · exact derivativeStage2_row_1_0_4 u w
  · exact derivativeStage2_row_1_1_0 u w
  · exact derivativeStage2_row_1_1_1 u w
  · exact derivativeStage2_row_1_1_2 u w
  · exact derivativeStage2_row_1_1_3 u w
  · exact derivativeStage2_row_1_1_4 u w
  · exact derivativeStage2_row_1_2_0 u w
  · exact derivativeStage2_row_1_2_1 u w
  · exact derivativeStage2_row_1_2_2 u w
  · exact derivativeStage2_row_1_2_3 u w
  · exact derivativeStage2_row_1_2_4 u w
  · exact derivativeStage2_row_1_3_0 u w
  · exact derivativeStage2_row_1_3_1 u w
  · exact derivativeStage2_row_1_3_2 u w
  · exact derivativeStage2_row_1_3_3 u w
  · exact derivativeStage2_row_1_3_4 u w
  · exact derivativeStage2_row_1_4_0 u w
  · exact derivativeStage2_row_1_4_1 u w
  · exact derivativeStage2_row_1_4_2 u w
  · exact derivativeStage2_row_1_4_3 u w
  · exact derivativeStage2_row_1_4_4 u w
  · exact derivativeStage2_row_2_0_0 u w
  · exact derivativeStage2_row_2_0_1 u w
  · exact derivativeStage2_row_2_0_2 u w
  · exact derivativeStage2_row_2_0_3 u w
  · exact derivativeStage2_row_2_0_4 u w
  · exact derivativeStage2_row_2_1_0 u w
  · exact derivativeStage2_row_2_1_1 u w
  · exact derivativeStage2_row_2_1_2 u w
  · exact derivativeStage2_row_2_1_3 u w
  · exact derivativeStage2_row_2_1_4 u w
  · exact derivativeStage2_row_2_2_0 u w
  · exact derivativeStage2_row_2_2_1 u w
  · exact derivativeStage2_row_2_2_2 u w
  · exact derivativeStage2_row_2_2_3 u w
  · exact derivativeStage2_row_2_2_4 u w
  · exact derivativeStage2_row_2_3_0 u w
  · exact derivativeStage2_row_2_3_1 u w
  · exact derivativeStage2_row_2_3_2 u w
  · exact derivativeStage2_row_2_3_3 u w
  · exact derivativeStage2_row_2_3_4 u w
  · exact derivativeStage2_row_2_4_0 u w
  · exact derivativeStage2_row_2_4_1 u w
  · exact derivativeStage2_row_2_4_2 u w
  · exact derivativeStage2_row_2_4_3 u w
  · exact derivativeStage2_row_2_4_4 u w
  · exact derivativeStage2_row_3_0_0 u w
  · exact derivativeStage2_row_3_0_1 u w
  · exact derivativeStage2_row_3_0_2 u w
  · exact derivativeStage2_row_3_0_3 u w
  · exact derivativeStage2_row_3_0_4 u w
  · exact derivativeStage2_row_3_1_0 u w
  · exact derivativeStage2_row_3_1_1 u w
  · exact derivativeStage2_row_3_1_2 u w
  · exact derivativeStage2_row_3_1_3 u w
  · exact derivativeStage2_row_3_1_4 u w
  · exact derivativeStage2_row_3_2_0 u w
  · exact derivativeStage2_row_3_2_1 u w
  · exact derivativeStage2_row_3_2_2 u w
  · exact derivativeStage2_row_3_2_3 u w
  · exact derivativeStage2_row_3_2_4 u w
  · exact derivativeStage2_row_3_3_0 u w
  · exact derivativeStage2_row_3_3_1 u w
  · exact derivativeStage2_row_3_3_2 u w
  · exact derivativeStage2_row_3_3_3 u w
  · exact derivativeStage2_row_3_3_4 u w
  · exact derivativeStage2_row_3_4_0 u w
  · exact derivativeStage2_row_3_4_1 u w
  · exact derivativeStage2_row_3_4_2 u w
  · exact derivativeStage2_row_3_4_3 u w
  · exact derivativeStage2_row_3_4_4 u w
theorem derivativeStage2_one_le (i : Fin 4) (j : Fin 5) (k : Fin 5) (u w : I) :
    1 ≤ derivativeStage2 i j k u w := by
  rw [derivativeStage2_eq]
  apply bEval_one_le
  intro l
  exact derivativeStage1_one_le i j k l w
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_0_0 (z u w : I) :
    derivativeStage3 0 0 z u w = bEval 4 (fun k => derivativeStage2 0 0 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_0_1 (z u w : I) :
    derivativeStage3 0 1 z u w = bEval 4 (fun k => derivativeStage2 0 1 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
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
theorem derivativeStage3_row_0_2 (z u w : I) :
    derivativeStage3 0 2 z u w = bEval 4 (fun k => derivativeStage2 0 2 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_0_3 (z u w : I) :
    derivativeStage3 0 3 z u w = bEval 4 (fun k => derivativeStage2 0 3 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_0_4 (z u w : I) :
    derivativeStage3 0 4 z u w = bEval 4 (fun k => derivativeStage2 0 4 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_1_0 (z u w : I) :
    derivativeStage3 1 0 z u w = bEval 4 (fun k => derivativeStage2 1 0 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_1_1 (z u w : I) :
    derivativeStage3 1 1 z u w = bEval 4 (fun k => derivativeStage2 1 1 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_1_2 (z u w : I) :
    derivativeStage3 1 2 z u w = bEval 4 (fun k => derivativeStage2 1 2 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_1_3 (z u w : I) :
    derivativeStage3 1 3 z u w = bEval 4 (fun k => derivativeStage2 1 3 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_1_4 (z u w : I) :
    derivativeStage3 1 4 z u w = bEval 4 (fun k => derivativeStage2 1 4 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_2_0 (z u w : I) :
    derivativeStage3 2 0 z u w = bEval 4 (fun k => derivativeStage2 2 0 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_2_1 (z u w : I) :
    derivativeStage3 2 1 z u w = bEval 4 (fun k => derivativeStage2 2 1 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_2_2 (z u w : I) :
    derivativeStage3 2 2 z u w = bEval 4 (fun k => derivativeStage2 2 2 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_2_3 (z u w : I) :
    derivativeStage3 2 3 z u w = bEval 4 (fun k => derivativeStage2 2 3 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_2_4 (z u w : I) :
    derivativeStage3 2 4 z u w = bEval 4 (fun k => derivativeStage2 2 4 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_3_0 (z u w : I) :
    derivativeStage3 3 0 z u w = bEval 4 (fun k => derivativeStage2 3 0 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_3_1 (z u w : I) :
    derivativeStage3 3 1 z u w = bEval 4 (fun k => derivativeStage2 3 1 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_3_2 (z u w : I) :
    derivativeStage3 3 2 z u w = bEval 4 (fun k => derivativeStage2 3 2 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_3_3 (z u w : I) :
    derivativeStage3 3 3 z u w = bEval 4 (fun k => derivativeStage2 3 3 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_row_3_4 (z u w : I) :
    derivativeStage3 3 4 z u w = bEval 4 (fun k => derivativeStage2 3 4 k u w) z := by
  simp only [derivativeStage3, bEval, derivativeStage2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage3_eq (i : Fin 4) (j : Fin 5) (z u w : I) :
    derivativeStage3 i j z u w = bEval 4 (fun k => derivativeStage2 i j k u w) z := by
  fin_cases i <;> fin_cases j
  · exact derivativeStage3_row_0_0 z u w
  · exact derivativeStage3_row_0_1 z u w
  · exact derivativeStage3_row_0_2 z u w
  · exact derivativeStage3_row_0_3 z u w
  · exact derivativeStage3_row_0_4 z u w
  · exact derivativeStage3_row_1_0 z u w
  · exact derivativeStage3_row_1_1 z u w
  · exact derivativeStage3_row_1_2 z u w
  · exact derivativeStage3_row_1_3 z u w
  · exact derivativeStage3_row_1_4 z u w
  · exact derivativeStage3_row_2_0 z u w
  · exact derivativeStage3_row_2_1 z u w
  · exact derivativeStage3_row_2_2 z u w
  · exact derivativeStage3_row_2_3 z u w
  · exact derivativeStage3_row_2_4 z u w
  · exact derivativeStage3_row_3_0 z u w
  · exact derivativeStage3_row_3_1 z u w
  · exact derivativeStage3_row_3_2 z u w
  · exact derivativeStage3_row_3_3 z u w
  · exact derivativeStage3_row_3_4 z u w
theorem derivativeStage3_one_le (i : Fin 4) (j : Fin 5) (z u w : I) :
    1 ≤ derivativeStage3 i j z u w := by
  rw [derivativeStage3_eq]
  apply bEval_one_le
  intro k
  exact derivativeStage2_one_le i j k u w
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage4_row_0 (y z u w : I) :
    derivativeStage4 0 y z u w = bEval 4 (fun j => derivativeStage3 0 j z u w) y := by
  simp only [derivativeStage4, bEval, derivativeStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage4_row_1 (y z u w : I) :
    derivativeStage4 1 y z u w = bEval 4 (fun j => derivativeStage3 1 j z u w) y := by
  simp only [derivativeStage4, bEval, derivativeStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage4_row_2 (y z u w : I) :
    derivativeStage4 2 y z u w = bEval 4 (fun j => derivativeStage3 2 j z u w) y := by
  simp only [derivativeStage4, bEval, derivativeStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage4_row_3 (y z u w : I) :
    derivativeStage4 3 y z u w = bEval 4 (fun j => derivativeStage3 3 j z u w) y := by
  simp only [derivativeStage4, bEval, derivativeStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage4_eq (i : Fin 4) (y z u w : I) :
    derivativeStage4 i y z u w = bEval 4 (fun j => derivativeStage3 i j z u w) y := by
  fin_cases i
  · exact derivativeStage4_row_0 y z u w
  · exact derivativeStage4_row_1 y z u w
  · exact derivativeStage4_row_2 y z u w
  · exact derivativeStage4_row_3 y z u w
theorem derivativeStage4_one_le (i : Fin 4) (y z u w : I) :
    1 ≤ derivativeStage4 i y z u w := by
  rw [derivativeStage4_eq]
  apply bEval_one_le
  intro j
  exact derivativeStage3_one_le i j z u w
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem derivativeStage5_eq (x y z u w : I) :
    derivativeStage5 x y z u w = bEval 3 (fun i => derivativeStage4 i y z u w) x := by
  simp only [derivativeStage5, bEval, derivativeStage4, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
theorem derivativeStage5_one_le (x y z u w : I) :
    1 ≤ derivativeStage5 x y z u w := by
  rw [derivativeStage5_eq]
  apply bEval_one_le
  intro i
  exact derivativeStage4_one_le i y z u w
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem derivative_chart (x y z u w : I) :
    0 < clearedDerivative (hardDelta x) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w) := by
  have hpos := derivativeStage5_one_le x y z u w
  have hid : (172800000000000000000 : ℝ) * (clearedDerivative (hardDelta x) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) (hardJ (hardA y) (hardE z) (hardL (hardA y) (hardE z) u) w)) = derivativeStage5 x y z u w := by
    norm_num [derivativeStage5, guard, homogeneousZero, clearedDerivative,
      clearedMomentEndpoint, gamma, en, enFactor, Nmax, b, Bc, P0, baseCredit,
      baseDifference, edgeMoment, Kq, hardDelta, hardA, hardE, hardL, hardJ]
    ring
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp (lt_of_lt_of_le (by norm_num) hpos)
end Erdos1017.EmptySatCornerHard
end
end
