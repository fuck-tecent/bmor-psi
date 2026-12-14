import Conjectures.Erdos.P1017.Hard23

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- EmptySatCornerHardMoment3
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_2_0 (w : I) :
    momentStage1 3 6 2 0 w = bEval 4 (fun o => (momentPred 3 6 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 2 0 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_2_1 (w : I) :
    momentStage1 3 6 2 1 w = bEval 4 (fun o => (momentPred 3 6 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 2 1 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_2_2 (w : I) :
    momentStage1 3 6 2 2 w = bEval 4 (fun o => (momentPred 3 6 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 2 2 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_2_3 (w : I) :
    momentStage1 3 6 2 3 w = bEval 4 (fun o => (momentPred 3 6 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 2 3 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_2_4 (w : I) :
    momentStage1 3 6 2 4 w = bEval 4 (fun o => (momentPred 3 6 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 2 4 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_2_5 (w : I) :
    momentStage1 3 6 2 5 w = bEval 4 (fun o => (momentPred 3 6 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 2 5 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_3_0 (w : I) :
    momentStage1 3 6 3 0 w = bEval 4 (fun o => (momentPred 3 6 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 3 0 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_3_1 (w : I) :
    momentStage1 3 6 3 1 w = bEval 4 (fun o => (momentPred 3 6 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 3 1 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_3_2 (w : I) :
    momentStage1 3 6 3 2 w = bEval 4 (fun o => (momentPred 3 6 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 3 2 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_3_3 (w : I) :
    momentStage1 3 6 3 3 w = bEval 4 (fun o => (momentPred 3 6 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 3 3 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_3_4 (w : I) :
    momentStage1 3 6 3 4 w = bEval 4 (fun o => (momentPred 3 6 3 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 3 4 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_3_5 (w : I) :
    momentStage1 3 6 3 5 w = bEval 4 (fun o => (momentPred 3 6 3 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 3 5 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_4_0 (w : I) :
    momentStage1 3 6 4 0 w = bEval 4 (fun o => (momentPred 3 6 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 4 0 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_4_1 (w : I) :
    momentStage1 3 6 4 1 w = bEval 4 (fun o => (momentPred 3 6 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 4 1 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_4_2 (w : I) :
    momentStage1 3 6 4 2 w = bEval 4 (fun o => (momentPred 3 6 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 4 2 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_4_3 (w : I) :
    momentStage1 3 6 4 3 w = bEval 4 (fun o => (momentPred 3 6 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 4 3 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_4_4 (w : I) :
    momentStage1 3 6 4 4 w = bEval 4 (fun o => (momentPred 3 6 4 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 4 4 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_4_5 (w : I) :
    momentStage1 3 6 4 5 w = bEval 4 (fun o => (momentPred 3 6 4 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 4 5 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_5_0 (w : I) :
    momentStage1 3 6 5 0 w = bEval 4 (fun o => (momentPred 3 6 5 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 5 0 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_5_1 (w : I) :
    momentStage1 3 6 5 1 w = bEval 4 (fun o => (momentPred 3 6 5 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 5 1 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_5_2 (w : I) :
    momentStage1 3 6 5 2 w = bEval 4 (fun o => (momentPred 3 6 5 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 5 2 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_5_3 (w : I) :
    momentStage1 3 6 5 3 w = bEval 4 (fun o => (momentPred 3 6 5 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 5 3 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_5_4 (w : I) :
    momentStage1 3 6 5 4 w = bEval 4 (fun o => (momentPred 3 6 5 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 5 4 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_5_5 (w : I) :
    momentStage1 3 6 5 5 w = bEval 4 (fun o => (momentPred 3 6 5 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 5 5 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_6_0 (w : I) :
    momentStage1 3 6 6 0 w = bEval 4 (fun o => (momentPred 3 6 6 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 6 0 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_6_1 (w : I) :
    momentStage1 3 6 6 1 w = bEval 4 (fun o => (momentPred 3 6 6 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 6 1 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_6_2 (w : I) :
    momentStage1 3 6 6 2 w = bEval 4 (fun o => (momentPred 3 6 6 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 6 2 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_6_3 (w : I) :
    momentStage1 3 6 6 3 w = bEval 4 (fun o => (momentPred 3 6 6 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 6 3 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_6_4 (w : I) :
    momentStage1 3 6 6 4 w = bEval 4 (fun o => (momentPred 3 6 6 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 6 4 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow3_6_6_5 (w : I) :
    momentStage1 3 6 6 5 w = bEval 4 (fun o => (momentPred 3 6 6 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 3 6 6 5 o) w]
  simp only [momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment3
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentStage1_slice3 (j k : Fin 7) (l : Fin 6) (w : I) :
    momentStage1 3 j k l w =
      bEval 4 (fun o => (momentPred 3 j k l o : ℝ) + 1) w := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · exact momentRow3_0_0_0 w
  · exact momentRow3_0_0_1 w
  · exact momentRow3_0_0_2 w
  · exact momentRow3_0_0_3 w
  · exact momentRow3_0_0_4 w
  · exact momentRow3_0_0_5 w
  · exact momentRow3_0_1_0 w
  · exact momentRow3_0_1_1 w
  · exact momentRow3_0_1_2 w
  · exact momentRow3_0_1_3 w
  · exact momentRow3_0_1_4 w
  · exact momentRow3_0_1_5 w
  · exact momentRow3_0_2_0 w
  · exact momentRow3_0_2_1 w
  · exact momentRow3_0_2_2 w
  · exact momentRow3_0_2_3 w
  · exact momentRow3_0_2_4 w
  · exact momentRow3_0_2_5 w
  · exact momentRow3_0_3_0 w
  · exact momentRow3_0_3_1 w
  · exact momentRow3_0_3_2 w
  · exact momentRow3_0_3_3 w
  · exact momentRow3_0_3_4 w
  · exact momentRow3_0_3_5 w
  · exact momentRow3_0_4_0 w
  · exact momentRow3_0_4_1 w
  · exact momentRow3_0_4_2 w
  · exact momentRow3_0_4_3 w
  · exact momentRow3_0_4_4 w
  · exact momentRow3_0_4_5 w
  · exact momentRow3_0_5_0 w
  · exact momentRow3_0_5_1 w
  · exact momentRow3_0_5_2 w
  · exact momentRow3_0_5_3 w
  · exact momentRow3_0_5_4 w
  · exact momentRow3_0_5_5 w
  · exact momentRow3_0_6_0 w
  · exact momentRow3_0_6_1 w
  · exact momentRow3_0_6_2 w
  · exact momentRow3_0_6_3 w
  · exact momentRow3_0_6_4 w
  · exact momentRow3_0_6_5 w
  · exact momentRow3_1_0_0 w
  · exact momentRow3_1_0_1 w
  · exact momentRow3_1_0_2 w
  · exact momentRow3_1_0_3 w
  · exact momentRow3_1_0_4 w
  · exact momentRow3_1_0_5 w
  · exact momentRow3_1_1_0 w
  · exact momentRow3_1_1_1 w
  · exact momentRow3_1_1_2 w
  · exact momentRow3_1_1_3 w
  · exact momentRow3_1_1_4 w
  · exact momentRow3_1_1_5 w
  · exact momentRow3_1_2_0 w
  · exact momentRow3_1_2_1 w
  · exact momentRow3_1_2_2 w
  · exact momentRow3_1_2_3 w
  · exact momentRow3_1_2_4 w
  · exact momentRow3_1_2_5 w
  · exact momentRow3_1_3_0 w
  · exact momentRow3_1_3_1 w
  · exact momentRow3_1_3_2 w
  · exact momentRow3_1_3_3 w
  · exact momentRow3_1_3_4 w
  · exact momentRow3_1_3_5 w
  · exact momentRow3_1_4_0 w
  · exact momentRow3_1_4_1 w
  · exact momentRow3_1_4_2 w
  · exact momentRow3_1_4_3 w
  · exact momentRow3_1_4_4 w
  · exact momentRow3_1_4_5 w
  · exact momentRow3_1_5_0 w
  · exact momentRow3_1_5_1 w
  · exact momentRow3_1_5_2 w
  · exact momentRow3_1_5_3 w
  · exact momentRow3_1_5_4 w
  · exact momentRow3_1_5_5 w
  · exact momentRow3_1_6_0 w
  · exact momentRow3_1_6_1 w
  · exact momentRow3_1_6_2 w
  · exact momentRow3_1_6_3 w
  · exact momentRow3_1_6_4 w
  · exact momentRow3_1_6_5 w
  · exact momentRow3_2_0_0 w
  · exact momentRow3_2_0_1 w
  · exact momentRow3_2_0_2 w
  · exact momentRow3_2_0_3 w
  · exact momentRow3_2_0_4 w
  · exact momentRow3_2_0_5 w
  · exact momentRow3_2_1_0 w
  · exact momentRow3_2_1_1 w
  · exact momentRow3_2_1_2 w
  · exact momentRow3_2_1_3 w
  · exact momentRow3_2_1_4 w
  · exact momentRow3_2_1_5 w
  · exact momentRow3_2_2_0 w
  · exact momentRow3_2_2_1 w
  · exact momentRow3_2_2_2 w
  · exact momentRow3_2_2_3 w
  · exact momentRow3_2_2_4 w
  · exact momentRow3_2_2_5 w
  · exact momentRow3_2_3_0 w
  · exact momentRow3_2_3_1 w
  · exact momentRow3_2_3_2 w
  · exact momentRow3_2_3_3 w
  · exact momentRow3_2_3_4 w
  · exact momentRow3_2_3_5 w
  · exact momentRow3_2_4_0 w
  · exact momentRow3_2_4_1 w
  · exact momentRow3_2_4_2 w
  · exact momentRow3_2_4_3 w
  · exact momentRow3_2_4_4 w
  · exact momentRow3_2_4_5 w
  · exact momentRow3_2_5_0 w
  · exact momentRow3_2_5_1 w
  · exact momentRow3_2_5_2 w
  · exact momentRow3_2_5_3 w
  · exact momentRow3_2_5_4 w
  · exact momentRow3_2_5_5 w
  · exact momentRow3_2_6_0 w
  · exact momentRow3_2_6_1 w
  · exact momentRow3_2_6_2 w
  · exact momentRow3_2_6_3 w
  · exact momentRow3_2_6_4 w
  · exact momentRow3_2_6_5 w
  · exact momentRow3_3_0_0 w
  · exact momentRow3_3_0_1 w
  · exact momentRow3_3_0_2 w
  · exact momentRow3_3_0_3 w
  · exact momentRow3_3_0_4 w
  · exact momentRow3_3_0_5 w
  · exact momentRow3_3_1_0 w
  · exact momentRow3_3_1_1 w
  · exact momentRow3_3_1_2 w
  · exact momentRow3_3_1_3 w
  · exact momentRow3_3_1_4 w
  · exact momentRow3_3_1_5 w
  · exact momentRow3_3_2_0 w
  · exact momentRow3_3_2_1 w
  · exact momentRow3_3_2_2 w
  · exact momentRow3_3_2_3 w
  · exact momentRow3_3_2_4 w
  · exact momentRow3_3_2_5 w
  · exact momentRow3_3_3_0 w
  · exact momentRow3_3_3_1 w
  · exact momentRow3_3_3_2 w
  · exact momentRow3_3_3_3 w
  · exact momentRow3_3_3_4 w
  · exact momentRow3_3_3_5 w
  · exact momentRow3_3_4_0 w
  · exact momentRow3_3_4_1 w
  · exact momentRow3_3_4_2 w
  · exact momentRow3_3_4_3 w
  · exact momentRow3_3_4_4 w
  · exact momentRow3_3_4_5 w
  · exact momentRow3_3_5_0 w
  · exact momentRow3_3_5_1 w
  · exact momentRow3_3_5_2 w
  · exact momentRow3_3_5_3 w
  · exact momentRow3_3_5_4 w
  · exact momentRow3_3_5_5 w
  · exact momentRow3_3_6_0 w
  · exact momentRow3_3_6_1 w
  · exact momentRow3_3_6_2 w
  · exact momentRow3_3_6_3 w
  · exact momentRow3_3_6_4 w
  · exact momentRow3_3_6_5 w
  · exact momentRow3_4_0_0 w
  · exact momentRow3_4_0_1 w
  · exact momentRow3_4_0_2 w
  · exact momentRow3_4_0_3 w
  · exact momentRow3_4_0_4 w
  · exact momentRow3_4_0_5 w
  · exact momentRow3_4_1_0 w
  · exact momentRow3_4_1_1 w
  · exact momentRow3_4_1_2 w
  · exact momentRow3_4_1_3 w
  · exact momentRow3_4_1_4 w
  · exact momentRow3_4_1_5 w
  · exact momentRow3_4_2_0 w
  · exact momentRow3_4_2_1 w
  · exact momentRow3_4_2_2 w
  · exact momentRow3_4_2_3 w
  · exact momentRow3_4_2_4 w
  · exact momentRow3_4_2_5 w
  · exact momentRow3_4_3_0 w
  · exact momentRow3_4_3_1 w
  · exact momentRow3_4_3_2 w
  · exact momentRow3_4_3_3 w
  · exact momentRow3_4_3_4 w
  · exact momentRow3_4_3_5 w
  · exact momentRow3_4_4_0 w
  · exact momentRow3_4_4_1 w
  · exact momentRow3_4_4_2 w
  · exact momentRow3_4_4_3 w
  · exact momentRow3_4_4_4 w
  · exact momentRow3_4_4_5 w
  · exact momentRow3_4_5_0 w
  · exact momentRow3_4_5_1 w
  · exact momentRow3_4_5_2 w
  · exact momentRow3_4_5_3 w
  · exact momentRow3_4_5_4 w
  · exact momentRow3_4_5_5 w
  · exact momentRow3_4_6_0 w
  · exact momentRow3_4_6_1 w
  · exact momentRow3_4_6_2 w
  · exact momentRow3_4_6_3 w
  · exact momentRow3_4_6_4 w
  · exact momentRow3_4_6_5 w
  · exact momentRow3_5_0_0 w
  · exact momentRow3_5_0_1 w
  · exact momentRow3_5_0_2 w
  · exact momentRow3_5_0_3 w
  · exact momentRow3_5_0_4 w
  · exact momentRow3_5_0_5 w
  · exact momentRow3_5_1_0 w
  · exact momentRow3_5_1_1 w
  · exact momentRow3_5_1_2 w
  · exact momentRow3_5_1_3 w
  · exact momentRow3_5_1_4 w
  · exact momentRow3_5_1_5 w
  · exact momentRow3_5_2_0 w
  · exact momentRow3_5_2_1 w
  · exact momentRow3_5_2_2 w
  · exact momentRow3_5_2_3 w
  · exact momentRow3_5_2_4 w
  · exact momentRow3_5_2_5 w
  · exact momentRow3_5_3_0 w
  · exact momentRow3_5_3_1 w
  · exact momentRow3_5_3_2 w
  · exact momentRow3_5_3_3 w
  · exact momentRow3_5_3_4 w
  · exact momentRow3_5_3_5 w
  · exact momentRow3_5_4_0 w
  · exact momentRow3_5_4_1 w
  · exact momentRow3_5_4_2 w
  · exact momentRow3_5_4_3 w
  · exact momentRow3_5_4_4 w
  · exact momentRow3_5_4_5 w
  · exact momentRow3_5_5_0 w
  · exact momentRow3_5_5_1 w
  · exact momentRow3_5_5_2 w
  · exact momentRow3_5_5_3 w
  · exact momentRow3_5_5_4 w
  · exact momentRow3_5_5_5 w
  · exact momentRow3_5_6_0 w
  · exact momentRow3_5_6_1 w
  · exact momentRow3_5_6_2 w
  · exact momentRow3_5_6_3 w
  · exact momentRow3_5_6_4 w
  · exact momentRow3_5_6_5 w
  · exact momentRow3_6_0_0 w
  · exact momentRow3_6_0_1 w
  · exact momentRow3_6_0_2 w
  · exact momentRow3_6_0_3 w
  · exact momentRow3_6_0_4 w
  · exact momentRow3_6_0_5 w
  · exact momentRow3_6_1_0 w
  · exact momentRow3_6_1_1 w
  · exact momentRow3_6_1_2 w
  · exact momentRow3_6_1_3 w
  · exact momentRow3_6_1_4 w
  · exact momentRow3_6_1_5 w
  · exact momentRow3_6_2_0 w
  · exact momentRow3_6_2_1 w
  · exact momentRow3_6_2_2 w
  · exact momentRow3_6_2_3 w
  · exact momentRow3_6_2_4 w
  · exact momentRow3_6_2_5 w
  · exact momentRow3_6_3_0 w
  · exact momentRow3_6_3_1 w
  · exact momentRow3_6_3_2 w
  · exact momentRow3_6_3_3 w
  · exact momentRow3_6_3_4 w
  · exact momentRow3_6_3_5 w
  · exact momentRow3_6_4_0 w
  · exact momentRow3_6_4_1 w
  · exact momentRow3_6_4_2 w
  · exact momentRow3_6_4_3 w
  · exact momentRow3_6_4_4 w
  · exact momentRow3_6_4_5 w
  · exact momentRow3_6_5_0 w
  · exact momentRow3_6_5_1 w
  · exact momentRow3_6_5_2 w
  · exact momentRow3_6_5_3 w
  · exact momentRow3_6_5_4 w
  · exact momentRow3_6_5_5 w
  · exact momentRow3_6_6_0 w
  · exact momentRow3_6_6_1 w
  · exact momentRow3_6_6_2 w
  · exact momentRow3_6_6_3 w
  · exact momentRow3_6_6_4 w
  · exact momentRow3_6_6_5 w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentFirst
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage1_eq (i : Fin 4) (j : Fin 7) (k : Fin 7) (l : Fin 6) (w : I) :
    momentStage1 i j k l w = bEval 4 (fun o => (momentPred i j k l o : ℝ) + 1) w := by
  fin_cases i
  · exact momentStage1_slice0 j k l w
  · exact momentStage1_slice1 j k l w
  · exact momentStage1_slice2 j k l w
  · exact momentStage1_slice3 j k l w
theorem momentStage1_one_le (i : Fin 4) (j : Fin 7) (k : Fin 7) (l : Fin 6) (w : I) :
    1 ≤ momentStage1 i j k l w := by
  rw [momentStage1_eq]
  apply bEval_one_le
  intro o
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentSecond0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_0 (u w : I) :
    momentStage2 0 0 0 u w = bEval 5 (fun l => momentStage1 0 0 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_1 (u w : I) :
    momentStage2 0 0 1 u w = bEval 5 (fun l => momentStage1 0 0 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_2 (u w : I) :
    momentStage2 0 0 2 u w = bEval 5 (fun l => momentStage1 0 0 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_3 (u w : I) :
    momentStage2 0 0 3 u w = bEval 5 (fun l => momentStage1 0 0 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_4 (u w : I) :
    momentStage2 0 0 4 u w = bEval 5 (fun l => momentStage1 0 0 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_5 (u w : I) :
    momentStage2 0 0 5 u w = bEval 5 (fun l => momentStage1 0 0 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_0_6 (u w : I) :
    momentStage2 0 0 6 u w = bEval 5 (fun l => momentStage1 0 0 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_0 (u w : I) :
    momentStage2 0 1 0 u w = bEval 5 (fun l => momentStage1 0 1 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_1 (u w : I) :
    momentStage2 0 1 1 u w = bEval 5 (fun l => momentStage1 0 1 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_2 (u w : I) :
    momentStage2 0 1 2 u w = bEval 5 (fun l => momentStage1 0 1 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_3 (u w : I) :
    momentStage2 0 1 3 u w = bEval 5 (fun l => momentStage1 0 1 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_4 (u w : I) :
    momentStage2 0 1 4 u w = bEval 5 (fun l => momentStage1 0 1 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_5 (u w : I) :
    momentStage2 0 1 5 u w = bEval 5 (fun l => momentStage1 0 1 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_1_6 (u w : I) :
    momentStage2 0 1 6 u w = bEval 5 (fun l => momentStage1 0 1 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_0 (u w : I) :
    momentStage2 0 2 0 u w = bEval 5 (fun l => momentStage1 0 2 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_1 (u w : I) :
    momentStage2 0 2 1 u w = bEval 5 (fun l => momentStage1 0 2 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_2 (u w : I) :
    momentStage2 0 2 2 u w = bEval 5 (fun l => momentStage1 0 2 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_3 (u w : I) :
    momentStage2 0 2 3 u w = bEval 5 (fun l => momentStage1 0 2 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_4 (u w : I) :
    momentStage2 0 2 4 u w = bEval 5 (fun l => momentStage1 0 2 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_5 (u w : I) :
    momentStage2 0 2 5 u w = bEval 5 (fun l => momentStage1 0 2 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_2_6 (u w : I) :
    momentStage2 0 2 6 u w = bEval 5 (fun l => momentStage1 0 2 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_0 (u w : I) :
    momentStage2 0 3 0 u w = bEval 5 (fun l => momentStage1 0 3 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_1 (u w : I) :
    momentStage2 0 3 1 u w = bEval 5 (fun l => momentStage1 0 3 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_2 (u w : I) :
    momentStage2 0 3 2 u w = bEval 5 (fun l => momentStage1 0 3 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_3 (u w : I) :
    momentStage2 0 3 3 u w = bEval 5 (fun l => momentStage1 0 3 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_4 (u w : I) :
    momentStage2 0 3 4 u w = bEval 5 (fun l => momentStage1 0 3 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_5 (u w : I) :
    momentStage2 0 3 5 u w = bEval 5 (fun l => momentStage1 0 3 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_3_6 (u w : I) :
    momentStage2 0 3 6 u w = bEval 5 (fun l => momentStage1 0 3 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_0 (u w : I) :
    momentStage2 0 4 0 u w = bEval 5 (fun l => momentStage1 0 4 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_1 (u w : I) :
    momentStage2 0 4 1 u w = bEval 5 (fun l => momentStage1 0 4 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_2 (u w : I) :
    momentStage2 0 4 2 u w = bEval 5 (fun l => momentStage1 0 4 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_3 (u w : I) :
    momentStage2 0 4 3 u w = bEval 5 (fun l => momentStage1 0 4 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_4 (u w : I) :
    momentStage2 0 4 4 u w = bEval 5 (fun l => momentStage1 0 4 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_5 (u w : I) :
    momentStage2 0 4 5 u w = bEval 5 (fun l => momentStage1 0 4 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_4_6 (u w : I) :
    momentStage2 0 4 6 u w = bEval 5 (fun l => momentStage1 0 4 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_0 (u w : I) :
    momentStage2 0 5 0 u w = bEval 5 (fun l => momentStage1 0 5 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_1 (u w : I) :
    momentStage2 0 5 1 u w = bEval 5 (fun l => momentStage1 0 5 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_2 (u w : I) :
    momentStage2 0 5 2 u w = bEval 5 (fun l => momentStage1 0 5 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_3 (u w : I) :
    momentStage2 0 5 3 u w = bEval 5 (fun l => momentStage1 0 5 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_4 (u w : I) :
    momentStage2 0 5 4 u w = bEval 5 (fun l => momentStage1 0 5 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_5 (u w : I) :
    momentStage2 0 5 5 u w = bEval 5 (fun l => momentStage1 0 5 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_5_6 (u w : I) :
    momentStage2 0 5 6 u w = bEval 5 (fun l => momentStage1 0 5 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_0 (u w : I) :
    momentStage2 0 6 0 u w = bEval 5 (fun l => momentStage1 0 6 0 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_1 (u w : I) :
    momentStage2 0 6 1 u w = bEval 5 (fun l => momentStage1 0 6 1 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_2 (u w : I) :
    momentStage2 0 6 2 u w = bEval 5 (fun l => momentStage1 0 6 2 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_3 (u w : I) :
    momentStage2 0 6 3 u w = bEval 5 (fun l => momentStage1 0 6 3 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_4 (u w : I) :
    momentStage2 0 6 4 u w = bEval 5 (fun l => momentStage1 0 6 4 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_5 (u w : I) :
    momentStage2 0 6 5 u w = bEval 5 (fun l => momentStage1 0 6 5 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_0_6_6 (u w : I) :
    momentStage2 0 6 6 u w = bEval 5 (fun l => momentStage1 0 6 6 l w) u := by
  simp only [momentStage2, momentStage2Slice0, bEval, momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentStage2_slice0 (j k : Fin 7) (u w : I) :
    momentStage2 0 j k u w = bEval 5 (fun l => momentStage1 0 j k l w) u := by
  fin_cases j <;> fin_cases k
  · exact momentStage2_row_0_0_0 u w
  · exact momentStage2_row_0_0_1 u w
  · exact momentStage2_row_0_0_2 u w
  · exact momentStage2_row_0_0_3 u w
  · exact momentStage2_row_0_0_4 u w
  · exact momentStage2_row_0_0_5 u w
  · exact momentStage2_row_0_0_6 u w
  · exact momentStage2_row_0_1_0 u w
  · exact momentStage2_row_0_1_1 u w
  · exact momentStage2_row_0_1_2 u w
  · exact momentStage2_row_0_1_3 u w
  · exact momentStage2_row_0_1_4 u w
  · exact momentStage2_row_0_1_5 u w
  · exact momentStage2_row_0_1_6 u w
  · exact momentStage2_row_0_2_0 u w
  · exact momentStage2_row_0_2_1 u w
  · exact momentStage2_row_0_2_2 u w
  · exact momentStage2_row_0_2_3 u w
  · exact momentStage2_row_0_2_4 u w
  · exact momentStage2_row_0_2_5 u w
  · exact momentStage2_row_0_2_6 u w
  · exact momentStage2_row_0_3_0 u w
  · exact momentStage2_row_0_3_1 u w
  · exact momentStage2_row_0_3_2 u w
  · exact momentStage2_row_0_3_3 u w
  · exact momentStage2_row_0_3_4 u w
  · exact momentStage2_row_0_3_5 u w
  · exact momentStage2_row_0_3_6 u w
  · exact momentStage2_row_0_4_0 u w
  · exact momentStage2_row_0_4_1 u w
  · exact momentStage2_row_0_4_2 u w
  · exact momentStage2_row_0_4_3 u w
  · exact momentStage2_row_0_4_4 u w
  · exact momentStage2_row_0_4_5 u w
  · exact momentStage2_row_0_4_6 u w
  · exact momentStage2_row_0_5_0 u w
  · exact momentStage2_row_0_5_1 u w
  · exact momentStage2_row_0_5_2 u w
  · exact momentStage2_row_0_5_3 u w
  · exact momentStage2_row_0_5_4 u w
  · exact momentStage2_row_0_5_5 u w
  · exact momentStage2_row_0_5_6 u w
  · exact momentStage2_row_0_6_0 u w
  · exact momentStage2_row_0_6_1 u w
  · exact momentStage2_row_0_6_2 u w
  · exact momentStage2_row_0_6_3 u w
  · exact momentStage2_row_0_6_4 u w
  · exact momentStage2_row_0_6_5 u w
  · exact momentStage2_row_0_6_6 u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentSecond1
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_0 (u w : I) :
    momentStage2 1 0 0 u w = bEval 5 (fun l => momentStage1 1 0 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_1 (u w : I) :
    momentStage2 1 0 1 u w = bEval 5 (fun l => momentStage1 1 0 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_2 (u w : I) :
    momentStage2 1 0 2 u w = bEval 5 (fun l => momentStage1 1 0 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_3 (u w : I) :
    momentStage2 1 0 3 u w = bEval 5 (fun l => momentStage1 1 0 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_4 (u w : I) :
    momentStage2 1 0 4 u w = bEval 5 (fun l => momentStage1 1 0 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_5 (u w : I) :
    momentStage2 1 0 5 u w = bEval 5 (fun l => momentStage1 1 0 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_0_6 (u w : I) :
    momentStage2 1 0 6 u w = bEval 5 (fun l => momentStage1 1 0 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_0 (u w : I) :
    momentStage2 1 1 0 u w = bEval 5 (fun l => momentStage1 1 1 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_1 (u w : I) :
    momentStage2 1 1 1 u w = bEval 5 (fun l => momentStage1 1 1 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_2 (u w : I) :
    momentStage2 1 1 2 u w = bEval 5 (fun l => momentStage1 1 1 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_3 (u w : I) :
    momentStage2 1 1 3 u w = bEval 5 (fun l => momentStage1 1 1 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_4 (u w : I) :
    momentStage2 1 1 4 u w = bEval 5 (fun l => momentStage1 1 1 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_5 (u w : I) :
    momentStage2 1 1 5 u w = bEval 5 (fun l => momentStage1 1 1 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_1_6 (u w : I) :
    momentStage2 1 1 6 u w = bEval 5 (fun l => momentStage1 1 1 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_0 (u w : I) :
    momentStage2 1 2 0 u w = bEval 5 (fun l => momentStage1 1 2 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_1 (u w : I) :
    momentStage2 1 2 1 u w = bEval 5 (fun l => momentStage1 1 2 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_2 (u w : I) :
    momentStage2 1 2 2 u w = bEval 5 (fun l => momentStage1 1 2 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_3 (u w : I) :
    momentStage2 1 2 3 u w = bEval 5 (fun l => momentStage1 1 2 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_4 (u w : I) :
    momentStage2 1 2 4 u w = bEval 5 (fun l => momentStage1 1 2 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_5 (u w : I) :
    momentStage2 1 2 5 u w = bEval 5 (fun l => momentStage1 1 2 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_2_6 (u w : I) :
    momentStage2 1 2 6 u w = bEval 5 (fun l => momentStage1 1 2 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_0 (u w : I) :
    momentStage2 1 3 0 u w = bEval 5 (fun l => momentStage1 1 3 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_1 (u w : I) :
    momentStage2 1 3 1 u w = bEval 5 (fun l => momentStage1 1 3 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_2 (u w : I) :
    momentStage2 1 3 2 u w = bEval 5 (fun l => momentStage1 1 3 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_3 (u w : I) :
    momentStage2 1 3 3 u w = bEval 5 (fun l => momentStage1 1 3 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_4 (u w : I) :
    momentStage2 1 3 4 u w = bEval 5 (fun l => momentStage1 1 3 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_5 (u w : I) :
    momentStage2 1 3 5 u w = bEval 5 (fun l => momentStage1 1 3 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_3_6 (u w : I) :
    momentStage2 1 3 6 u w = bEval 5 (fun l => momentStage1 1 3 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_0 (u w : I) :
    momentStage2 1 4 0 u w = bEval 5 (fun l => momentStage1 1 4 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_1 (u w : I) :
    momentStage2 1 4 1 u w = bEval 5 (fun l => momentStage1 1 4 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_2 (u w : I) :
    momentStage2 1 4 2 u w = bEval 5 (fun l => momentStage1 1 4 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_3 (u w : I) :
    momentStage2 1 4 3 u w = bEval 5 (fun l => momentStage1 1 4 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_4 (u w : I) :
    momentStage2 1 4 4 u w = bEval 5 (fun l => momentStage1 1 4 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_5 (u w : I) :
    momentStage2 1 4 5 u w = bEval 5 (fun l => momentStage1 1 4 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_4_6 (u w : I) :
    momentStage2 1 4 6 u w = bEval 5 (fun l => momentStage1 1 4 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_0 (u w : I) :
    momentStage2 1 5 0 u w = bEval 5 (fun l => momentStage1 1 5 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_1 (u w : I) :
    momentStage2 1 5 1 u w = bEval 5 (fun l => momentStage1 1 5 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_2 (u w : I) :
    momentStage2 1 5 2 u w = bEval 5 (fun l => momentStage1 1 5 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_3 (u w : I) :
    momentStage2 1 5 3 u w = bEval 5 (fun l => momentStage1 1 5 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_4 (u w : I) :
    momentStage2 1 5 4 u w = bEval 5 (fun l => momentStage1 1 5 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_5 (u w : I) :
    momentStage2 1 5 5 u w = bEval 5 (fun l => momentStage1 1 5 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_5_6 (u w : I) :
    momentStage2 1 5 6 u w = bEval 5 (fun l => momentStage1 1 5 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_0 (u w : I) :
    momentStage2 1 6 0 u w = bEval 5 (fun l => momentStage1 1 6 0 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_1 (u w : I) :
    momentStage2 1 6 1 u w = bEval 5 (fun l => momentStage1 1 6 1 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_2 (u w : I) :
    momentStage2 1 6 2 u w = bEval 5 (fun l => momentStage1 1 6 2 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_3 (u w : I) :
    momentStage2 1 6 3 u w = bEval 5 (fun l => momentStage1 1 6 3 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_4 (u w : I) :
    momentStage2 1 6 4 u w = bEval 5 (fun l => momentStage1 1 6 4 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_5 (u w : I) :
    momentStage2 1 6 5 u w = bEval 5 (fun l => momentStage1 1 6 5 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_1_6_6 (u w : I) :
    momentStage2 1 6 6 u w = bEval 5 (fun l => momentStage1 1 6 6 l w) u := by
  simp only [momentStage2, momentStage2Slice1, bEval, momentStage1, momentStage1Slice1, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentStage2_slice1 (j k : Fin 7) (u w : I) :
    momentStage2 1 j k u w = bEval 5 (fun l => momentStage1 1 j k l w) u := by
  fin_cases j <;> fin_cases k
  · exact momentStage2_row_1_0_0 u w
  · exact momentStage2_row_1_0_1 u w
  · exact momentStage2_row_1_0_2 u w
  · exact momentStage2_row_1_0_3 u w
  · exact momentStage2_row_1_0_4 u w
  · exact momentStage2_row_1_0_5 u w
  · exact momentStage2_row_1_0_6 u w
  · exact momentStage2_row_1_1_0 u w
  · exact momentStage2_row_1_1_1 u w
  · exact momentStage2_row_1_1_2 u w
  · exact momentStage2_row_1_1_3 u w
  · exact momentStage2_row_1_1_4 u w
  · exact momentStage2_row_1_1_5 u w
  · exact momentStage2_row_1_1_6 u w
  · exact momentStage2_row_1_2_0 u w
  · exact momentStage2_row_1_2_1 u w
  · exact momentStage2_row_1_2_2 u w
  · exact momentStage2_row_1_2_3 u w
  · exact momentStage2_row_1_2_4 u w
  · exact momentStage2_row_1_2_5 u w
  · exact momentStage2_row_1_2_6 u w
  · exact momentStage2_row_1_3_0 u w
  · exact momentStage2_row_1_3_1 u w
  · exact momentStage2_row_1_3_2 u w
  · exact momentStage2_row_1_3_3 u w
  · exact momentStage2_row_1_3_4 u w
  · exact momentStage2_row_1_3_5 u w
  · exact momentStage2_row_1_3_6 u w
  · exact momentStage2_row_1_4_0 u w
  · exact momentStage2_row_1_4_1 u w
  · exact momentStage2_row_1_4_2 u w
  · exact momentStage2_row_1_4_3 u w
  · exact momentStage2_row_1_4_4 u w
  · exact momentStage2_row_1_4_5 u w
  · exact momentStage2_row_1_4_6 u w
  · exact momentStage2_row_1_5_0 u w
  · exact momentStage2_row_1_5_1 u w
  · exact momentStage2_row_1_5_2 u w
  · exact momentStage2_row_1_5_3 u w
  · exact momentStage2_row_1_5_4 u w
  · exact momentStage2_row_1_5_5 u w
  · exact momentStage2_row_1_5_6 u w
  · exact momentStage2_row_1_6_0 u w
  · exact momentStage2_row_1_6_1 u w
  · exact momentStage2_row_1_6_2 u w
  · exact momentStage2_row_1_6_3 u w
  · exact momentStage2_row_1_6_4 u w
  · exact momentStage2_row_1_6_5 u w
  · exact momentStage2_row_1_6_6 u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentSecond2
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_0 (u w : I) :
    momentStage2 2 0 0 u w = bEval 5 (fun l => momentStage1 2 0 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_1 (u w : I) :
    momentStage2 2 0 1 u w = bEval 5 (fun l => momentStage1 2 0 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_2 (u w : I) :
    momentStage2 2 0 2 u w = bEval 5 (fun l => momentStage1 2 0 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_3 (u w : I) :
    momentStage2 2 0 3 u w = bEval 5 (fun l => momentStage1 2 0 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_4 (u w : I) :
    momentStage2 2 0 4 u w = bEval 5 (fun l => momentStage1 2 0 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_5 (u w : I) :
    momentStage2 2 0 5 u w = bEval 5 (fun l => momentStage1 2 0 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_0_6 (u w : I) :
    momentStage2 2 0 6 u w = bEval 5 (fun l => momentStage1 2 0 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_0 (u w : I) :
    momentStage2 2 1 0 u w = bEval 5 (fun l => momentStage1 2 1 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_1 (u w : I) :
    momentStage2 2 1 1 u w = bEval 5 (fun l => momentStage1 2 1 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_2 (u w : I) :
    momentStage2 2 1 2 u w = bEval 5 (fun l => momentStage1 2 1 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_3 (u w : I) :
    momentStage2 2 1 3 u w = bEval 5 (fun l => momentStage1 2 1 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_4 (u w : I) :
    momentStage2 2 1 4 u w = bEval 5 (fun l => momentStage1 2 1 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_5 (u w : I) :
    momentStage2 2 1 5 u w = bEval 5 (fun l => momentStage1 2 1 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_1_6 (u w : I) :
    momentStage2 2 1 6 u w = bEval 5 (fun l => momentStage1 2 1 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_0 (u w : I) :
    momentStage2 2 2 0 u w = bEval 5 (fun l => momentStage1 2 2 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_1 (u w : I) :
    momentStage2 2 2 1 u w = bEval 5 (fun l => momentStage1 2 2 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_2 (u w : I) :
    momentStage2 2 2 2 u w = bEval 5 (fun l => momentStage1 2 2 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_3 (u w : I) :
    momentStage2 2 2 3 u w = bEval 5 (fun l => momentStage1 2 2 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_4 (u w : I) :
    momentStage2 2 2 4 u w = bEval 5 (fun l => momentStage1 2 2 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_5 (u w : I) :
    momentStage2 2 2 5 u w = bEval 5 (fun l => momentStage1 2 2 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_2_6 (u w : I) :
    momentStage2 2 2 6 u w = bEval 5 (fun l => momentStage1 2 2 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_0 (u w : I) :
    momentStage2 2 3 0 u w = bEval 5 (fun l => momentStage1 2 3 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_1 (u w : I) :
    momentStage2 2 3 1 u w = bEval 5 (fun l => momentStage1 2 3 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_2 (u w : I) :
    momentStage2 2 3 2 u w = bEval 5 (fun l => momentStage1 2 3 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_3 (u w : I) :
    momentStage2 2 3 3 u w = bEval 5 (fun l => momentStage1 2 3 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_4 (u w : I) :
    momentStage2 2 3 4 u w = bEval 5 (fun l => momentStage1 2 3 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_5 (u w : I) :
    momentStage2 2 3 5 u w = bEval 5 (fun l => momentStage1 2 3 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_3_6 (u w : I) :
    momentStage2 2 3 6 u w = bEval 5 (fun l => momentStage1 2 3 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_0 (u w : I) :
    momentStage2 2 4 0 u w = bEval 5 (fun l => momentStage1 2 4 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_1 (u w : I) :
    momentStage2 2 4 1 u w = bEval 5 (fun l => momentStage1 2 4 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_2 (u w : I) :
    momentStage2 2 4 2 u w = bEval 5 (fun l => momentStage1 2 4 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_3 (u w : I) :
    momentStage2 2 4 3 u w = bEval 5 (fun l => momentStage1 2 4 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_4 (u w : I) :
    momentStage2 2 4 4 u w = bEval 5 (fun l => momentStage1 2 4 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_5 (u w : I) :
    momentStage2 2 4 5 u w = bEval 5 (fun l => momentStage1 2 4 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_4_6 (u w : I) :
    momentStage2 2 4 6 u w = bEval 5 (fun l => momentStage1 2 4 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_0 (u w : I) :
    momentStage2 2 5 0 u w = bEval 5 (fun l => momentStage1 2 5 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_1 (u w : I) :
    momentStage2 2 5 1 u w = bEval 5 (fun l => momentStage1 2 5 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_2 (u w : I) :
    momentStage2 2 5 2 u w = bEval 5 (fun l => momentStage1 2 5 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_3 (u w : I) :
    momentStage2 2 5 3 u w = bEval 5 (fun l => momentStage1 2 5 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_4 (u w : I) :
    momentStage2 2 5 4 u w = bEval 5 (fun l => momentStage1 2 5 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_5 (u w : I) :
    momentStage2 2 5 5 u w = bEval 5 (fun l => momentStage1 2 5 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_5_6 (u w : I) :
    momentStage2 2 5 6 u w = bEval 5 (fun l => momentStage1 2 5 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_0 (u w : I) :
    momentStage2 2 6 0 u w = bEval 5 (fun l => momentStage1 2 6 0 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_1 (u w : I) :
    momentStage2 2 6 1 u w = bEval 5 (fun l => momentStage1 2 6 1 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_2 (u w : I) :
    momentStage2 2 6 2 u w = bEval 5 (fun l => momentStage1 2 6 2 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_3 (u w : I) :
    momentStage2 2 6 3 u w = bEval 5 (fun l => momentStage1 2 6 3 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_4 (u w : I) :
    momentStage2 2 6 4 u w = bEval 5 (fun l => momentStage1 2 6 4 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_5 (u w : I) :
    momentStage2 2 6 5 u w = bEval 5 (fun l => momentStage1 2 6 5 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_2_6_6 (u w : I) :
    momentStage2 2 6 6 u w = bEval 5 (fun l => momentStage1 2 6 6 l w) u := by
  simp only [momentStage2, momentStage2Slice2, bEval, momentStage1, momentStage1Slice2, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentStage2_slice2 (j k : Fin 7) (u w : I) :
    momentStage2 2 j k u w = bEval 5 (fun l => momentStage1 2 j k l w) u := by
  fin_cases j <;> fin_cases k
  · exact momentStage2_row_2_0_0 u w
  · exact momentStage2_row_2_0_1 u w
  · exact momentStage2_row_2_0_2 u w
  · exact momentStage2_row_2_0_3 u w
  · exact momentStage2_row_2_0_4 u w
  · exact momentStage2_row_2_0_5 u w
  · exact momentStage2_row_2_0_6 u w
  · exact momentStage2_row_2_1_0 u w
  · exact momentStage2_row_2_1_1 u w
  · exact momentStage2_row_2_1_2 u w
  · exact momentStage2_row_2_1_3 u w
  · exact momentStage2_row_2_1_4 u w
  · exact momentStage2_row_2_1_5 u w
  · exact momentStage2_row_2_1_6 u w
  · exact momentStage2_row_2_2_0 u w
  · exact momentStage2_row_2_2_1 u w
  · exact momentStage2_row_2_2_2 u w
  · exact momentStage2_row_2_2_3 u w
  · exact momentStage2_row_2_2_4 u w
  · exact momentStage2_row_2_2_5 u w
  · exact momentStage2_row_2_2_6 u w
  · exact momentStage2_row_2_3_0 u w
  · exact momentStage2_row_2_3_1 u w
  · exact momentStage2_row_2_3_2 u w
  · exact momentStage2_row_2_3_3 u w
  · exact momentStage2_row_2_3_4 u w
  · exact momentStage2_row_2_3_5 u w
  · exact momentStage2_row_2_3_6 u w
  · exact momentStage2_row_2_4_0 u w
  · exact momentStage2_row_2_4_1 u w
  · exact momentStage2_row_2_4_2 u w
  · exact momentStage2_row_2_4_3 u w
  · exact momentStage2_row_2_4_4 u w
  · exact momentStage2_row_2_4_5 u w
  · exact momentStage2_row_2_4_6 u w
  · exact momentStage2_row_2_5_0 u w
  · exact momentStage2_row_2_5_1 u w
  · exact momentStage2_row_2_5_2 u w
  · exact momentStage2_row_2_5_3 u w
  · exact momentStage2_row_2_5_4 u w
  · exact momentStage2_row_2_5_5 u w
  · exact momentStage2_row_2_5_6 u w
  · exact momentStage2_row_2_6_0 u w
  · exact momentStage2_row_2_6_1 u w
  · exact momentStage2_row_2_6_2 u w
  · exact momentStage2_row_2_6_3 u w
  · exact momentStage2_row_2_6_4 u w
  · exact momentStage2_row_2_6_5 u w
  · exact momentStage2_row_2_6_6 u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentSecond3
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_0 (u w : I) :
    momentStage2 3 0 0 u w = bEval 5 (fun l => momentStage1 3 0 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_1 (u w : I) :
    momentStage2 3 0 1 u w = bEval 5 (fun l => momentStage1 3 0 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_2 (u w : I) :
    momentStage2 3 0 2 u w = bEval 5 (fun l => momentStage1 3 0 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_3 (u w : I) :
    momentStage2 3 0 3 u w = bEval 5 (fun l => momentStage1 3 0 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_4 (u w : I) :
    momentStage2 3 0 4 u w = bEval 5 (fun l => momentStage1 3 0 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_5 (u w : I) :
    momentStage2 3 0 5 u w = bEval 5 (fun l => momentStage1 3 0 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_0_6 (u w : I) :
    momentStage2 3 0 6 u w = bEval 5 (fun l => momentStage1 3 0 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_0 (u w : I) :
    momentStage2 3 1 0 u w = bEval 5 (fun l => momentStage1 3 1 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_1 (u w : I) :
    momentStage2 3 1 1 u w = bEval 5 (fun l => momentStage1 3 1 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_2 (u w : I) :
    momentStage2 3 1 2 u w = bEval 5 (fun l => momentStage1 3 1 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_3 (u w : I) :
    momentStage2 3 1 3 u w = bEval 5 (fun l => momentStage1 3 1 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_4 (u w : I) :
    momentStage2 3 1 4 u w = bEval 5 (fun l => momentStage1 3 1 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_5 (u w : I) :
    momentStage2 3 1 5 u w = bEval 5 (fun l => momentStage1 3 1 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_1_6 (u w : I) :
    momentStage2 3 1 6 u w = bEval 5 (fun l => momentStage1 3 1 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_0 (u w : I) :
    momentStage2 3 2 0 u w = bEval 5 (fun l => momentStage1 3 2 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_1 (u w : I) :
    momentStage2 3 2 1 u w = bEval 5 (fun l => momentStage1 3 2 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_2 (u w : I) :
    momentStage2 3 2 2 u w = bEval 5 (fun l => momentStage1 3 2 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_3 (u w : I) :
    momentStage2 3 2 3 u w = bEval 5 (fun l => momentStage1 3 2 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_4 (u w : I) :
    momentStage2 3 2 4 u w = bEval 5 (fun l => momentStage1 3 2 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_5 (u w : I) :
    momentStage2 3 2 5 u w = bEval 5 (fun l => momentStage1 3 2 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_2_6 (u w : I) :
    momentStage2 3 2 6 u w = bEval 5 (fun l => momentStage1 3 2 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_0 (u w : I) :
    momentStage2 3 3 0 u w = bEval 5 (fun l => momentStage1 3 3 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_1 (u w : I) :
    momentStage2 3 3 1 u w = bEval 5 (fun l => momentStage1 3 3 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_2 (u w : I) :
    momentStage2 3 3 2 u w = bEval 5 (fun l => momentStage1 3 3 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_3 (u w : I) :
    momentStage2 3 3 3 u w = bEval 5 (fun l => momentStage1 3 3 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_4 (u w : I) :
    momentStage2 3 3 4 u w = bEval 5 (fun l => momentStage1 3 3 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_5 (u w : I) :
    momentStage2 3 3 5 u w = bEval 5 (fun l => momentStage1 3 3 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_3_6 (u w : I) :
    momentStage2 3 3 6 u w = bEval 5 (fun l => momentStage1 3 3 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_0 (u w : I) :
    momentStage2 3 4 0 u w = bEval 5 (fun l => momentStage1 3 4 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_1 (u w : I) :
    momentStage2 3 4 1 u w = bEval 5 (fun l => momentStage1 3 4 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_2 (u w : I) :
    momentStage2 3 4 2 u w = bEval 5 (fun l => momentStage1 3 4 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_3 (u w : I) :
    momentStage2 3 4 3 u w = bEval 5 (fun l => momentStage1 3 4 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_4 (u w : I) :
    momentStage2 3 4 4 u w = bEval 5 (fun l => momentStage1 3 4 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_5 (u w : I) :
    momentStage2 3 4 5 u w = bEval 5 (fun l => momentStage1 3 4 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_4_6 (u w : I) :
    momentStage2 3 4 6 u w = bEval 5 (fun l => momentStage1 3 4 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_0 (u w : I) :
    momentStage2 3 5 0 u w = bEval 5 (fun l => momentStage1 3 5 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_1 (u w : I) :
    momentStage2 3 5 1 u w = bEval 5 (fun l => momentStage1 3 5 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_2 (u w : I) :
    momentStage2 3 5 2 u w = bEval 5 (fun l => momentStage1 3 5 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_3 (u w : I) :
    momentStage2 3 5 3 u w = bEval 5 (fun l => momentStage1 3 5 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_4 (u w : I) :
    momentStage2 3 5 4 u w = bEval 5 (fun l => momentStage1 3 5 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_5 (u w : I) :
    momentStage2 3 5 5 u w = bEval 5 (fun l => momentStage1 3 5 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_5_6 (u w : I) :
    momentStage2 3 5 6 u w = bEval 5 (fun l => momentStage1 3 5 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_0 (u w : I) :
    momentStage2 3 6 0 u w = bEval 5 (fun l => momentStage1 3 6 0 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_1 (u w : I) :
    momentStage2 3 6 1 u w = bEval 5 (fun l => momentStage1 3 6 1 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_2 (u w : I) :
    momentStage2 3 6 2 u w = bEval 5 (fun l => momentStage1 3 6 2 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_3 (u w : I) :
    momentStage2 3 6 3 u w = bEval 5 (fun l => momentStage1 3 6 3 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_4 (u w : I) :
    momentStage2 3 6 4 u w = bEval 5 (fun l => momentStage1 3 6 4 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_5 (u w : I) :
    momentStage2 3 6 5 u w = bEval 5 (fun l => momentStage1 3 6 5 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_row_3_6_6 (u w : I) :
    momentStage2 3 6 6 u w = bEval 5 (fun l => momentStage1 3 6 6 l w) u := by
  simp only [momentStage2, momentStage2Slice3, bEval, momentStage1, momentStage1Slice3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentStage2_slice3 (j k : Fin 7) (u w : I) :
    momentStage2 3 j k u w = bEval 5 (fun l => momentStage1 3 j k l w) u := by
  fin_cases j <;> fin_cases k
  · exact momentStage2_row_3_0_0 u w
  · exact momentStage2_row_3_0_1 u w
  · exact momentStage2_row_3_0_2 u w
  · exact momentStage2_row_3_0_3 u w
  · exact momentStage2_row_3_0_4 u w
  · exact momentStage2_row_3_0_5 u w
  · exact momentStage2_row_3_0_6 u w
  · exact momentStage2_row_3_1_0 u w
  · exact momentStage2_row_3_1_1 u w
  · exact momentStage2_row_3_1_2 u w
  · exact momentStage2_row_3_1_3 u w
  · exact momentStage2_row_3_1_4 u w
  · exact momentStage2_row_3_1_5 u w
  · exact momentStage2_row_3_1_6 u w
  · exact momentStage2_row_3_2_0 u w
  · exact momentStage2_row_3_2_1 u w
  · exact momentStage2_row_3_2_2 u w
  · exact momentStage2_row_3_2_3 u w
  · exact momentStage2_row_3_2_4 u w
  · exact momentStage2_row_3_2_5 u w
  · exact momentStage2_row_3_2_6 u w
  · exact momentStage2_row_3_3_0 u w
  · exact momentStage2_row_3_3_1 u w
  · exact momentStage2_row_3_3_2 u w
  · exact momentStage2_row_3_3_3 u w
  · exact momentStage2_row_3_3_4 u w
  · exact momentStage2_row_3_3_5 u w
  · exact momentStage2_row_3_3_6 u w
  · exact momentStage2_row_3_4_0 u w
  · exact momentStage2_row_3_4_1 u w
  · exact momentStage2_row_3_4_2 u w
  · exact momentStage2_row_3_4_3 u w
  · exact momentStage2_row_3_4_4 u w
  · exact momentStage2_row_3_4_5 u w
  · exact momentStage2_row_3_4_6 u w
  · exact momentStage2_row_3_5_0 u w
  · exact momentStage2_row_3_5_1 u w
  · exact momentStage2_row_3_5_2 u w
  · exact momentStage2_row_3_5_3 u w
  · exact momentStage2_row_3_5_4 u w
  · exact momentStage2_row_3_5_5 u w
  · exact momentStage2_row_3_5_6 u w
  · exact momentStage2_row_3_6_0 u w
  · exact momentStage2_row_3_6_1 u w
  · exact momentStage2_row_3_6_2 u w
  · exact momentStage2_row_3_6_3 u w
  · exact momentStage2_row_3_6_4 u w
  · exact momentStage2_row_3_6_5 u w
  · exact momentStage2_row_3_6_6 u w
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMomentSecond
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem momentStage2_eq (i : Fin 4) (j : Fin 7) (k : Fin 7) (u w : I) :
    momentStage2 i j k u w = bEval 5 (fun l => momentStage1 i j k l w) u := by
  fin_cases i
  · exact momentStage2_slice0 j k u w
  · exact momentStage2_slice1 j k u w
  · exact momentStage2_slice2 j k u w
  · exact momentStage2_slice3 j k u w
theorem momentStage2_one_le (i : Fin 4) (j : Fin 7) (k : Fin 7) (u w : I) :
    1 ≤ momentStage2 i j k u w := by
  rw [momentStage2_eq]
  apply bEval_one_le
  intro l
  exact momentStage1_one_le i j k l w
end Erdos1017.EmptySatCornerHard
end
end
