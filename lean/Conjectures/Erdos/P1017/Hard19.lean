import Conjectures.Erdos.P1017.Hard18

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- EmptySatCornerHardLowerFourth
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem lowerStage4_eq (x y z u : I) :
    lowerStage4 x y z u = bEval 3 (fun i => lowerStage3 i y z u) x := by
  simp only [lowerStage4, bEval, lowerStage3, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [bernstein_apply, Nat.choose]
  ring
theorem lowerStage4_one_le (x y z u : I) :
    1 ≤ lowerStage4 x y z u := by
  rw [lowerStage4_eq]
  apply bEval_one_le
  intro i
  exact lowerStage3_one_le i y z u
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLowerIdentity
section
noncomputable section
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
private def cubicInterpolation (a b c d x : ℝ) : ℝ :=
  a + x * (b - a) + x * (x - 1) / 2 * (c - 2 * b + a) +
    x * (x - 1) * (x - 2) / 6 * (d - 3 * c + 3 * b - a)
private theorem cubic_horner_interpolation (a b c d x : ℝ) :
    a + x * (b + x * (c + x * d)) =
      cubicInterpolation (a + 0 * (b + 0 * (c + 0 * d)))
        (a + 1 * (b + 1 * (c + 1 * d)))
        (a + 2 * (b + 2 * (c + 2 * d)))
        (a + 3 * (b + 3 * (c + 3 * d))) x := by
  unfold cubicInterpolation
  ring
private theorem homogeneousZero_interpolation (A E L n d x : ℝ) :
    homogeneousZero (hardDelta x) A E L n d =
      cubicInterpolation (homogeneousZero (hardDelta 0) A E L n d)
        (homogeneousZero (hardDelta 1) A E L n d)
        (homogeneousZero (hardDelta 2) A E L n d)
        (homogeneousZero (hardDelta 3) A E L n d) x := by
  simp only [cubicInterpolation, homogeneousZero, hardDelta, gamma, en, enFactor, Nmax,
    b, Bc, P0, baseCredit, baseDifference]
  ring
private theorem lowerStage4_interpolation (x y z u : ℝ) :
    lowerStage4 x y z u =
      cubicInterpolation (lowerStage4 0 y z u) (lowerStage4 1 y z u)
        (lowerStage4 2 y z u) (lowerStage4 3 y z u) x := by
  unfold lowerStage4
  apply cubic_horner_interpolation
private theorem lower_chart_zero (y z u : ℝ) :
    (1896652800000000000000000000000000000000 : ℝ) *
      homogeneousZero (hardDelta 0) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u)
        ((hardL (hardA y) (hardE z) u + hardE z) * hardL (hardA y) (hardE z) u)
        (hardE z) = lowerStage4 0 y z u := by
  simp only [lowerStage4, zero_mul, add_zero]
  simp only [homogeneousZero, hardDelta, hardA, hardE, hardL, gamma, en, enFactor,
    Nmax, b, Bc, P0, baseCredit, baseDifference]
  ring
private theorem lower_chart_one (y z u : ℝ) :
    (1896652800000000000000000000000000000000 : ℝ) *
      homogeneousZero (hardDelta 1) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u)
        ((hardL (hardA y) (hardE z) u + hardE z) * hardL (hardA y) (hardE z) u)
        (hardE z) = lowerStage4 1 y z u := by
  simp only [lowerStage4, one_mul]
  simp only [homogeneousZero, hardDelta, hardA, hardE, hardL, gamma, en, enFactor,
    Nmax, b, Bc, P0, baseCredit, baseDifference]
  ring
private theorem lower_chart_two (y z u : ℝ) :
    (1896652800000000000000000000000000000000 : ℝ) *
      homogeneousZero (hardDelta 2) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u)
        ((hardL (hardA y) (hardE z) u + hardE z) * hardL (hardA y) (hardE z) u)
        (hardE z) = lowerStage4 2 y z u := by
  unfold lowerStage4
  simp only [homogeneousZero, hardDelta, hardA, hardE, hardL, gamma, en, enFactor,
    Nmax, b, Bc, P0, baseCredit, baseDifference]
  ring
private theorem lower_chart_three (y z u : ℝ) :
    (1896652800000000000000000000000000000000 : ℝ) *
      homogeneousZero (hardDelta 3) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u)
        ((hardL (hardA y) (hardE z) u + hardE z) * hardL (hardA y) (hardE z) u)
        (hardE z) = lowerStage4 3 y z u := by
  unfold lowerStage4
  simp only [homogeneousZero, hardDelta, hardA, hardE, hardL, gamma, en, enFactor,
    Nmax, b, Bc, P0, baseCredit, baseDifference]
  ring
private theorem cubicInterpolation_mul (k a b c d x : ℝ) :
    k * cubicInterpolation a b c d x =
      cubicInterpolation (k * a) (k * b) (k * c) (k * d) x := by
  unfold cubicInterpolation
  ring
theorem lower_chart_identity (x y z u : ℝ) :
    (1896652800000000000000000000000000000000 : ℝ) *
      homogeneousZero (hardDelta x) (hardA y) (hardE z) (hardL (hardA y) (hardE z) u)
        ((hardL (hardA y) (hardE z) u + hardE z) * hardL (hardA y) (hardE z) u)
        (hardE z) = lowerStage4 x y z u := by
  rw [homogeneousZero_interpolation, lowerStage4_interpolation, cubicInterpolation_mul,
    lower_chart_zero, lower_chart_one, lower_chart_two, lower_chart_three]
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardLower
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
theorem lower_chart (x y z u : I) :
    0 < homogeneousZero (hardDelta x) (hardA y) (hardE z)
      (hardL (hardA y) (hardE z) u)
      ((hardL (hardA y) (hardE z) u + hardE z) * hardL (hardA y) (hardE z) u)
      (hardE z) := by
  have hpos := lowerStage4_one_le x y z u
  have hid := lower_chart_identity x y z u
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp (lt_of_lt_of_le (by norm_num) hpos)
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_0_0 (w : I) :
    momentStage1 0 0 0 0 w = bEval 4 (fun o => (momentPred 0 0 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 0 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_0_1 (w : I) :
    momentStage1 0 0 0 1 w = bEval 4 (fun o => (momentPred 0 0 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 0 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_0_2 (w : I) :
    momentStage1 0 0 0 2 w = bEval 4 (fun o => (momentPred 0 0 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 0 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_0_3 (w : I) :
    momentStage1 0 0 0 3 w = bEval 4 (fun o => (momentPred 0 0 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 0 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_0_4 (w : I) :
    momentStage1 0 0 0 4 w = bEval 4 (fun o => (momentPred 0 0 0 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 0 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_0_5 (w : I) :
    momentStage1 0 0 0 5 w = bEval 4 (fun o => (momentPred 0 0 0 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 0 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_1_0 (w : I) :
    momentStage1 0 0 1 0 w = bEval 4 (fun o => (momentPred 0 0 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 1 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_1_1 (w : I) :
    momentStage1 0 0 1 1 w = bEval 4 (fun o => (momentPred 0 0 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 1 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_1_2 (w : I) :
    momentStage1 0 0 1 2 w = bEval 4 (fun o => (momentPred 0 0 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 1 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_1_3 (w : I) :
    momentStage1 0 0 1 3 w = bEval 4 (fun o => (momentPred 0 0 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 1 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_1_4 (w : I) :
    momentStage1 0 0 1 4 w = bEval 4 (fun o => (momentPred 0 0 1 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 1 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_1_5 (w : I) :
    momentStage1 0 0 1 5 w = bEval 4 (fun o => (momentPred 0 0 1 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 1 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_2_0 (w : I) :
    momentStage1 0 0 2 0 w = bEval 4 (fun o => (momentPred 0 0 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 2 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_2_1 (w : I) :
    momentStage1 0 0 2 1 w = bEval 4 (fun o => (momentPred 0 0 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 2 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_2_2 (w : I) :
    momentStage1 0 0 2 2 w = bEval 4 (fun o => (momentPred 0 0 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 2 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_2_3 (w : I) :
    momentStage1 0 0 2 3 w = bEval 4 (fun o => (momentPred 0 0 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 2 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_2_4 (w : I) :
    momentStage1 0 0 2 4 w = bEval 4 (fun o => (momentPred 0 0 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 2 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_2_5 (w : I) :
    momentStage1 0 0 2 5 w = bEval 4 (fun o => (momentPred 0 0 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 2 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_3_0 (w : I) :
    momentStage1 0 0 3 0 w = bEval 4 (fun o => (momentPred 0 0 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 3 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_3_1 (w : I) :
    momentStage1 0 0 3 1 w = bEval 4 (fun o => (momentPred 0 0 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 3 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_3_2 (w : I) :
    momentStage1 0 0 3 2 w = bEval 4 (fun o => (momentPred 0 0 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 3 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_3_3 (w : I) :
    momentStage1 0 0 3 3 w = bEval 4 (fun o => (momentPred 0 0 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 3 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_3_4 (w : I) :
    momentStage1 0 0 3 4 w = bEval 4 (fun o => (momentPred 0 0 3 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 3 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_3_5 (w : I) :
    momentStage1 0 0 3 5 w = bEval 4 (fun o => (momentPred 0 0 3 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 3 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_4_0 (w : I) :
    momentStage1 0 0 4 0 w = bEval 4 (fun o => (momentPred 0 0 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 4 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_4_1 (w : I) :
    momentStage1 0 0 4 1 w = bEval 4 (fun o => (momentPred 0 0 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 4 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_4_2 (w : I) :
    momentStage1 0 0 4 2 w = bEval 4 (fun o => (momentPred 0 0 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 4 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_4_3 (w : I) :
    momentStage1 0 0 4 3 w = bEval 4 (fun o => (momentPred 0 0 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 4 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_4_4 (w : I) :
    momentStage1 0 0 4 4 w = bEval 4 (fun o => (momentPred 0 0 4 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 4 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_4_5 (w : I) :
    momentStage1 0 0 4 5 w = bEval 4 (fun o => (momentPred 0 0 4 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 4 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_5_0 (w : I) :
    momentStage1 0 0 5 0 w = bEval 4 (fun o => (momentPred 0 0 5 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 5 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_5_1 (w : I) :
    momentStage1 0 0 5 1 w = bEval 4 (fun o => (momentPred 0 0 5 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 5 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_5_2 (w : I) :
    momentStage1 0 0 5 2 w = bEval 4 (fun o => (momentPred 0 0 5 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 5 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_5_3 (w : I) :
    momentStage1 0 0 5 3 w = bEval 4 (fun o => (momentPred 0 0 5 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 5 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_5_4 (w : I) :
    momentStage1 0 0 5 4 w = bEval 4 (fun o => (momentPred 0 0 5 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 5 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_5_5 (w : I) :
    momentStage1 0 0 5 5 w = bEval 4 (fun o => (momentPred 0 0 5 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 5 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_6_0 (w : I) :
    momentStage1 0 0 6 0 w = bEval 4 (fun o => (momentPred 0 0 6 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 6 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_6_1 (w : I) :
    momentStage1 0 0 6 1 w = bEval 4 (fun o => (momentPred 0 0 6 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 6 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_6_2 (w : I) :
    momentStage1 0 0 6 2 w = bEval 4 (fun o => (momentPred 0 0 6 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 6 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_6_3 (w : I) :
    momentStage1 0 0 6 3 w = bEval 4 (fun o => (momentPred 0 0 6 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 6 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_6_4 (w : I) :
    momentStage1 0 0 6 4 w = bEval 4 (fun o => (momentPred 0 0 6 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 6 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_0_6_5 (w : I) :
    momentStage1 0 0 6 5 w = bEval 4 (fun o => (momentPred 0 0 6 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 0 6 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_0_0 (w : I) :
    momentStage1 0 1 0 0 w = bEval 4 (fun o => (momentPred 0 1 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 0 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_0_1 (w : I) :
    momentStage1 0 1 0 1 w = bEval 4 (fun o => (momentPred 0 1 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 0 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_0_2 (w : I) :
    momentStage1 0 1 0 2 w = bEval 4 (fun o => (momentPred 0 1 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 0 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_0_3 (w : I) :
    momentStage1 0 1 0 3 w = bEval 4 (fun o => (momentPred 0 1 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 0 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_0_4 (w : I) :
    momentStage1 0 1 0 4 w = bEval 4 (fun o => (momentPred 0 1 0 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 0 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_0_5 (w : I) :
    momentStage1 0 1 0 5 w = bEval 4 (fun o => (momentPred 0 1 0 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 0 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_1_0 (w : I) :
    momentStage1 0 1 1 0 w = bEval 4 (fun o => (momentPred 0 1 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 1 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_1_1 (w : I) :
    momentStage1 0 1 1 1 w = bEval 4 (fun o => (momentPred 0 1 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 1 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_1_2 (w : I) :
    momentStage1 0 1 1 2 w = bEval 4 (fun o => (momentPred 0 1 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 1 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_1_3 (w : I) :
    momentStage1 0 1 1 3 w = bEval 4 (fun o => (momentPred 0 1 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 1 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_1_4 (w : I) :
    momentStage1 0 1 1 4 w = bEval 4 (fun o => (momentPred 0 1 1 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 1 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_1_5 (w : I) :
    momentStage1 0 1 1 5 w = bEval 4 (fun o => (momentPred 0 1 1 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 1 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_2_0 (w : I) :
    momentStage1 0 1 2 0 w = bEval 4 (fun o => (momentPred 0 1 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 2 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_2_1 (w : I) :
    momentStage1 0 1 2 1 w = bEval 4 (fun o => (momentPred 0 1 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 2 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_2_2 (w : I) :
    momentStage1 0 1 2 2 w = bEval 4 (fun o => (momentPred 0 1 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 2 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_2_3 (w : I) :
    momentStage1 0 1 2 3 w = bEval 4 (fun o => (momentPred 0 1 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 2 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_2_4 (w : I) :
    momentStage1 0 1 2 4 w = bEval 4 (fun o => (momentPred 0 1 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 2 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_2_5 (w : I) :
    momentStage1 0 1 2 5 w = bEval 4 (fun o => (momentPred 0 1 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 2 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_3_0 (w : I) :
    momentStage1 0 1 3 0 w = bEval 4 (fun o => (momentPred 0 1 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 3 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_3_1 (w : I) :
    momentStage1 0 1 3 1 w = bEval 4 (fun o => (momentPred 0 1 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 3 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_3_2 (w : I) :
    momentStage1 0 1 3 2 w = bEval 4 (fun o => (momentPred 0 1 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 3 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_3_3 (w : I) :
    momentStage1 0 1 3 3 w = bEval 4 (fun o => (momentPred 0 1 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 3 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_3_4 (w : I) :
    momentStage1 0 1 3 4 w = bEval 4 (fun o => (momentPred 0 1 3 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 3 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_3_5 (w : I) :
    momentStage1 0 1 3 5 w = bEval 4 (fun o => (momentPred 0 1 3 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 3 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_4_0 (w : I) :
    momentStage1 0 1 4 0 w = bEval 4 (fun o => (momentPred 0 1 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 4 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_4_1 (w : I) :
    momentStage1 0 1 4 1 w = bEval 4 (fun o => (momentPred 0 1 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 4 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_4_2 (w : I) :
    momentStage1 0 1 4 2 w = bEval 4 (fun o => (momentPred 0 1 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 4 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_4_3 (w : I) :
    momentStage1 0 1 4 3 w = bEval 4 (fun o => (momentPred 0 1 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 4 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_4_4 (w : I) :
    momentStage1 0 1 4 4 w = bEval 4 (fun o => (momentPred 0 1 4 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 4 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_4_5 (w : I) :
    momentStage1 0 1 4 5 w = bEval 4 (fun o => (momentPred 0 1 4 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 4 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_5_0 (w : I) :
    momentStage1 0 1 5 0 w = bEval 4 (fun o => (momentPred 0 1 5 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 5 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_5_1 (w : I) :
    momentStage1 0 1 5 1 w = bEval 4 (fun o => (momentPred 0 1 5 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 5 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_5_2 (w : I) :
    momentStage1 0 1 5 2 w = bEval 4 (fun o => (momentPred 0 1 5 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 5 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_5_3 (w : I) :
    momentStage1 0 1 5 3 w = bEval 4 (fun o => (momentPred 0 1 5 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 5 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_5_4 (w : I) :
    momentStage1 0 1 5 4 w = bEval 4 (fun o => (momentPred 0 1 5 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 5 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_5_5 (w : I) :
    momentStage1 0 1 5 5 w = bEval 4 (fun o => (momentPred 0 1 5 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 5 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_6_0 (w : I) :
    momentStage1 0 1 6 0 w = bEval 4 (fun o => (momentPred 0 1 6 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 6 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_6_1 (w : I) :
    momentStage1 0 1 6 1 w = bEval 4 (fun o => (momentPred 0 1 6 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 6 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_6_2 (w : I) :
    momentStage1 0 1 6 2 w = bEval 4 (fun o => (momentPred 0 1 6 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 6 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_6_3 (w : I) :
    momentStage1 0 1 6 3 w = bEval 4 (fun o => (momentPred 0 1 6 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 6 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_6_4 (w : I) :
    momentStage1 0 1 6 4 w = bEval 4 (fun o => (momentPred 0 1 6 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 6 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_1_6_5 (w : I) :
    momentStage1 0 1 6 5 w = bEval 4 (fun o => (momentPred 0 1 6 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 1 6 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_0_0 (w : I) :
    momentStage1 0 2 0 0 w = bEval 4 (fun o => (momentPred 0 2 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 0 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_0_1 (w : I) :
    momentStage1 0 2 0 1 w = bEval 4 (fun o => (momentPred 0 2 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 0 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_0_2 (w : I) :
    momentStage1 0 2 0 2 w = bEval 4 (fun o => (momentPred 0 2 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 0 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_0_3 (w : I) :
    momentStage1 0 2 0 3 w = bEval 4 (fun o => (momentPred 0 2 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 0 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_0_4 (w : I) :
    momentStage1 0 2 0 4 w = bEval 4 (fun o => (momentPred 0 2 0 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 0 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_0_5 (w : I) :
    momentStage1 0 2 0 5 w = bEval 4 (fun o => (momentPred 0 2 0 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 0 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_1_0 (w : I) :
    momentStage1 0 2 1 0 w = bEval 4 (fun o => (momentPred 0 2 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 1 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_1_1 (w : I) :
    momentStage1 0 2 1 1 w = bEval 4 (fun o => (momentPred 0 2 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 1 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_1_2 (w : I) :
    momentStage1 0 2 1 2 w = bEval 4 (fun o => (momentPred 0 2 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 1 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_1_3 (w : I) :
    momentStage1 0 2 1 3 w = bEval 4 (fun o => (momentPred 0 2 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 1 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_1_4 (w : I) :
    momentStage1 0 2 1 4 w = bEval 4 (fun o => (momentPred 0 2 1 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 1 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_1_5 (w : I) :
    momentStage1 0 2 1 5 w = bEval 4 (fun o => (momentPred 0 2 1 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 1 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_2_0 (w : I) :
    momentStage1 0 2 2 0 w = bEval 4 (fun o => (momentPred 0 2 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 2 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_2_1 (w : I) :
    momentStage1 0 2 2 1 w = bEval 4 (fun o => (momentPred 0 2 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 2 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_2_2 (w : I) :
    momentStage1 0 2 2 2 w = bEval 4 (fun o => (momentPred 0 2 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 2 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_2_3 (w : I) :
    momentStage1 0 2 2 3 w = bEval 4 (fun o => (momentPred 0 2 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 2 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_2_4 (w : I) :
    momentStage1 0 2 2 4 w = bEval 4 (fun o => (momentPred 0 2 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 2 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_2_5 (w : I) :
    momentStage1 0 2 2 5 w = bEval 4 (fun o => (momentPred 0 2 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 2 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_3_0 (w : I) :
    momentStage1 0 2 3 0 w = bEval 4 (fun o => (momentPred 0 2 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 3 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_3_1 (w : I) :
    momentStage1 0 2 3 1 w = bEval 4 (fun o => (momentPred 0 2 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 3 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_3_2 (w : I) :
    momentStage1 0 2 3 2 w = bEval 4 (fun o => (momentPred 0 2 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 3 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_3_3 (w : I) :
    momentStage1 0 2 3 3 w = bEval 4 (fun o => (momentPred 0 2 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 3 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_3_4 (w : I) :
    momentStage1 0 2 3 4 w = bEval 4 (fun o => (momentPred 0 2 3 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 3 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_3_5 (w : I) :
    momentStage1 0 2 3 5 w = bEval 4 (fun o => (momentPred 0 2 3 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 3 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_4_0 (w : I) :
    momentStage1 0 2 4 0 w = bEval 4 (fun o => (momentPred 0 2 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 4 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_4_1 (w : I) :
    momentStage1 0 2 4 1 w = bEval 4 (fun o => (momentPred 0 2 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 4 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_4_2 (w : I) :
    momentStage1 0 2 4 2 w = bEval 4 (fun o => (momentPred 0 2 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 4 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_4_3 (w : I) :
    momentStage1 0 2 4 3 w = bEval 4 (fun o => (momentPred 0 2 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 4 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_4_4 (w : I) :
    momentStage1 0 2 4 4 w = bEval 4 (fun o => (momentPred 0 2 4 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 4 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_4_5 (w : I) :
    momentStage1 0 2 4 5 w = bEval 4 (fun o => (momentPred 0 2 4 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 4 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_5_0 (w : I) :
    momentStage1 0 2 5 0 w = bEval 4 (fun o => (momentPred 0 2 5 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 5 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_5_1 (w : I) :
    momentStage1 0 2 5 1 w = bEval 4 (fun o => (momentPred 0 2 5 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 5 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_5_2 (w : I) :
    momentStage1 0 2 5 2 w = bEval 4 (fun o => (momentPred 0 2 5 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 5 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_5_3 (w : I) :
    momentStage1 0 2 5 3 w = bEval 4 (fun o => (momentPred 0 2 5 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 5 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_5_4 (w : I) :
    momentStage1 0 2 5 4 w = bEval 4 (fun o => (momentPred 0 2 5 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 5 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_5_5 (w : I) :
    momentStage1 0 2 5 5 w = bEval 4 (fun o => (momentPred 0 2 5 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 5 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_6_0 (w : I) :
    momentStage1 0 2 6 0 w = bEval 4 (fun o => (momentPred 0 2 6 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 6 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_6_1 (w : I) :
    momentStage1 0 2 6 1 w = bEval 4 (fun o => (momentPred 0 2 6 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 6 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_6_2 (w : I) :
    momentStage1 0 2 6 2 w = bEval 4 (fun o => (momentPred 0 2 6 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 6 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_6_3 (w : I) :
    momentStage1 0 2 6 3 w = bEval 4 (fun o => (momentPred 0 2 6 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 6 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_6_4 (w : I) :
    momentStage1 0 2 6 4 w = bEval 4 (fun o => (momentPred 0 2 6 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 6 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_2_6_5 (w : I) :
    momentStage1 0 2 6 5 w = bEval 4 (fun o => (momentPred 0 2 6 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 2 6 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_0_0 (w : I) :
    momentStage1 0 3 0 0 w = bEval 4 (fun o => (momentPred 0 3 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 0 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_0_1 (w : I) :
    momentStage1 0 3 0 1 w = bEval 4 (fun o => (momentPred 0 3 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 0 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_0_2 (w : I) :
    momentStage1 0 3 0 2 w = bEval 4 (fun o => (momentPred 0 3 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 0 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_0_3 (w : I) :
    momentStage1 0 3 0 3 w = bEval 4 (fun o => (momentPred 0 3 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 0 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_0_4 (w : I) :
    momentStage1 0 3 0 4 w = bEval 4 (fun o => (momentPred 0 3 0 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 0 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_0_5 (w : I) :
    momentStage1 0 3 0 5 w = bEval 4 (fun o => (momentPred 0 3 0 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 0 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_1_0 (w : I) :
    momentStage1 0 3 1 0 w = bEval 4 (fun o => (momentPred 0 3 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 1 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_1_1 (w : I) :
    momentStage1 0 3 1 1 w = bEval 4 (fun o => (momentPred 0 3 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 1 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_1_2 (w : I) :
    momentStage1 0 3 1 2 w = bEval 4 (fun o => (momentPred 0 3 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 1 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_1_3 (w : I) :
    momentStage1 0 3 1 3 w = bEval 4 (fun o => (momentPred 0 3 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 1 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_1_4 (w : I) :
    momentStage1 0 3 1 4 w = bEval 4 (fun o => (momentPred 0 3 1 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 1 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_1_5 (w : I) :
    momentStage1 0 3 1 5 w = bEval 4 (fun o => (momentPred 0 3 1 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 1 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_2_0 (w : I) :
    momentStage1 0 3 2 0 w = bEval 4 (fun o => (momentPred 0 3 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 2 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_2_1 (w : I) :
    momentStage1 0 3 2 1 w = bEval 4 (fun o => (momentPred 0 3 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 2 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_2_2 (w : I) :
    momentStage1 0 3 2 2 w = bEval 4 (fun o => (momentPred 0 3 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 2 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_2_3 (w : I) :
    momentStage1 0 3 2 3 w = bEval 4 (fun o => (momentPred 0 3 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 2 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_2_4 (w : I) :
    momentStage1 0 3 2 4 w = bEval 4 (fun o => (momentPred 0 3 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 2 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_2_5 (w : I) :
    momentStage1 0 3 2 5 w = bEval 4 (fun o => (momentPred 0 3 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 2 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_3_0 (w : I) :
    momentStage1 0 3 3 0 w = bEval 4 (fun o => (momentPred 0 3 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 3 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_3_1 (w : I) :
    momentStage1 0 3 3 1 w = bEval 4 (fun o => (momentPred 0 3 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 3 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_3_2 (w : I) :
    momentStage1 0 3 3 2 w = bEval 4 (fun o => (momentPred 0 3 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 3 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_3_3 (w : I) :
    momentStage1 0 3 3 3 w = bEval 4 (fun o => (momentPred 0 3 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 3 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_3_4 (w : I) :
    momentStage1 0 3 3 4 w = bEval 4 (fun o => (momentPred 0 3 3 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 3 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_3_5 (w : I) :
    momentStage1 0 3 3 5 w = bEval 4 (fun o => (momentPred 0 3 3 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 3 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_4_0 (w : I) :
    momentStage1 0 3 4 0 w = bEval 4 (fun o => (momentPred 0 3 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 4 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_4_1 (w : I) :
    momentStage1 0 3 4 1 w = bEval 4 (fun o => (momentPred 0 3 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 4 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_4_2 (w : I) :
    momentStage1 0 3 4 2 w = bEval 4 (fun o => (momentPred 0 3 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 4 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_4_3 (w : I) :
    momentStage1 0 3 4 3 w = bEval 4 (fun o => (momentPred 0 3 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 4 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_4_4 (w : I) :
    momentStage1 0 3 4 4 w = bEval 4 (fun o => (momentPred 0 3 4 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 4 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_4_5 (w : I) :
    momentStage1 0 3 4 5 w = bEval 4 (fun o => (momentPred 0 3 4 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 4 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_5_0 (w : I) :
    momentStage1 0 3 5 0 w = bEval 4 (fun o => (momentPred 0 3 5 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 5 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_5_1 (w : I) :
    momentStage1 0 3 5 1 w = bEval 4 (fun o => (momentPred 0 3 5 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 5 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_5_2 (w : I) :
    momentStage1 0 3 5 2 w = bEval 4 (fun o => (momentPred 0 3 5 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 5 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_5_3 (w : I) :
    momentStage1 0 3 5 3 w = bEval 4 (fun o => (momentPred 0 3 5 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 5 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_5_4 (w : I) :
    momentStage1 0 3 5 4 w = bEval 4 (fun o => (momentPred 0 3 5 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 5 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_5_5 (w : I) :
    momentStage1 0 3 5 5 w = bEval 4 (fun o => (momentPred 0 3 5 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 5 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_6_0 (w : I) :
    momentStage1 0 3 6 0 w = bEval 4 (fun o => (momentPred 0 3 6 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 6 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_6_1 (w : I) :
    momentStage1 0 3 6 1 w = bEval 4 (fun o => (momentPred 0 3 6 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 6 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_6_2 (w : I) :
    momentStage1 0 3 6 2 w = bEval 4 (fun o => (momentPred 0 3 6 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 6 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_6_3 (w : I) :
    momentStage1 0 3 6 3 w = bEval 4 (fun o => (momentPred 0 3 6 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 6 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_6_4 (w : I) :
    momentStage1 0 3 6 4 w = bEval 4 (fun o => (momentPred 0 3 6 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 6 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_3_6_5 (w : I) :
    momentStage1 0 3 6 5 w = bEval 4 (fun o => (momentPred 0 3 6 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 3 6 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_0_0 (w : I) :
    momentStage1 0 4 0 0 w = bEval 4 (fun o => (momentPred 0 4 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 0 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_0_1 (w : I) :
    momentStage1 0 4 0 1 w = bEval 4 (fun o => (momentPred 0 4 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 0 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_0_2 (w : I) :
    momentStage1 0 4 0 2 w = bEval 4 (fun o => (momentPred 0 4 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 0 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_0_3 (w : I) :
    momentStage1 0 4 0 3 w = bEval 4 (fun o => (momentPred 0 4 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 0 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_0_4 (w : I) :
    momentStage1 0 4 0 4 w = bEval 4 (fun o => (momentPred 0 4 0 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 0 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_0_5 (w : I) :
    momentStage1 0 4 0 5 w = bEval 4 (fun o => (momentPred 0 4 0 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 0 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_1_0 (w : I) :
    momentStage1 0 4 1 0 w = bEval 4 (fun o => (momentPred 0 4 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 1 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_1_1 (w : I) :
    momentStage1 0 4 1 1 w = bEval 4 (fun o => (momentPred 0 4 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 1 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_1_2 (w : I) :
    momentStage1 0 4 1 2 w = bEval 4 (fun o => (momentPred 0 4 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 1 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_1_3 (w : I) :
    momentStage1 0 4 1 3 w = bEval 4 (fun o => (momentPred 0 4 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 1 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_1_4 (w : I) :
    momentStage1 0 4 1 4 w = bEval 4 (fun o => (momentPred 0 4 1 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 1 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_1_5 (w : I) :
    momentStage1 0 4 1 5 w = bEval 4 (fun o => (momentPred 0 4 1 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 1 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_2_0 (w : I) :
    momentStage1 0 4 2 0 w = bEval 4 (fun o => (momentPred 0 4 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 2 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_2_1 (w : I) :
    momentStage1 0 4 2 1 w = bEval 4 (fun o => (momentPred 0 4 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 2 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_2_2 (w : I) :
    momentStage1 0 4 2 2 w = bEval 4 (fun o => (momentPred 0 4 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 2 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_2_3 (w : I) :
    momentStage1 0 4 2 3 w = bEval 4 (fun o => (momentPred 0 4 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 2 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_2_4 (w : I) :
    momentStage1 0 4 2 4 w = bEval 4 (fun o => (momentPred 0 4 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 2 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_2_5 (w : I) :
    momentStage1 0 4 2 5 w = bEval 4 (fun o => (momentPred 0 4 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 2 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_3_0 (w : I) :
    momentStage1 0 4 3 0 w = bEval 4 (fun o => (momentPred 0 4 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 3 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_3_1 (w : I) :
    momentStage1 0 4 3 1 w = bEval 4 (fun o => (momentPred 0 4 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 3 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_3_2 (w : I) :
    momentStage1 0 4 3 2 w = bEval 4 (fun o => (momentPred 0 4 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 3 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_3_3 (w : I) :
    momentStage1 0 4 3 3 w = bEval 4 (fun o => (momentPred 0 4 3 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 3 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_3_4 (w : I) :
    momentStage1 0 4 3 4 w = bEval 4 (fun o => (momentPred 0 4 3 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 3 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_3_5 (w : I) :
    momentStage1 0 4 3 5 w = bEval 4 (fun o => (momentPred 0 4 3 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 3 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_4_0 (w : I) :
    momentStage1 0 4 4 0 w = bEval 4 (fun o => (momentPred 0 4 4 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 4 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_4_1 (w : I) :
    momentStage1 0 4 4 1 w = bEval 4 (fun o => (momentPred 0 4 4 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 4 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_4_2 (w : I) :
    momentStage1 0 4 4 2 w = bEval 4 (fun o => (momentPred 0 4 4 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 4 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_4_3 (w : I) :
    momentStage1 0 4 4 3 w = bEval 4 (fun o => (momentPred 0 4 4 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 4 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_4_4 (w : I) :
    momentStage1 0 4 4 4 w = bEval 4 (fun o => (momentPred 0 4 4 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 4 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_4_5 (w : I) :
    momentStage1 0 4 4 5 w = bEval 4 (fun o => (momentPred 0 4 4 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 4 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
-- EmptySatCornerHardMoment0
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.EmptySatCornerHard
open EmptySatE2
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_5_0 (w : I) :
    momentStage1 0 4 5 0 w = bEval 4 (fun o => (momentPred 0 4 5 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 5 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_5_1 (w : I) :
    momentStage1 0 4 5 1 w = bEval 4 (fun o => (momentPred 0 4 5 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 5 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_5_2 (w : I) :
    momentStage1 0 4 5 2 w = bEval 4 (fun o => (momentPred 0 4 5 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 5 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_5_3 (w : I) :
    momentStage1 0 4 5 3 w = bEval 4 (fun o => (momentPred 0 4 5 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 5 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_5_4 (w : I) :
    momentStage1 0 4 5 4 w = bEval 4 (fun o => (momentPred 0 4 5 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 5 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_5_5 (w : I) :
    momentStage1 0 4 5 5 w = bEval 4 (fun o => (momentPred 0 4 5 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 5 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_6_0 (w : I) :
    momentStage1 0 4 6 0 w = bEval 4 (fun o => (momentPred 0 4 6 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 6 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_6_1 (w : I) :
    momentStage1 0 4 6 1 w = bEval 4 (fun o => (momentPred 0 4 6 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 6 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_6_2 (w : I) :
    momentStage1 0 4 6 2 w = bEval 4 (fun o => (momentPred 0 4 6 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 6 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_6_3 (w : I) :
    momentStage1 0 4 6 3 w = bEval 4 (fun o => (momentPred 0 4 6 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 6 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_6_4 (w : I) :
    momentStage1 0 4 6 4 w = bEval 4 (fun o => (momentPred 0 4 6 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 6 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_4_6_5 (w : I) :
    momentStage1 0 4 6 5 w = bEval 4 (fun o => (momentPred 0 4 6 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 4 6 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_0_0 (w : I) :
    momentStage1 0 5 0 0 w = bEval 4 (fun o => (momentPred 0 5 0 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 0 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_0_1 (w : I) :
    momentStage1 0 5 0 1 w = bEval 4 (fun o => (momentPred 0 5 0 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 0 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_0_2 (w : I) :
    momentStage1 0 5 0 2 w = bEval 4 (fun o => (momentPred 0 5 0 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 0 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_0_3 (w : I) :
    momentStage1 0 5 0 3 w = bEval 4 (fun o => (momentPred 0 5 0 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 0 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_0_4 (w : I) :
    momentStage1 0 5 0 4 w = bEval 4 (fun o => (momentPred 0 5 0 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 0 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_0_5 (w : I) :
    momentStage1 0 5 0 5 w = bEval 4 (fun o => (momentPred 0 5 0 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 0 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_1_0 (w : I) :
    momentStage1 0 5 1 0 w = bEval 4 (fun o => (momentPred 0 5 1 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 1 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_1_1 (w : I) :
    momentStage1 0 5 1 1 w = bEval 4 (fun o => (momentPred 0 5 1 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 1 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_1_2 (w : I) :
    momentStage1 0 5 1 2 w = bEval 4 (fun o => (momentPred 0 5 1 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 1 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_1_3 (w : I) :
    momentStage1 0 5 1 3 w = bEval 4 (fun o => (momentPred 0 5 1 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 1 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_1_4 (w : I) :
    momentStage1 0 5 1 4 w = bEval 4 (fun o => (momentPred 0 5 1 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 1 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_1_5 (w : I) :
    momentStage1 0 5 1 5 w = bEval 4 (fun o => (momentPred 0 5 1 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 1 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_2_0 (w : I) :
    momentStage1 0 5 2 0 w = bEval 4 (fun o => (momentPred 0 5 2 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 2 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_2_1 (w : I) :
    momentStage1 0 5 2 1 w = bEval 4 (fun o => (momentPred 0 5 2 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 2 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_2_2 (w : I) :
    momentStage1 0 5 2 2 w = bEval 4 (fun o => (momentPred 0 5 2 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 2 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_2_3 (w : I) :
    momentStage1 0 5 2 3 w = bEval 4 (fun o => (momentPred 0 5 2 3 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 2 3 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_2_4 (w : I) :
    momentStage1 0 5 2 4 w = bEval 4 (fun o => (momentPred 0 5 2 4 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 2 4 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_2_5 (w : I) :
    momentStage1 0 5 2 5 w = bEval 4 (fun o => (momentPred 0 5 2 5 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 2 5 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_3_0 (w : I) :
    momentStage1 0 5 3 0 w = bEval 4 (fun o => (momentPred 0 5 3 0 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 3 0 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_3_1 (w : I) :
    momentStage1 0 5 3 1 w = bEval 4 (fun o => (momentPred 0 5 3 1 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 3 1 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem momentRow0_5_3_2 (w : I) :
    momentStage1 0 5 3 2 w = bEval 4 (fun o => (momentPred 0 5 3 2 o : ℝ) + 1) w := by
  rw [bEval_nat_power 4 (fun o => momentPred 0 5 3 2 o) w]
  simp only [momentStage1, momentStage1Slice0, Matrix.cons_val, Fin.sum_univ_succ, Fin.sum_univ_zero]
  repeat
    conv in (BernsteinPower.powerCoeff _ _ _) => whnf
  repeat
    conv in (momentPred _ _ _ _ _) => whnf
  norm_num [Nat.choose]
  ring
end Erdos1017.EmptySatCornerHard
end
end
