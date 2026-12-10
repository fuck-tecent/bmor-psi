import Mathlib

/- 基于题库版本 34052352 的 SqrtPrincipalEndpoint，对集中选择权重新估计。 -/

open MeasureTheory Set
namespace ConcentratedBudget
theorem integrated_error (G v : ℝ → ℝ) (K N : ℝ)
    (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hG : ∀ u > 0, |G (N*u) - Real.pi/24*(N*u)^3| ≤
      ((4/5)*K*N^(5/2:ℝ))*((1+u)^2*u^(5/2:ℝ)) +
      ((9/8)*K^2*N^2)*((1+u)^4*u^2))
    (hiG : IntegrableOn (fun u => G (N*u)*(-v u)) (Ioi (0 : ℝ)))
    (hiv : IntegrableOn (fun u => u^3 * (-v u)) (Ioi (0 : ℝ)))
    (hi1 : IntegrableOn (fun u => (1+u)^2*u^(5/2 : ℝ)*|v u|) (Ioi (0 : ℝ)))
    (hi2 : IntegrableOn (fun u => (1+u)^4*u^2*|v u|) (Ioi (0 : ℝ)))
    (hm1 : (∫ u in Ioi (0 : ℝ), (1+u)^2*u^(5/2 : ℝ)*|v u|) ≤ 2100)
    (hm2 : (∫ u in Ioi (0 : ℝ), (1+u)^4*u^2*|v u|) ≤ 3700) :
    |(∫ u in Ioi (0 : ℝ), G (N*u)*(-v u)) -
      (Real.pi/24*N^3)*(∫ u in Ioi (0 : ℝ), u^3*(-v u))| ≤
      1700*K*N^(5/2 : ℝ) +
      4200*K^2*N^2 := by
  let A := (4/5)*K*N^(5/2 : ℝ)
  let B := (9/8)*K^2*N^2
  let P := fun u : ℝ => (1+u)^2*u^(5/2 : ℝ)*|v u|
  let Q := fun u : ℝ => (1+u)^4*u^2*|v u|
  let E := fun u : ℝ => G (N*u)*(-v u) - (Real.pi/24*N^3)*(u^3*(-v u))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : IntegrableOn E (Ioi (0 : ℝ)) := hiG.sub (hiv.const_mul ((Real.pi/24*N^3)))
  have hPt : ∀ u ∈ Ioi (0 : ℝ), |E u| ≤ A*P u + B*Q u := by
    intro u hu
    have hu' : 0 < u := hu
    change |G (N*u)*(-v u) - (Real.pi/24*N^3)*(u^3*(-v u))| ≤ A*P u+B*Q u
    rw [show G (N*u)*(-v u) - (Real.pi/24*N^3)*(u^3*(-v u)) =
      (G (N*u) - Real.pi/24*(N*u)^3)*(-v u) by ring, abs_mul, abs_neg]
    calc
      _ ≤ (A*((1+u)^2*u^(5/2 : ℝ)) + B*((1+u)^4*u^2)) * |v u| :=
        mul_le_mul_of_nonneg_right (hG u hu') (abs_nonneg _)
      _ = A*P u+B*Q u := by dsimp [P,Q]; ring
  have hcompare := setIntegral_mono_on hE.abs
    ((hi1.const_mul A).add (hi2.const_mul B)) measurableSet_Ioi hPt
  calc
    _ = |∫ u in Ioi (0 : ℝ), E u| := by
      rw [show (∫ u in Ioi (0 : ℝ), E u) =
          (∫ u in Ioi (0 : ℝ), G (N*u)*(-v u)) -
          (Real.pi/24*N^3)*(∫ u in Ioi (0 : ℝ), u^3*(-v u)) by
        unfold E
        rw [integral_sub hiG (hiv.const_mul ((Real.pi/24*N^3))), integral_const_mul]]
    _ ≤ ∫ u in Ioi (0 : ℝ), |E u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi (0 : ℝ), A*P u+B*Q u := hcompare
    _ = A*(∫ u in Ioi (0 : ℝ), P u)+B*(∫ u in Ioi (0 : ℝ), Q u) := by
      rw [integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul, integral_const_mul]
    _ ≤ A*2100+B*3700 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm1 hA) (mul_le_mul_of_nonneg_left hm2 hB)
    _ ≤ _ := by dsimp [A,B]; nlinarith only [mul_nonneg (sq_nonneg K) (sq_nonneg N), mul_nonneg hK (Real.rpow_nonneg (by linarith : 0 ≤ N) (5/2:ℝ))]
end ConcentratedBudget
