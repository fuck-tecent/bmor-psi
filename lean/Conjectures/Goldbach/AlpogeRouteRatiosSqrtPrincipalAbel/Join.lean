import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/- Adapted from goldbach-proofs, AlpogeRoutePrincipalAbelEffectiveError at revision
5b29ff14, Apache-2.0. The square-root weight raises the required moments
and the integration-by-parts polynomial by one degree. -/
open Set Filter MeasureTheory
open scoped Topology
namespace SqrtAbelJoin

theorem log_scale {N u : ℝ} (hN : 1 ≤ N) (hu : 0 < u) :
    1 + Real.log (1 + N*u) ≤ (1+Real.log N)*(1+u) := by
  have hN0 : 0 < N := by linarith
  have hmul : 1 + N*u ≤ N*(1+u) := by nlinarith only [hN]
  have hp : 0 < 1+N*u := by positivity
  have hl := Real.log_le_log hp hmul
  rw [Real.log_mul hN0.ne' (by positivity : (1+u) ≠ 0)] at hl
  have hs : Real.log (1+u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+u)]
  nlinarith [mul_nonneg (Real.log_nonneg hN) hu.le]

theorem integrated_error (G v : ℝ → ℝ) (L N : ℝ)
    (hL : 0 ≤ L) (hN : 0 < N)
    (hG : ∀ u > 0, |G (N*u)-Real.pi/24*(N*u)^3| ≤
      ((4/5)*L*N^(5/2:ℝ))*((1+u)^2*u^(5/2:ℝ)) +
      ((9/8)*L^2*N^2)*((1+u)^4*u^2))
    (hiG : IntegrableOn (fun u => G (N*u)*(-v u)) (Ioi (0 : ℝ)))
    (hiv : IntegrableOn (fun u => u^3 * (-v u)) (Ioi (0 : ℝ)))
    (hi1 : IntegrableOn (fun u => (1+u)^2*u^(5/2 : ℝ)*|v u|) (Ioi (0 : ℝ)))
    (hi2 : IntegrableOn (fun u => (1+u)^4*u^2*|v u|) (Ioi (0 : ℝ)))
    (hm1 : (∫ u in Ioi (0 : ℝ), (1+u)^2*u^(5/2 : ℝ)*|v u|) ≤ 320000)
    (hm2 : (∫ u in Ioi (0 : ℝ), (1+u)^4*u^2*|v u|) ≤ 1030000) :
    |(∫ u in Ioi (0 : ℝ), G (N*u)*(-v u)) -
      (Real.pi/24*N^3)*(∫ u in Ioi (0 : ℝ), u^3*(-v u))| ≤
      256000*L*N^(5/2 : ℝ) + 1160000*L^2*N^2 := by
  let A := (4/5)*L*N^(5/2:ℝ)
  let B := (9/8)*L^2*N^2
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
    _ ≤ A*320000+B*1030000 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm1 hA) (mul_le_mul_of_nonneg_left hm2 hB)
    _ ≤ _ := by
      dsimp [A,B]
      nlinarith only [mul_nonneg (sq_nonneg L) (sq_nonneg N)]

end SqrtAbelJoin
