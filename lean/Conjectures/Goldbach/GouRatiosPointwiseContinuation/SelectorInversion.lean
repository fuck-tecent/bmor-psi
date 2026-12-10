import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SelectorTransform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PolynomialDecay
open scoped Topology
open Complex Set MeasureTheory Filter
open GouSelectorTransform GouExactSelector
namespace GouSelectorInversion
noncomputable section

def F (x:ℝ) : ℂ := (x:ℂ)*weight x

theorem F_continuous : Continuous F := Complex.continuous_ofReal.mul weight_continuous

theorem F_mellin (z:ℂ) : mellin F z=M z := by
  have he:F=(fun x:ℝ=>(x:ℂ)^(1:ℂ) • weight x):=by ext x; simp [F,smul_eq_mul]
  rw [he,mellin_cpow_smul]
  congr 1
  ring

theorem F_convergent {z:ℂ} (hz: -1<z.re) : MellinConvergent F z := by
  have he:F=(fun x:ℝ=>(x:ℂ)^(1:ℂ) • weight x):=by ext x; simp [F,smul_eq_mul]
  rw [he,MellinConvergent.cpow_smul]
  exact weight_mellin_convergent (by simpa using (show 0<z.re+1 by linarith))

theorem M_vertical {a:ℝ} (ha: -1<a) (ha2:a ≤ 3/2) : VerticalIntegrable M a := by
  obtain ⟨B,hB,hM⟩:=M_decay a a ha
  obtain ⟨K,hK,hbd⟩:=GouPolynomialDecay.fourth_exp_decay (show 0<Real.pi/3 by positivity)
  apply GouPolynomialDecay.integrable_of_decay (C:=B*K) ?_ ?_
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact (M_analytic (by simpa using ha)).continuousAt.comp (by fun_prop)
  · intro y hy
    have hp:|y|^(a+1/2) ≤ (1+|y|)^4:=by
      calc
        _ ≤ |y|^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = |y|^4 := Real.rpow_natCast _ 4
        _ ≤ _ := by gcongr; linarith [abs_nonneg y]
    calc
      _ ≤ B*|y|^(a+1/2)*Real.exp (-(Real.pi/3)*|y|) := hM a y ⟨le_rfl,le_rfl⟩ (by linarith)
      _ ≤ B*(1+|y|)^4*Real.exp (-(Real.pi/3)*|y|) := by gcongr
      _ = B*((1+|y|)^4*Real.exp (-(Real.pi/3)*|y|)) := by ring
      _ ≤ B*(K/(1+y^2)) := mul_le_mul_of_nonneg_left (hbd y (by linarith)) hB.le
      _ = _ := by ring

theorem inversion {a x:ℝ} (ha: -1<a) (ha2:a ≤ 3/2) (hx:0<x) : mellinInv a M x=F x := by
  have he:(mellin F)=M:=funext F_mellin
  rw [← he]
  apply mellinInv_mellin_eq a F hx
  · exact F_convergent (by simpa using ha)
  · rw [he]
    exact M_vertical ha ha2
  · exact F_continuous.continuousAt

theorem F_nat (k:ℕ) : F k=if k=1 then 1 else 0 := by
  simp only [F,weight,select_nat]
  split_ifs with hk <;> simp [hk]

end
end GouSelectorInversion
