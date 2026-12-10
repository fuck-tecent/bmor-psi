import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ReflectedKernel
open scoped Topology Classical
open Complex Set
open GouParityRecovery GouMainAnalytic
namespace GouLogDerivative
noncomputable section

def logRatioSum (q:ℕ) [NeZero q] (s t:ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ (-1)*(deriv χ.LFunction s / χ.LFunction s)*
    (deriv χ⁻¹.LFunction t / χ⁻¹.LFunction t)

theorem parity_curve_diff (q:ℕ) [NeZero q] (hq:1<q) {U:Set ℂ} {a b:ℂ→ℂ}
    (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U) (s t:ℂ) :
    DifferentiableOn ℂ (fun z=>parityRatio q (a z) (b z) s t) U := by
  intro z hz
  unfold parityRatio
  apply DifferentiableWithinAt.fun_sum
  intro χ hχ
  have hp:χ.IsPrimitive:=(Finset.mem_filter.mp hχ).2
  have hn:=GouRatioBounds.primitive_nontrivial hq hp
  have hni:=GouRatioBounds.primitive_nontrivial hq hp.inv
  exact (((DirichletCharacter.differentiable_LFunction hn (a z)).comp_differentiableWithinAt z (ha z hz)).mul
    ((DirichletCharacter.differentiable_LFunction hni (b z)).comp_differentiableWithinAt z (hb z hz))).div_const _ |>.const_mul _

theorem first_derivative (q:ℕ) [NeZero q] (hq:1<q) (s t v:ℂ) :
    deriv (fun u:ℂ=>parityRatio q (s+u) (t+v) s t) 0 =
      ∑ χ ∈ prim q, χ (-1)*(deriv χ.LFunction s * χ⁻¹.LFunction (t+v) /
        (χ.LFunction s*χ⁻¹.LFunction t)) := by
  have hd : HasDerivAt (fun u:ℂ=>parityRatio q (s+u) (t+v) s t)
      (∑ χ ∈ prim q, χ (-1)*(deriv χ.LFunction s*χ⁻¹.LFunction (t+v)/
      (χ.LFunction s*χ⁻¹.LFunction t))) 0 := by
    unfold parityRatio
    apply HasDerivAt.fun_sum
    intro χ hχ
    have hn:=GouRatioBounds.primitive_nontrivial hq (Finset.mem_filter.mp hχ).2
    have hL := (DirichletCharacter.differentiable_LFunction hn s).hasDerivAt
    have hLs : HasDerivAt (fun u:ℂ=>χ.LFunction (s+u)) (deriv χ.LFunction s) 0 := by
      have hh : HasDerivAt χ.LFunction (deriv χ.LFunction s) (s+0) := by simpa using hL
      simpa only [Function.comp_def,id_eq,mul_one] using! hh.comp 0 ((hasDerivAt_id (0:ℂ)).const_add s)
    exact ((hLs.mul_const _).div_const _).const_mul _
  exact hd.deriv

theorem parity_mixed_hasDerivAt (q:ℕ) [NeZero q] (hq:1<q) (s t:ℂ) :
    HasDerivAt (fun v:ℂ=>deriv (fun u:ℂ=>parityRatio q (s+u) (t+v) s t) 0)
      (logRatioSum q s t) 0 := by
  simp_rw [first_derivative q hq s t]
  have hd : HasDerivAt
      (fun v:ℂ=>∑ χ ∈ prim q, χ (-1)*(deriv χ.LFunction s*χ⁻¹.LFunction (t+v)/
        (χ.LFunction s*χ⁻¹.LFunction t)))
      (∑ χ ∈ prim q, χ (-1)*(deriv χ.LFunction s*deriv χ⁻¹.LFunction t/
        (χ.LFunction s*χ⁻¹.LFunction t))) 0 := by
    apply HasDerivAt.fun_sum
    intro χ hχ
    have hn:=GouRatioBounds.primitive_nontrivial hq ((Finset.mem_filter.mp hχ).2).inv
    have hL := (DirichletCharacter.differentiable_LFunction hn t).hasDerivAt
    have hLs : HasDerivAt (fun v:ℂ=>χ⁻¹.LFunction (t+v)) (deriv χ⁻¹.LFunction t) 0 := by
      have hh : HasDerivAt χ⁻¹.LFunction (deriv χ⁻¹.LFunction t) (t+0) := by simpa using hL
      simpa only [Function.comp_def,id_eq,mul_one] using! hh.comp 0 ((hasDerivAt_id (0:ℂ)).const_add t)
    exact ((hLs.const_mul _).div_const _).const_mul _
  convert hd using 1
  unfold logRatioSum
  apply Finset.sum_congr rfl
  intro χ hχ
  ring

end
end GouLogDerivative
