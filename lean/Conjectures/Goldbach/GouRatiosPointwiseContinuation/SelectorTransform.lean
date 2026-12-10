import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinUniform
open scoped Topology
open Complex Set MeasureTheory Filter Asymptotics
open GouExactSelector GouMellinSelector GouMellinUniform
namespace GouSelectorTransform
noncomputable section

def weight (x:ℝ) : ℂ := (select x:ℂ)
def M (z:ℂ) : ℂ := mellin weight (1+z)

theorem weight_continuous : Continuous weight := Complex.continuous_ofReal.comp select_continuous

theorem weight_top : weight =O[atTop] (fun x:ℝ=>Real.exp (-20*x)) := by
  rw [isBigO_iff]
  refine ⟨Real.exp 20,Filter.Eventually.of_forall fun x=>?_⟩
  rw [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (select_nonneg x),Real.norm_eq_abs,Real.abs_exp]
  calc
    _ ≤ Real.exp (20*(1-x)) := select_bound x
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem weight_bot : weight =O[𝓝[>] 0] (fun x:ℝ=>x^(-(0:ℝ))) := by
  rw [isBigO_iff]
  refine ⟨Real.exp 20,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [weight,Complex.norm_real,Real.norm_eq_abs,neg_zero,Real.rpow_zero,abs_one,mul_one]
  rw [abs_of_nonneg (select_nonneg x)]
  exact (select_bound x).trans (Real.exp_le_exp.mpr (by have hx0:0<x:=hx; linarith))

theorem weight_mellin_diff {s:ℂ} (hs:0<s.re) : DifferentiableAt ℂ (mellin weight) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0:ℝ)<20)
    (weight_continuous.locallyIntegrable.locallyIntegrableOn _) weight_top weight_bot hs

theorem weight_mellin_convergent {s:ℂ} (hs:0<s.re) : MellinConvergent weight s :=
  mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0:ℝ)<20)
    (weight_continuous.locallyIntegrable.locallyIntegrableOn _) weight_top weight_bot hs

theorem M_analytic {z:ℂ} (hz: -1<z.re) : AnalyticAt ℂ M z := by
  have hd : DifferentiableOn ℂ M {z:ℂ| -1<z.re} := by
    intro w hw
    have hw0 : -1<w.re:=hw
    exact ((weight_mellin_diff (by simpa using (show 0<1+w.re by linarith))).comp w
      ((differentiableAt_const (1:ℂ)).add differentiableAt_id)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

theorem M_eq {z:ℂ} (hz: -1<z.re) : M z=Complex.Gamma (1+z)*mixing (1+z) := by
  change mellin (fun x:ℝ=>(select x:ℂ)) (1+z)=_
  rw [mellin_selector (by simpa using (show 0<1+z.re by linarith))]
  unfold mixing
  rw [integral_mul_const]
  ring

theorem M_decay (a b:ℝ) (ha: -1<a) : ∃ C:ℝ,0<C ∧ ∀ x y:ℝ,
    x∈Icc a b → 1≤|y| → ‖M ((x:ℂ)+(y:ℂ)*I)‖≤C*|y|^(x+1/2)*Real.exp (-(Real.pi/3)*|y|) := by
  obtain ⟨C,hC,hbd⟩:=mellin_decay (1+a) (1+b) (by linarith)
  refine ⟨C,hC,?_⟩
  intro x y hx hy
  have hh:=hbd (1+x) y ⟨by linarith [hx.1],by linarith [hx.2]⟩ hy
  have he : (1:ℂ)+((x:ℂ)+(y:ℂ)*I)=((1+x:ℝ):ℂ)+(y:ℂ)*I := by push_cast; ring
  simpa only [M,he,show (1+x:ℝ)-1/2=x+1/2 by ring] using! hh

end
end GouSelectorTransform
