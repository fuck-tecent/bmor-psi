import Mathlib
open scoped Topology
open Set MeasureTheory Filter
namespace GouPolynomialDecay
noncomputable section

theorem fourth_exp_decay {c:ℝ} (hc:0<c) : ∃ K:ℝ,0<K ∧ ∀ y:ℝ,1 ≤ |y| →
    (1+|y|)^4*Real.exp (-c*|y|) ≤ K/(1+y^2) := by
  refine ⟨32*720/c^6,by positivity,?_⟩
  intro y hy
  have hcy:0 ≤ c*|y|:=by positivity
  have he:=Real.pow_div_factorial_le_exp (c*|y|) hcy 6
  norm_num [mul_pow] at he
  have he':c^6*|y|^6 ≤ 720*Real.exp (c*|y|):=by linarith
  have hexp:Real.exp (c*|y|)*Real.exp (-c*|y|)=1:=by
    rw [← Real.exp_add]; convert Real.exp_zero using 2 <;> ring
  have hh:=mul_le_mul_of_nonneg_right he' (Real.exp_pos (-c*|y|)).le
  have hb:|y|^6*Real.exp (-c*|y|) ≤ 720/c^6:=by
    apply (le_div_iff₀ (pow_pos hc 6)).mpr
    nlinarith [hexp]
  have h1:1+y^2 ≤ 2*|y|^2:=by rw [sq_abs]; nlinarith [sq_abs y]
  have h2:(1+|y|)^4 ≤ 16*|y|^4:=by
    calc
      _ ≤ (2*|y|)^4 := by gcongr; linarith
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity : 0<1+y^2)).mpr
  calc
    _ ≤ (16*|y|^4)*Real.exp (-c*|y|)*(2*|y|^2) := by gcongr
    _ = 32*(|y|^6*Real.exp (-c*|y|)) := by ring
    _ ≤ 32*(720/c^6) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem integrable_of_decay {f:ℝ→ℂ} (hf:Continuous f) {C:ℝ}
    (hbd:∀y:ℝ,2 ≤ |y| → ‖f y‖ ≤ C/(1+y^2)) : Integrable f := by
  have hcomp:IntegrableOn f (Icc (-2:ℝ) 2):=hf.continuousOn.integrableOn_compact isCompact_Icc
  have htail:IntegrableOn f (Icc (-2:ℝ) 2)ᶜ:=by
    have hmaj:IntegrableOn (fun y:ℝ=>C/(1+y^2)) (Icc (-2:ℝ) 2)ᶜ:=by
      simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul C).integrableOn
    apply hmaj.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl : MeasurableSet (Icc (-2:ℝ) 2)ᶜ)] with y hy
    exact hbd y (le_of_not_ge fun h=>hy (abs_le.mp h))
  have hh:=hcomp.union htail
  rwa [union_compl_self,integrableOn_univ] at hh

end
end GouPolynomialDecay
