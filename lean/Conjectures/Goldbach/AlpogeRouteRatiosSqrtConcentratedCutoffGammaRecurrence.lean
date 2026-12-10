import Mathlib
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace ConcCutoff
noncomputable def integrand (s r : ℂ) (x : ℝ) := (x:ℂ)^s*Complex.exp (-r*(x:ℂ))
lemma norm_integrand {x : ℝ} (hx : 0<x) (s r : ℂ) :
    ‖integrand s r x‖ = x^s.re*Real.exp (-(r.re*x)) := by
  simp [integrand,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp,Complex.mul_re]
lemma integrable {a : ℝ} (ha : 0<a) (s r : ℂ) (hr : 0<r.re) :
    IntegrableOn (integrand s r) (Ioi a) := by
  have hm : AEStronglyMeasurable (integrand s r) (volume.restrict (Ioi a)) := by unfold integrand; fun_prop
  by_cases h : 0 ≤ s.re
  · have hi : IntegrableOn (fun x : ℝ => x^s.re*Real.exp (-(r.re*x))) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s.re) (p:=1) (b:=r.re)
        (by linarith) (by norm_num) hr
    apply (hi.mono_set (Ioi_subset_Ioi ha.le)).mono' hm
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (norm_integrand (ha.trans hx) s r).le
  · have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a).const_mul (a^s.re)
    apply hi.mono' hm
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [norm_integrand (ha.trans hx),← neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha (le_of_lt hx) (le_of_not_ge h)) (Real.exp_pos _).le
lemma derivative {x : ℝ} (hx : 0<x) (s r : ℂ) :
    HasDerivAt (integrand s r) (s*integrand (s-1) r x - r*integrand s r x) x := by
  have hpow : HasDerivAt (fun y : ℝ => (y:ℂ)^s) (s*(x:ℂ)^(s-1)) x := by
    by_cases h : s=0
    · subst s; simpa using (hasDerivAt_const x (1:ℂ))
    · exact hasDerivAt_ofReal_cpow_const hx.ne' h
  have hh := hpow.mul (((hasDerivAt_id x).ofReal_comp.const_mul (-r)).cexp)
  apply hh.congr_deriv
  dsimp [integrand]; push_cast; ring
end ConcCutoff
open ConcCutoff
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCutoffGammaRecurrence : (by
  classical
  exact
    let Q := fun (a : ℝ) (s rate : ℂ) =>
      ∫ x : ℝ in Set.Ioi a, (x : ℂ)^(s-1)*Complex.exp (-rate*(x : ℂ))
    ∀ (a : ℝ) (s rate : ℂ), 0 < a → 0 < rate.re →
      MeasureTheory.IntegrableOn
        (fun x : ℝ => (x : ℂ)^(s-1)*Complex.exp (-rate*(x : ℂ))) (Set.Ioi a) ∧
      rate*Q a (s+1) rate = s*Q a s rate+(a : ℂ)^s*Complex.exp (-rate*(a : ℂ))) := by
  intro Q a s r ha hr
  have h := integrable ha s r hr
  have h' := integrable ha (s-1) r hr
  refine ⟨h',?_⟩
  have hi := (h'.const_mul s).sub (h.const_mul r)
  have hd := fun x (hx : x ∈ Set.Ici a) => derivative (ha.trans_le hx) s r
  have lim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun x (hx : x ∈ Ioi a) => derivative (ha.trans hx) s r) hi h
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi lim
  rw [integral_sub (h'.const_mul s) (h.const_mul r),integral_const_mul,integral_const_mul] at he
  change r*(∫ x in Ioi a, integrand (s+1-1) r x) = s*(∫ x in Ioi a, integrand (s-1) r x) + integrand s r a
  rw [add_sub_cancel_right]
  linear_combination -he
