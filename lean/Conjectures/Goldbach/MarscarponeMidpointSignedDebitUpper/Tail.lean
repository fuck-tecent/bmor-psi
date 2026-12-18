import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Bridge
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.OuterLaw

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointSeed Euler
open scoped Classical Topology
noncomputable section

def integrand (t : ℝ) := Real.log (t-1)/t

lemma integrand_cont : ContinuousOn integrand (Set.Ici 2) := by
  unfold integrand
  apply ContinuousOn.div
  · exact (continuousOn_id.sub continuousOn_const).log fun x hx => by
      have : (2:ℝ) ≤ x := hx
      change x-1 ≠ 0
      linarith
  · exact continuousOn_id
  · intro x hx
    have : (2:ℝ) ≤ x := hx
    linarith

lemma tail_eq : tail = ∫ t in (2:ℝ)..(1/u-1), integrand t := by
  let f := fun x : ℝ => 1/x - 1
  let g := fun x : ℝ => -(1/x^2)
  have hl (x : ℝ) (hx : x ∈ Set.uIcc u (1/3)) : 0 < x ∧ x ≤ 1/3 := by
    rw [Set.uIcc_of_le (by norm_num [u])] at hx
    exact ⟨lt_of_lt_of_le (by norm_num [u]) hx.1,hx.2⟩
  have hder (x : ℝ) (hx : x ∈ Set.uIcc u (1/3)) : HasDerivAt f (g x) x := by
    have hp := (hl x hx).1
    unfold f g
    convert ((hasDerivAt_id' x).inv hp.ne').sub_const 1 using 1
    · funext y; simp [one_div]
    · simp [div_eq_mul_inv]
  have hg : ContinuousOn g (Set.uIcc u (1/3)) :=
    (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hl x hx).1.ne')).neg
  have hf : ContinuousOn integrand (f '' Set.uIcc u (1/3)) := by
    apply integrand_cont.mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨h1,h2⟩ := hl x hx
    change 2 ≤ 1/x - 1
    linarith [(le_div_iff₀ h1).mpr (by linarith : 3*x ≤ 1)]
  have hi := intervalIntegral.integral_comp_mul_deriv' hder hg hf
  rw [show f (1/3) = 2 by norm_num [f],show f u = 1/u-1 by rfl,intervalIntegral.integral_symm (b := 1/u-1) (a := 2)] at hi
  unfold tail
  rw [← neg_inj,← hi,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  obtain ⟨h1,h2⟩ := hl x hx
  have h3 : 1-x ≠ 0 := by linarith
  have h4 : 1/x-1 ≠ 0 := by
    rw [div_sub_one h1.ne']
    exact div_ne_zero h3 h1.ne'
  simp only [Function.comp_apply,integrand,f,g]
  rw [show 1/x-1-1 = (1-2*x)/x by field_simp; ring]
  field_simp

lemma tail_nonneg : 0 ≤ tail := by
  rw [tail_eq]
  exact intervalIntegral.integral_nonneg (by norm_num [u])
    fun x hx => div_nonneg (Real.log_nonneg (by linarith [hx.1])) (by linarith [hx.1])

lemma upper_formula {s : ℝ} (hs : 3 < s) (hu : s ≤ 1/u) :
    bigF s ≤ 2 * Real.exp Real.eulerMascheroniConstant / s * (1+tail) := by
  rw [bigF,ite_eq_right (not_le.mpr hs),tail_eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (by linarith))
  refine add_le_add le_rfl ?_
  change (∫ t in (2:ℝ)..s-1, integrand t) ≤ _
  apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
  · apply (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono
    intro t ht
    have := ht.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num [u])]
    exact integrand_cont.mono Set.Icc_subset_Ici_self

end
end SignedDebit.Sieve
