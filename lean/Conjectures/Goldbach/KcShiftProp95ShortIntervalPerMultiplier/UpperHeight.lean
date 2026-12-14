import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Family
namespace KcShift95
open Filter
noncomputable section

def analyticH (x : ℝ) : ℕ := auxHeight (4*x)

lemma analyticH_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ analyticH x ∧ x < (analyticH x : ℝ) ∧ (analyticH x : ℝ) ≤ 4*x := by
  have h := auxHeight_bounds (x := 4*x) (by linarith)
  unfold analyticH
  exact ⟨h.1, by linarith [h.2.2], h.2.1⟩

lemma analyticH_tendsto : Tendsto analyticH atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (max 2 (n : ℝ))] with x hx
  have h2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hn : (n : ℝ) ≤ x := (le_max_right _ _).trans hx
  exact_mod_cast hn.trans (analyticH_bounds h2).2.1.le

lemma analyticH_log {x : ℝ} (hx : 4 ≤ x) :
    Real.log x ≤ Real.log (analyticH x : ℝ) ∧
    Real.log (analyticH x : ℝ) ≤ 2*Real.log x := by
  obtain ⟨_,hh1,hh2⟩ := analyticH_bounds (by linarith : 2 ≤ x)
  have hx0 : 0 < x := by linarith
  have hh0 : (0 : ℝ) < analyticH x := hx0.trans hh1
  refine ⟨Real.log_le_log hx0 hh1.le,?_⟩
  have h := Real.log_le_log hh0 hh2
  rw [Real.log_mul (by norm_num) hx0.ne'] at h
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hx]

/-- Making the power-of-two carrier the analytic height keeps the major cutoffs identical.
A strict mark-budget margin absorbs its bounded multiplicative enlargement. -/
lemma eventually_family_analytic {B B' θ : ℝ} (hB' : 0 ≤ B') (hBB' : B' < B)
    (hθ : 0 < θ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, KcThm26.Family (analyticH x) k (stdLam x B) B' θ := by
  have hB : 0 < B := hB'.trans_lt hBB'
  have hdiff : 0 < B-B' := by linarith
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_family hB hθ k,
    ht.eventually_ge_atTop (B'*Real.log 2/(B-B'))] with x hx hf hlg
  obtain ⟨hlog1,hlog2⟩ := analyticH_log hx
  have hx0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hH0 := hx0.trans_le hlog1
  have hsmall := auxHeight_log_bounds (by linarith : 2 ≤ x)
  refine ⟨?_, hf.2.1.trans (Real.rpow_le_rpow (by positivity : 0 ≤ Real.log (auxHeight x : ℝ))
    (hsmall.2.trans hlog1) hθ.le), hf.2.2⟩
  have hlog := Real.log_le_log hH0 hlog2
  rw [Real.log_mul (by norm_num) hx0.ne'] at hlog
  have hmul : B'*Real.log 2 ≤ (B-B')*Real.log (Real.log x) := by
    have h := (div_le_iff₀ hdiff).mp (show B'*Real.log 2/(B-B') ≤ Real.log (Real.log x) from hlg)
    simpa only [mul_comm] using h
  calc B'*Real.log (Real.log (analyticH x:ℝ)) ≤ B'*(Real.log 2+Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_left hlog hB'
      _ ≤ B*Real.log (Real.log x) := by nlinarith
      _ = stdLam x B 1 := by simp [stdLam]

lemma eventually_rpow_analytic {δ δ' : ℝ} (hδ : 0 ≤ δ) (hh : δ < δ') :
    ∀ᶠ x : ℝ in atTop, (analyticH x : ℝ)^δ ≤ x^δ' := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hh)).eventually_ge_atTop ((4:ℝ)^δ)] with x hx hp
  have hx0 : 0 < x := by linarith
  have h := (analyticH_bounds hx).2.2
  calc (analyticH x : ℝ)^δ ≤ (4*x)^δ := Real.rpow_le_rpow (by positivity) h hδ
    _ = (4:ℝ)^δ*x^δ := Real.mul_rpow (by norm_num) hx0.le
    _ ≤ x^(δ'-δ)*x^δ := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = x^δ' := by rw [← Real.rpow_add hx0]; congr 1; ring

end
end KcShift95
