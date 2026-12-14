import Conjectures.Tfc.Tf081.Kernel

open MeasureTheory Filter Set Real Topology
noncomputable section
namespace TF081

def rest (a u : ℝ) : ℝ :=
  (u^(-(1+a)/2)-1)*(1-u)^(a-1) - u^(-(1+a)/2)*(1+u)^(a-1)

theorem rest_bound {a u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hu : u ∈ Ioo (0:ℝ) 1) :
    ‖rest a u‖ ≤ u^(-(3/4:ℝ)) := by
  obtain ⟨hu,hu'⟩ := hu
  have hp := Real.rpow_pos_of_pos hu (-(1+a)/2)
  have ht := Real.rpow_le_rpow_of_exponent_ge hu hu'.le
    (show -(3/4:ℝ) ≤ -(1+a)/2 by linarith)
  have h1 : 1 ≤ u^(-(1+a)/2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu'.le
      (show -(1+a)/2 ≤ (0:ℝ) by linarith)
  have h2 : u^(-(1+a)/2)*u ≤ 1 := by
    rw [← Real.rpow_add_one hu.ne']
    exact Real.rpow_le_one hu.le hu'.le (by linarith)
  have h3 : (1-u)^(a-1) ≤ (1-u)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge (show 0 < 1-u by linarith)
      (by linarith) (show (-1:ℝ) ≤ a-1 by linarith)
  have h4 := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1+u by linarith)
    (show a-1 ≤ 0 by linarith)
  have h5 : 0 < 1-u := by linarith
  unfold rest
  rw [Real.norm_eq_abs]
  apply abs_sub_le_iff.mpr
  constructor
  · apply le_trans (sub_le_self _ (by positivity))
    refine (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1)).trans (le_trans ?_ ht)
    rw [← div_eq_mul_inv,div_le_iff₀ h5]
    linarith
  · apply le_trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h1) (by positivity)))
    exact (mul_le_of_le_one_right hp.le h4).trans ht

private theorem majorant :
    IntegrableOn (fun u : ℝ => u^(-(3/4:ℝ))) (Ioo 0 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)

theorem rest_int {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    IntegrableOn (rest a) (Ioo 0 1) := by
  apply majorant.mono' (by unfold rest; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact rest_bound ha ha' hu

theorem rest_lim :
    Tendsto (fun a => ∫ u in Ioo (0:ℝ) 1, rest a u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioo (0:ℝ) 1, rest 0 u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => u^(-(3/4:ℝ))) (.of_forall fun _ => by unfold rest; fun_prop)
    ?_ majorant ?_
  · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with a ha hb
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact rest_bound (show 0<a from ha).le hb.le hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h0 := hu.1
    have h1 : 0 < 1-u := sub_pos.mpr hu.2
    have h2 : 0 < 1+u := by linarith
    have h : ContinuousAt (fun a => rest a u) 0 := by
      unfold rest
      fun_prop (disch := positivity)
    exact h.continuousWithinAt

end TF081
end
