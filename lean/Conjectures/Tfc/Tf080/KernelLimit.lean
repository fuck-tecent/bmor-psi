import Conjectures.Tfc.Tf080.Kernel

open MeasureTheory Filter Real Topology TfcTf000 TfcTf000.AlphaZero
noncomputable section
namespace TF080

private theorem limitPos {d : ℝ} (hd : 0 < d) :
    Tendsto (fun a : ℝ => K a d / a) (𝓝[>] 0) (𝓝 (Tf086LocalProof.TF086compact.K d)) := by
  let X := exp (d/2)
  let Y := exp (-d/2)
  have hxy : Y < X := Real.exp_lt_exp.mpr (by linarith)
  have h1 : 0 < X-Y := sub_pos.mpr hxy
  have h2 : 0 < X+Y := by unfold X Y; positivity
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := rieszConstant_div_alpha_tendsto (N:=3) (by decide)
  rw [TF082Q.sphere_eq, TF082Q.σ] at hr
  have h := (((hr.const_mul (2*π)).div (ht.const_sub 1) (by norm_num)).mul
    (((Real.continuousAt_const_rpow h1.ne').tendsto.comp (ht.sub_const 1)).sub
     ((Real.continuousAt_const_rpow h2.ne').tendsto.comp (ht.sub_const 1))))
  simp only [zero_sub,Real.rpow_neg_one,sub_zero,div_one,Function.comp_def] at h
  have he : Tf086LocalProof.TF086compact.K d =
      2*π*(1/(4*π))*((X-Y)⁻¹-(X+Y)⁻¹) := by
    have ha : exp (-(3/2)*d) = Y^3 := by
      unfold Y
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hb : exp (-2*d) = Y^4 := by
      unfold Y
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hc : X*Y = 1 := by unfold X Y; rw [← Real.exp_add]; ring_nf; simp
    have he' : 0 < 1-Y^4 := by rw [← hb]; simpa using Real.exp_lt_one_iff.mpr (show -2*d<0 by linarith)
    rw [Tf086LocalProof.TF086compact.K,abs_of_pos hd,ha,hb]
    field_simp [Real.pi_pos]
    linear_combination (norm := ring) (4*Y*(X*Y+1)) * hc
  rw [he]
  apply h.congr'
  filter_upwards with a
  unfold K
  simp only [hd.ne',↓reduceIte,abs_of_pos (show 0 < exp (d/2)-exp (-d/2) from h1)]
  dsimp [X,Y]
  ring

theorem K_limit (d : ℝ) :
    Tendsto (fun a : ℝ => K a d / a) (𝓝[>] 0) (𝓝 (Tf086LocalProof.TF086compact.K d)) := by
  rcases lt_trichotomy 0 d with h|rfl|h
  · exact limitPos h
  · simp [K,Tf086LocalProof.TF086compact.K]
  · simpa only [K_even,Tf086LocalProof.TF086compact.K,abs_neg] using limitPos (neg_pos.mpr h)

end TF080
end
