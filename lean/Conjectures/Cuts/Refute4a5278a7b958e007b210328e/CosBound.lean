import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.CosIntegrate
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Band
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.GShift

open MeasureTheory Set Metric Real
noncomputable section
namespace Shift18.CosGrid

lemma cont_grid (P B L : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun σ => sumG P B L (h σ) σ) := by
  unfold sumG
  apply continuous_finsetSum
  intro k _
  have hp : Continuous (fun σ => pt P B σ k) := by unfold pt;fun_prop
  exact (Complex.continuous_ofReal.comp (g_cont.comp (hp.add hh))).mul
    (e_cont.comp (continuous_const.mul hp))

theorem shift_bound (P B L A : ℝ) (hB : 10 ≤ B) (hA : 10 ≤ A)
    (σ : ℝ) (hs : σ ∈ seg) :
    ‖sumG P B L (σ/A) σ-sumG P B L 0 σ‖ ≤ 6*B*(7/A) := by
  have hp : 0 < A := by linarith
  unfold sumG
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ s P B, 7/A := by
      apply Finset.sum_le_sum
      intro k _
      rw [add_zero,←sub_mul,norm_mul,e_norm,mul_one,←Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs]
      apply (g_lip _ _).trans
      rw [add_sub_cancel_left, abs_div, abs_of_nonneg hs.1,abs_of_pos hp]
      exact div_le_div_of_nonneg_right (by linarith [hs.2,pi_lt_d2]) hp.le
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (s_bound P B hB) (by positivity)

lemma trace_all (P B L A : ℝ) (hB : 10 ≤ B) (hL : 100 ≤ L) (hA : 10 ≤ A) :
    EqOn (fun σ : ℝ => T L (σ/A) (cosPart P B σ)) (fun σ => sumG P B L (σ/A) σ) seg := by
  intro σ hσ
  apply trace_eq P B L _ hσ (by linarith) (by linarith)
  have ha : 0 < A := by linarith
  rw [abs_div,abs_of_pos ha,abs_of_nonneg hσ.1,div_le_one ha]
  linarith [hσ.2,pi_lt_d2]

theorem main_term (P B L A : ℝ) (hB : 10 ≤ B) (hL : 100 ≤ L) (hA : 10 ≤ A) :
    IntegrableOn (fun σ : ℝ => T L (σ/A) (cosPart P B σ)) seg ∧
    B * (2*‖wave (fun _ => 1) 0 (L-4*B)‖) - 294*B/A ≤
      ‖∫ σ in seg, e (4*σ)*T L (σ/A) (cosPart P B σ)‖ := by
  have he := trace_all P B L A hB hL hA
  have hp : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hc := cont_grid P B L (h := fun σ => σ/A) (by fun_prop)
  have hc0 := cont_grid P B L (h := fun _ => 0) continuous_const
  have hc1 := e_cont.comp (show Continuous (fun σ : ℝ => 4*σ) by fun_prop)
  refine ⟨hc.continuousOn.congr he |>.integrableOn_Icc,?_⟩
  have hw : EqOn (fun σ : ℝ => e (4*σ) * T L (σ/A) (cosPart P B σ))
      (fun σ => e (4*σ) * sumG P B L (σ/A) σ) seg := fun _ h => congrArg _ (he h)
  rw [setIntegral_congr_fun (show MeasurableSet seg from measurableSet_Icc) hw]
  have hn :
      ‖∫ σ in seg, e (4*σ)*sumG P B L 0 σ‖ = B*(2*‖wave (fun _ => 1) 0 (L-4*B)‖) := by
    rw [flat P B L hb, norm_mul,e_norm,one_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hb,norm_mul]
    norm_num
  rw [←hn,sub_le_comm]
  refine (norm_sub_norm_le _ _).trans ?_
  have hi1 : Integrable (fun σ => e (4*σ)*sumG P B L (σ/A) σ) (volume.restrict seg) := (hc1.mul hc).integrableOn_Icc
  have hi2 : Integrable (fun σ => e (4*σ)*sumG P B L 0 σ) (volume.restrict seg) := (hc1.mul hc0).integrableOn_Icc
  rw [norm_sub_rev,←integral_sub hi1 hi2]
  have hμ : volume.real seg ≤ 7 := by
    rw [seg,Real.volume_real_Icc]
    exact max_le (by linarith [pi_lt_d2]) (by norm_num)
  refine (norm_setIntegral_le_of_norm_le_const (C := 6*B*(7/A))
    (isCompact_Icc.measure_lt_top) ?_).trans ?_
  · intro σ hσ
    rw [←mul_sub,norm_mul,e_norm,one_mul]
    exact shift_bound P B L A hB hA σ hσ
  · refine (mul_le_mul_of_nonneg_left hμ (by positivity)).trans ?_
    exact le_of_eq (by ring)

end Shift18.CosGrid
namespace Shift18

theorem cos_lower (ω : ℝ) (hw : wave (fun _ => 1) 0 ω ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ L P B A : ℝ, 100 ≤ L → 10 ≤ B → 10 ≤ A →
      1/d ≤ A → |L-4*B-ω| ≤ d →
      IntegrableOn (fun σ : ℝ => T L (σ/A) (cosPart P B σ)) seg ∧
      d*B ≤ ‖∫ σ in seg, e (4*σ)*T L (σ/A) (cosPart P B σ)‖ := by
  let F := wave (fun _ => 1) 0
  have hf : Continuous F := wave_cont _ _ continuous_const
  have hp : 0 < ‖F ω‖ := norm_pos_iff.mpr hw
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.norm.continuousAt (x := ω))
    _ (half_pos hp)
  let d := min (δ/2) (‖F ω‖/300)
  have hd : 0 < d := by unfold d;positivity
  refine ⟨d,hd,?_⟩
  intro L P B A hl hb ha ht hω
  obtain ⟨hi,hk⟩ := CosGrid.main_term P B L A hb hl ha
  refine ⟨hi,le_trans ?_ hk⟩
  have hh := h (x := L-4*B) (by
    rw [Real.dist_eq];exact lt_of_le_of_lt (hω.trans (min_le_left _ _)) (by linarith))
  rw [Real.dist_eq,abs_lt] at hh
  have ha' : 0 < A := by linarith
  have hb' : 0 ≤ B := by linarith
  have h1 := (div_le_iff₀ hd).mp ht
  have h2 : 294*B/A ≤ 294*B*d := by
    rw [div_le_iff₀ ha']
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 294*B by positivity)]
  have hr : 295*d ≤ 2*‖F (L-4*B)‖ := by
    linarith [hh.1,show d ≤ ‖F ω‖/300 from min_le_right _ _]
  change d*B ≤ B*(2*‖F (L-4*B)‖) - 294*B/A
  nlinarith [mul_le_mul_of_nonneg_left hr hb']

end Shift18
