import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFubini

noncomputable section

namespace Dwork.Tau.Mean.Geom

open MeasureTheory

/- The variables on Flat are the first column (t,u) and the slope y of
   the bottom row. In these coordinates the left action is the composition
   of a translation in y and a determinant-one map on the first column. -/
private abbrev Flat := (ℝ × ℝ) × ℝ

private def chart (v : Flat) : Point := (v.1.2, v.2, v.1.1 / v.1.2)

private theorem chart_measurable : Measurable chart := by
  unfold chart
  fun_prop

private theorem lintegral_chart_aux {u : ℝ} (hu : u ≠ 0)
    (G : ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ t : ℝ, G (t / u) = ENNReal.ofReal |u| * ∫⁻ x : ℝ, G x := by
  simp only [div_eq_mul_inv]
  rw [← lintegral_map hG (measurable_mul_const _), Real.map_volume_mul_right (inv_ne_zero hu),
    lintegral_smul_measure, inv_inv, smul_eq_mul]

private theorem chart_preserves : MeasurePreserving chart volume μ := by
  refine ⟨chart_measurable, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have hm : Measurable (fun w : Point => ENNReal.ofReal |w.1|) := by fun_prop
  have ht : Measurable (fun z : ℝ × ℝ => ∫⁻ y : ℝ, F (z.2, y, z.1 / z.2)) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  rw [lintegral_map hF chart_measurable, μ, lintegral_withDensity_eq_lintegral_mul _ hm hF]
  rw [Measure.volume_eq_prod, lintegral_prod (fun a => F (chart a)) (hF.comp chart_measurable).aemeasurable]
  simp only [chart]
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), lintegral_prod_symm _ ht.aemeasurable]
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ),
    lintegral_prod _ (hm.mul hF).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with u hu
  change (∫⁻ t : ℝ, ∫⁻ y : ℝ, F (u, y, t / u)) =
    ∫⁻ v : ℝ × ℝ, ENNReal.ofReal |u| * F (u, v)
  have hfu : Measurable (fun v : ℝ × ℝ => F (u, v)) := by fun_prop
  have hgu : Measurable (fun x : ℝ => ∫⁻ y : ℝ, F (u, y, x)) := by
    apply Measurable.lintegral_prod_left
    unfold Function.uncurry
    fun_prop
  rw [lintegral_const_mul _ hfu, Measure.volume_eq_prod, lintegral_prod_symm _ hfu.aemeasurable]
  exact lintegral_chart_aux hu _ hgu

private def col (g : SL) (z : ℝ × ℝ) : ℝ × ℝ :=
  (g 0 0 * z.1 + g 0 1 * z.2, g 1 0 * z.1 + g 1 1 * z.2)

private theorem col_preserves (g : SL) : MeasurePreserving (col g) volume volume := by
  have hm : MeasurePreserving (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℝ)) volume volume := by
    refine ⟨(Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℝ)).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp)]
    simp
  have h := measurePreserving_finTwoArrow (volume (α := ℝ))
  have h1 := (h.comp hm).comp (h.symm MeasurableEquiv.finTwoArrow)
  unfold col
  simpa [Function.comp_def, MeasurableEquiv.finTwoArrow_apply,
    MeasurableEquiv.finTwoArrow_symm_apply, Matrix.toLin'_apply, Matrix.mulVec_fin_two,
    Measure.volume_eq_prod] using h1

private def move (g : SL) (v : Flat) : Flat :=
  (col g v.1, v.2 - g 1 0 / (v.1.2 * (col g v.1).2))

private theorem move_preserves (g : SL) : MeasurePreserving (move g) volume volume := by
  have hm : Measurable (move g) := by unfold move col; fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm, Measure.volume_eq_prod,
    lintegral_prod (fun a => F (move g a)) (hF.comp hm).aemeasurable, lintegral_prod _ hF.aemeasurable]
  have htx : Measurable (fun z : ℝ × ℝ => ∫⁻ y : ℝ, F (z, y)) := by
    apply Measurable.lintegral_prod_right
    exact hF
  refine Eq.trans ?_ ((col_preserves g).lintegral_comp htx)
  apply lintegral_congr
  intro z
  exact lintegral_sub_right_eq_self (μ := volume) (fun y => F (col g z, y))
    (g 1 0 / (z.2 * (col g z).2))

private theorem chart_move (g : SL) {v : Flat} (h : v.1.2 ≠ 0) :
    chart (move g v) = act g (chart v) := by
  have hh (i : Fin 2) : g i 0 * (v.1.1 / v.1.2) + g i 1 =
      (g i 0 * v.1.1 + g i 1 * v.1.2) / v.1.2 := by
    field_simp
  simp only [chart, move, col, act, hh, div_mul_cancel₀ _ h, div_div_div_cancel_right₀ h]

theorem measurePreserving_act (g : SL) : MeasurePreserving (act g) μ μ := by
  refine ⟨measurable_act g, ?_⟩
  calc
    Measure.map (act g) μ = Measure.map (act g ∘ chart) volume := by
      rw [← Measure.map_map (measurable_act g) chart_measurable, chart_preserves.map_eq]
    _ = Measure.map (chart ∘ move g) volume := by
      apply Measure.map_congr
      filter_upwards [chart_preserves.quasiMeasurePreserving.ae ae_u_ne] with v hv
      exact (chart_move g hv).symm
    _ = μ := (chart_preserves.comp (move_preserves g)).map_eq

theorem act_mul_ae (g h : SL) : ∀ᵐ w ∂μ, act (g*h) w = act g (act h w) := by
  have hn (k : SL) := (measurePreserving_act k).quasiMeasurePreserving.ae ae_u_ne
  filter_upwards [ae_u_ne, hn h, (measurePreserving_act h).quasiMeasurePreserving.ae (hn g)]
    with w hu hh hgh
  exact act_mul g h w hu hh hgh

end Dwork.Tau.Mean.Geom
