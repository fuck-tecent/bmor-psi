import Conjectures.TriangleLogSaving.SM12.Defs

noncomputable section
open MeasureTheory Set
namespace Mesh12.Jensen

private theorem log_side {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    |Real.log a - Real.log b| ≤ (1/δ) * |a-b|^δ * (a^(-δ) + b^(-δ)) := by
  have hpow := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb.le hδ.le h1
  rw [sub_add_cancel] at hpow
  have hl := Real.log_le_sub_one_of_pos (show 0 < a^δ / b^δ by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow ha, Real.log_rpow hb] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (Real.rpow_nonneg ha.le (-δ))) (by have := sub_nonneg.mpr hab; positivity))
  rw [Real.rpow_neg hb.le]
  have h2 : a^δ / b^δ - 1 ≤ (a-b)^δ / b^δ := by
    rw [sub_le_iff_le_add]
    field_simp
    linarith
  have h3 : δ * (Real.log a - Real.log b) ≤ (a-b)^δ / b^δ := by linarith
  convert (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using h3) using 1
  ring

theorem log_est_le {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ (1/δ) * |a-b|^δ * (a^(-δ) + b^(-δ)) := by
  rcases le_total b a with h | h
  · exact log_side hδ h1 ha hb h
  · rw [abs_sub_comm, abs_sub_comm a, add_comm]
    exact log_side hδ h1 hb ha h

theorem log_est {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ (1/δ) * |a-b|^δ * (a^(-δ) + b^(-δ)) :=
  log_est_le hδ h1.le ha hb

theorem log_est_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a-b| * (a⁻¹ + b⁻¹) := by
  simpa [Real.rpow_neg ha.le, Real.rpow_neg hb.le] using log_est_le (δ := 1) zero_lt_one le_rfl ha hb

theorem int_log {D : Set ℂ} (hD : IsCompact D) {f : ℂ → ℂ} (hf : ContinuousOn f D)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hi : IntegrableOn (fun z => ‖f z‖^(-δ)) D) :
    IntegrableOn (fun z => Real.log ‖f z‖) D := by
  have hs := hD.isClosed.measurableSet
  have hh : ContinuousOn (fun z => |‖f z‖ - 1| ^ δ) D :=
    (hf.norm.sub continuousOn_const).abs.rpow_const (fun _ _ => Or.inr hδ.le)
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hh
  have hbase : Integrable (fun z => ‖f z‖ ^ (-δ) + 1) (volume.restrict D) :=
    hi.add (integrableOn_const hD.measure_lt_top.ne)
  refine (hbase.const_mul ((1/δ) * |M|)).mono'
    ((hf.norm.aestronglyMeasurable hs).aemeasurable.log.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  simp only [Real.norm_eq_abs]
  rcases (norm_nonneg (f z)).eq_or_lt with h | h
  · rw [← h, Real.log_zero, abs_zero]
    positivity
  have ht := hM z hz
  rw [Real.norm_of_nonneg (by positivity)] at ht
  have he := log_est hδ h1 h zero_lt_one
  rw [Real.log_one, sub_zero, Real.one_rpow] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht.trans (le_abs_self M)) (by positivity)) (by positivity))

end Mesh12.Jensen
