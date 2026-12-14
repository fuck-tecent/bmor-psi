import Conjectures.Tfc.Tf047.Data
import Mathlib
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set Metric
noncomputable section
namespace TF47
variable {N : ℕ} {q₀ : ℝ} {s : Family N (4/3) q₀} {C : ℕ → ℝ}

lemma variAverage (a : State s C) (x : ℕ → Space N) (r : ℕ → ℝ) (hr : ∀ i, 0<r i)
    {y : ℝ} (flat : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z ∈ ball (x i) (r i), |a.ρ i z-y|≤ε)
    {w : ℕ → ℝ} {b : ℝ} (hw : Tendsto w atTop (𝓝 b))
    (F : ℝ × ℝ → ℝ) (hf : Continuous F) :
    Tendsto (fun i => (∫ z in ball (x i) (r i),F (w i,a.ρ i z)) /
      volume.real (ball (x i) (r i))) atTop (𝓝 (F (b,y))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=(b,y))) _ (half_pos he)
  filter_upwards [flat (δ/2) (half_pos hδ),Metric.tendsto_nhds.mp hw δ hδ] with i hi hw'
  let B := ball (x i) (r i)
  have hp : 0 < volume.real B := ENNReal.toReal_pos
    (measure_ball_pos volume (x i) (hr i)).ne' measure_ball_lt_top.ne
  have H : Continuous (fun z => F (w i,a.ρ i z)) :=
    hf.comp (continuous_const.prodMk (a.cont i))
  have hi' : IntegrableOn (fun z => F (w i,a.ρ i z)) B volume :=
    (H.continuousOn.integrableOn_compact (isCompact_closedBall (x i) (r i))).mono_set
      ball_subset_closedBall
  have hle : ‖∫ z in B, F (w i,a.ρ i z)-F (b,y)‖ ≤ ε/2 * volume.real B := by
    apply norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
    intro z hz
    rw [←dist_eq_norm]
    apply le_of_lt
    apply h
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hw',by rw [Real.dist_eq]; exact (hi z hz).trans_lt (half_lt_self hδ)⟩
  rw [integral_sub hi' (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,
    smul_eq_mul,Real.norm_eq_abs] at hle
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact ((div_le_iff₀ hp).mpr hle).trans_lt (half_lt_self he)

lemma variVol (hn : 2 ≤ N) (x : ℕ → Space N) (r : ℕ → ℝ) (hr : ∀ i, 0<r i)
    (tr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => volume.real (ball (x i) (r i))) atTop (𝓝 0) := by
  have ht := (tr.pow N).mul_const (volume.real (ball (0 : Space N) 1))
  rw [zero_pow (show N ≠ 0 by omega),zero_mul] at ht
  apply ht.congr'
  filter_upwards with i
  rw [Measure.addHaar_real_ball_center volume (x i)]
  simpa only [Measure.real,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (hr i).le _)] using
    congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos volume (0 : Space N) (hr i)).symm

end TF47
