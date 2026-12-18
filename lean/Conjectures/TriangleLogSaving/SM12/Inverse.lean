import Conjectures.TriangleLogSaving.SM12.Defs

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Mesh12

private lemma inverse_ae_im : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  rw [ae_iff]
  let s : Set (ℝ × ℝ) := univ ×ˢ ({0} : Set ℝ)
  have hs : MeasurableSet s := (isClosed_univ.prod (isClosed_singleton (x := (0 : ℝ)))).measurableSet
  have he : {z : ℂ | ¬ z.im ≠ 0} = Complex.measurableEquivRealProd ⁻¹' s := by
    ext z
    simp [s]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp

private lemma inverse_im_integrable {D : Set ℂ} (hD : IsCompact D) {e : ℝ} (he : e < 1) :
    Integrable (fun z : ℂ => |z.im| ^ (-e)) (volume.restrict D) := by
  obtain ⟨R, hR⟩ := hD.exists_bound_of_continuousOn continuous_id.continuousOn
  let s := Metric.ball (0 : ℝ) (R + 1)
  have ht : IntegrableOn (fun t : ℝ => |t| ^ (-e)) s := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := e) (by simp) (by simpa)
    · filter_upwards with t
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    · exact (measurable_id.abs.pow_const _).aestronglyMeasurable
  have hp : IntegrableOn (fun p : ℝ × ℝ => |p.2| ^ (-e)) (s ×ˢ s) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    let _ : IsFiniteMeasure (volume.restrict s) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact Integrable.comp_snd ht _
  have hp' := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).2 hp
  refine hp'.mono_set ?_
  intro z hz
  have hz' : ‖z‖ < R+1 := lt_of_le_of_lt (hR z hz) (by linarith)
  change (z.re,z.im) ∈ s ×ˢ s
  simp only [s, mem_prod, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm z) hz',
    lt_of_le_of_lt (Complex.abs_im_le_norm z) hz'⟩

private lemma inverse_interpolate {r C d b e : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hb : 0 < b) (he : 0 < e) (he1 : e < 1)
    (h : d ≤ C*r ∧ b*d ≤ C*r^2) :
    d ≤ r ^ (1+e) * (C * b ^ (-e)) := by
  have h0 := div_pos hr hb
  have hrewrite : r ^ (1+e) * (C * b ^ (-e)) = C*r * (r/b) ^ e := by
    rw [Real.div_rpow hr.le hb.le, Real.rpow_neg hb.le, Real.rpow_add hr, Real.rpow_one]
    ring
  rw [hrewrite]
  rcases le_total b r with hbr|hrb
  · exact h.1.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_div hb |>.2 hbr) he.le))
  · have hlow : d ≤ C*r * (r/b) := by
      rw [← mul_div_assoc, le_div_iff₀ hb]
      nlinarith [h.2]
    have hle := Real.rpow_le_rpow_of_exponent_ge h0
      ((div_le_one hb).2 hrb) he1.le
    rw [Real.rpow_one] at hle
    exact hlow.trans (mul_le_mul_of_nonneg_left hle (by positivity))

private lemma inverse_small_measure {ι : Type} [Fintype ι]
    {D : Set ℂ} {Y : (ι → ℝ) → ℂ → ℂ} (hD : IsCompact D) (hreg : Regular D Y)
    {C : ℝ} (hC : 0 < C)
    (hs : ∀ z ∈ D, ∀ r : ℝ, 0 < r → r ≤ 1 →
      let d := volume.real {x : ι → ℝ | x ∈ cube ι ∧ ‖Y x z‖ ≤ r}
      d ≤ C*r ∧ |z.im| * d ≤ C*r^2)
    {e r : ℝ} (he : 0 < e) (he1 : e < 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    ((volume.restrict (cube ι)).prod (volume.restrict D))
        {p : (ι → ℝ) × ℂ | ‖Y p.1 p.2‖ ≤ r} ≤
    ENNReal.ofReal (r ^ (1+e)) *
      ∫⁻ z in D, ENNReal.ofReal (C * |z.im| ^ (-e)) := by
  let A := {p : (ι → ℝ) × ℂ | p ∈ cube ι ×ˢ D ∧ ‖Y p.1 p.2‖ ≤ r}
  have hcube : IsClosed (cube ι) := isClosed_Icc
  have hA : MeasurableSet A := by
    apply IsClosed.measurableSet
    exact (hcube.prod hD.isClosed).isClosed_le
      (hreg.1.norm.mono (prod_mono (subset_univ _) (Subset.refl _))) continuousOn_const
  let μ := (volume.restrict (cube ι)).prod (volume.restrict D)
  have hsub : μ {p : (ι → ℝ) × ℂ | ‖Y p.1 p.2‖ ≤ r} = μ A := by
    rw [show μ = _ from Measure.prod_restrict (μ := volume) (ν := volume) (cube ι) D,
      Measure.restrict_apply' (hcube.measurableSet.prod hD.measurableSet),
      Measure.restrict_apply' (hcube.measurableSet.prod hD.measurableSet)]
    congr 1
    ext p
    simp [A, and_comm, and_left_comm]
  refine hsub.le.trans ?_
  unfold μ
  rw [Measure.prod_apply_symm hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hD.measurableSet, ae_restrict_of_ae inverse_ae_im] with z hz hz0
  let E := {x : ι → ℝ | x ∈ cube ι ∧ ‖Y x z‖ ≤ r}
  have hlt : volume E < ∞ := lt_of_le_of_lt (measure_mono
    (show E ⊆ cube ι from fun _ hx => hx.1)) (isCompact_Icc.measure_lt_top)
  have hE : volume.restrict (cube ι) ((fun x => (x,z)) ⁻¹' A) = volume E := by
    rw [Measure.restrict_apply' hcube.measurableSet]
    congr 1
    ext x
    simp [A, hz, E, and_left_comm, and_comm]
  rw [hE, ← ENNReal.ofReal_mul (by positivity)]
  have hd := inverse_interpolate hr hC (abs_pos.mpr hz0) he he1 (hs z hz r hr hr1)
  exact (ENNReal.ofReal_toReal hlt.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hd)

private lemma inverse_layer {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Ω → ℝ) (hn : ∀ x, 0 ≤ F x) (hm : AEMeasurable F μ)
    {e δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) (he : 1 < e + δ)
    {C : ℝ≥0∞} (hC : C < ∞)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {x | F x ≤ r} ≤ ENNReal.ofReal (r ^ (1+e)) * C) :
    Integrable (fun x => F x ^ (δ-2)) μ := by
  have hn' : 0 ≤ᵐ[μ] (fun x => F x ^ (δ-2)) :=
    Eventually.of_forall (fun x => Real.rpow_nonneg (hn x) _)
  refine ⟨(hm.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn').2 ?_⟩
  have hinv (x : Ω) : F x ^ (δ-2) = (F x)⁻¹ ^ (2-δ) := by
    rw [Real.inv_rpow (hn x), ← Real.rpow_neg (hn x)]
    congr 1
    ring
  simp only [hinv]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ
    (Eventually.of_forall (fun x => inv_nonneg.mpr (hn x))) hm.inv (by linarith : 0 < 2-δ)]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_,?_⟩)
  · refine lt_of_le_of_lt (b := ∫⁻ _ in Ioc (0:ℝ) 1, μ univ) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      have hpow : t ^ (2-δ-1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ht'.1 ht'.2
          (show (0:ℝ) ≤ 2-δ-1 by linarith)
      have hp : ENNReal.ofReal (t ^ (2-δ-1)) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal hpow
      exact (mul_le_mul' (measure_mono (subset_univ _)) hp).trans (mul_one _).le
    · rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  · refine lt_of_le_of_lt
      (b := ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (t ^ (- (e+δ))) * C) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have ht1 : 1 < t := ht'
      have ht0 : 0 < t := by linarith
      have hs : {x | t ≤ (F x)⁻¹} ⊆ {x | F x ≤ t⁻¹} := by
        intro x hx
        change t ≤ (F x)⁻¹ at hx
        rcases (hn x).eq_or_lt with hx0|hx0
        · exact hx0.symm.le.trans (inv_nonneg.mpr ht0.le)
        · exact (le_inv_comm₀ ht0 hx0).mp hx
      have hb := (measure_mono (μ := μ) hs).trans
        (ht _ (inv_pos.mpr ht0) (inv_le_one_of_one_le₀ ht1.le))
      refine (mul_le_mul' hb le_rfl).trans ?_
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow ht0.le,
        ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0,
        show -(1+e)+(2-δ-1) = -(e+δ) by ring]
    · rw [lintegral_mul_const' _ _ hC.ne]
      apply ENNReal.mul_lt_top _ hC
      exact Integrable.lintegral_lt_top (integrableOn_Ioi_rpow_of_lt
        (by linarith : -(e+δ) < -1) zero_lt_one)

theorem inverse {ι : Type} [Fintype ι] (D : Set ℂ) (Y : (ι → ℝ) → ℂ → ℂ)
    (hD : IsCompact D) (hreg : Regular D Y) (hsmall : Small D Y)
    {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    Integrable (fun p : (ι → ℝ) × ℂ => ‖Y p.1 p.2‖^(δ-2))
      ((volume.restrict (cube ι)).prod (volume.restrict D)) := by
  obtain ⟨C, hC, hs⟩ := hsmall
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (cube ι)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have he : 1 - δ/2 < 1 := by linarith
  have hf := ((inverse_im_integrable hD he).const_mul C).lintegral_lt_top
  refine inverse_layer (fun p : (ι → ℝ) × ℂ => ‖Y p.1 p.2‖) (fun _ => norm_nonneg _)
    ?_ hd h1 (by linarith : 1 < (1-δ/2)+δ) hf ?_
  · rw [Measure.prod_restrict]
    exact (hreg.1.norm.mono (prod_mono (subset_univ _) (Subset.refl _))).aemeasurable
      (isClosed_Icc.measurableSet.prod hD.measurableSet)
  · exact fun _ hr hr1 => inverse_small_measure hD hreg hC hs (by linarith) he hr hr1

end Mesh12
