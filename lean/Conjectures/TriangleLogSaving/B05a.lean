import Mathlib

open MeasureTheory Set Complex Filter Topology

private noncomputable def coeff (s : ℂ) (x : ℝ) := Complex.exp ((-s-1)*(Real.log x:ℂ))

private lemma compactAnalytic (B : ℝ) (D : ℝ → ℝ)
    (hb : 2 ≤ B) (hi : IntervalIntegrable D volume 2 B) :
    Differentiable ℂ (fun s => ∫ x in (2:ℝ)..B, (D x:ℂ)*coeff s x) := by
  let μ := volume.restrict (Ioc (2:ℝ) B)
  let W := uIcc (2:ℝ) B
  have hD : Integrable D μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi
  have he : IntervalIntegrable (fun x => (D x:ℂ)) volume 2 B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hD.ofReal
  have hl : ContinuousOn Real.log W := by
    unfold W
    rw [uIcc_of_le hb]
    exact continuousOn_id.log (fun x hx => by change x ≠ 0; linarith [hx.1])
  let h := fun (s : ℂ) (x : ℝ) => coeff s x * (-1 * (Real.log x:ℂ))
  let g := fun (s : ℂ) (x : ℝ) => (D x:ℂ) * coeff s x
  let g' := fun (s : ℂ) (x : ℝ) => (D x:ℂ) * h s x
  have cg (s : ℂ) : ContinuousOn (coeff s) W :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hl)).cexp
  have ig (s : ℂ) : Integrable (g s) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (he.mul_continuousOn (cg s))
  have ig' (s : ℂ) : Integrable (g' s) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (he.mul_continuousOn
      ((cg s).mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hl))))
  intro s
  have hc : ContinuousOn (Function.uncurry h) (Metric.closedBall s 1 ×ˢ W) := by
    have hj : ContinuousOn (fun p : ℂ × ℝ => Real.log p.2) (Metric.closedBall s 1 ×ˢ W) :=
      hl.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hj' := Complex.continuous_ofReal.comp_continuousOn hj
    exact ((((continuous_fst.neg.sub continuous_const).continuousOn).mul hj').cexp).mul
      (continuousOn_const.mul hj')
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s 1).prod isCompact_uIcc).exists_bound_of_continuousOn hc
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := g) (F' := g')
    (Metric.closedBall_mem_nhds s one_pos)
    (Eventually.of_forall (fun z => (ig z).aestronglyMeasurable))
    (ig s) (ig' s).aestronglyMeasurable (bound := fun x => ‖D x‖ * C)
  have hf : ∀ᵐ x ∂μ, ∀ z ∈ Metric.closedBall s 1, ‖g' z x‖ ≤ ‖D x‖ * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro z hz
    unfold g'
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hC (z,x) ⟨hz, uIoc_subset_uIcc (by
      rw [uIoc_of_le hb]; exact hx)⟩) (norm_nonneg _)
  have hd := ht hf (hD.norm.mul_const C) (Eventually.of_forall fun x z _ => by
    simpa [g, g', h, coeff] using (((((hasDerivAt_id' z).neg.sub_const 1).mul_const
      (Real.log x:ℂ)).cexp).const_mul (D x:ℂ)))
  simp_rw [intervalIntegral.integral_of_le hb]
  exact hd.2.differentiableAt

theorem Conjectures.TriangleLogSaving.B05a : (∀ (B : ℝ) (D : ℝ → ℝ),
  2 ≤ B →
  IntervalIntegrable D MeasureTheory.volume 2 B →
  let G : ℂ → ℂ := fun s =>
    s * ∫ x in (2 : ℝ)..B, (D x : ℂ) * Complex.exp ((-s - 1) * (Real.log x : ℂ))
  Differentiable ℂ G ∧
  Differentiable ℂ (fun s : ℂ => Complex.exp (G s)) ∧
  (∀ s : ℂ, Complex.exp (G s) ≠ 0) ∧
  (∀ s : ℂ,
    ‖G s‖ ≤ ‖s‖ * (∫ x in (2 : ℝ)..B, |D x|) *
      max (Real.rpow 2 (-s.re - 1)) (Real.rpow B (-s.re - 1)))) := by
  intro B D hb hi G
  have hg : Differentiable ℂ G := differentiable_id.mul (compactAnalytic B D hb hi)
  refine ⟨hg, hg.cexp, fun _ => Complex.exp_ne_zero _, ?_⟩
  intro s
  let q := -s.re-1
  let M := max ((2:ℝ)^q) (B^q)
  have hD : IntervalIntegrable (fun x => (D x:ℂ)) volume 2 B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi).ofReal
  have hl : ContinuousOn Real.log (uIcc 2 B) := by
    rw [uIcc_of_le hb]
    exact continuousOn_id.log (fun x hx => by change x ≠ 0; linarith [hx.1])
  have hc : ContinuousOn (coeff s) (uIcc 2 B) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hl)).cexp
  unfold G
  rw [norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (intervalIntegral.norm_integral_le_integral_norm hb).trans
  change _ ≤ (∫ x in (2:ℝ)..B, |D x|) * M
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on hb (hD.mul_continuousOn hc).norm (hi.abs.mul_const M)
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  change ‖(D x:ℂ) * Complex.exp ((-s-1)*(Real.log x:ℂ))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.re_mul_ofReal, sub_re, neg_re, one_re, mul_comm _ (Real.log x),
    ← Real.rpow_def_of_pos hx']
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total 0 q with h|h
  · exact le_max_of_le_right (Real.rpow_le_rpow hx'.le hx.2 h)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 h)
