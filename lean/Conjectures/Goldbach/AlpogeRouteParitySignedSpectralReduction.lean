import Mathlib

/-!
# Reduction of the parity kernel to a single spectral line

The reciprocal sine on a vertical line has real part with an explicit
arctangent primitive and odd imaginary part, so its integral equals one.
A measure preserving shear and Fubini then give the reduction.
-/

namespace AlpogeSignedSpectral

open MeasureTheory Filter Topology

lemma sin_line (σ u : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)) =
      ((Real.sin (Real.pi * σ) * Real.cosh (Real.pi * u) : ℝ) : ℂ) +
        ((Real.cos (Real.pi * σ) * Real.sinh (Real.pi * u) : ℝ) : ℂ) * Complex.I := by
  have e : (Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I) =
      ((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.sin_add_mul_I]
  push_cast
  ring

lemma normSq_line (σ u : ℝ) :
    Complex.normSq (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))) =
      Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2 := by
  rw [sin_line, Complex.normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * σ)
  have h2 := Real.cosh_sq (Real.pi * u)
  linear_combination (Real.sin (Real.pi * σ)) ^ 2 * h2 + (Real.sinh (Real.pi * u)) ^ 2 * h1

lemma re_aux (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

lemma im_aux (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

lemma c_re (σ u : ℝ) :
    ((Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹).re =
      Real.sin (Real.pi * σ) * Real.cosh (Real.pi * u) /
        (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2) := by
  rw [Complex.inv_re, normSq_line, sin_line, re_aux]

lemma c_im (σ u : ℝ) :
    ((Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹).im =
      -(Real.cos (Real.pi * σ) * Real.sinh (Real.pi * u)) /
        (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2) := by
  rw [Complex.inv_im, normSq_line, sin_line, im_aux]

lemma c_norm_le (σ u : ℝ) (hA : 0 < Real.sin (Real.pi * σ)) :
    ‖(Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹‖ ≤
      Real.cosh (Real.pi * u) /
        (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)) :=
    ⟨_, rfl⟩
  have hN : ‖w‖ ^ 2 = Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2 := by
    rw [Complex.sq_norm, hw, normSq_line]
  have hNpos : 0 < Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2 := by positivity
  have hwpos : 0 < ‖w‖ := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h] at hN
      nlinarith
    · exact h
  have hcp := Real.cosh_pos (Real.pi * u)
  have hle : ‖w‖ ≤ Real.cosh (Real.pi * u) := by
    have hc := Real.cosh_sq (Real.pi * u)
    have hs : Real.sin (Real.pi * σ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    refine (sq_le_sq₀ (norm_nonneg w) hcp.le).mp ?_
    rw [hN, hc]
    linarith
  rw [← hw, norm_inv, ← hN, le_div_iff₀ (by positivity)]
  have e : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by
    field_simp
  rw [e]
  exact hle

lemma hasDeriv_G (A : ℝ) (hA : 0 < A) (u : ℝ) :
    HasDerivAt (fun x : ℝ => Real.arctan (Real.sinh (Real.pi * x) / A) / Real.pi)
      (A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have h2 := ((h1.sinh).div_const A).arctan.div_const Real.pi
  convert h2 using 1
  have hpi := Real.pi_pos
  have hN : 0 < A ^ 2 + Real.sinh (Real.pi * u) ^ 2 := by positivity
  have hN' : 0 < 1 + (Real.sinh (Real.pi * u) / A) ^ 2 := by positivity
  field_simp

lemma sinh_pi_atTop : Tendsto (fun x : ℝ => Real.sinh (Real.pi * x)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => Real.pi * x) atTop atTop :=
    tendsto_id.const_mul_atTop Real.pi_pos
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact Real.self_le_sinh_iff.mpr (mul_nonneg Real.pi_pos.le hx)

lemma sinh_pi_atBot : Tendsto (fun x : ℝ => Real.sinh (Real.pi * x)) atBot atBot := by
  have h : Tendsto (fun x : ℝ => Real.pi * x) atBot atBot :=
    tendsto_id.const_mul_atBot Real.pi_pos
  refine tendsto_atBot_mono' atBot ?_ h
  filter_upwards [eventually_le_atBot 0] with x hx
  exact Real.sinh_le_self_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx)

lemma G_atTop (A : ℝ) (hA : 0 < A) :
    Tendsto (fun x : ℝ => Real.arctan (Real.sinh (Real.pi * x) / A) / Real.pi) atTop
      (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ => Real.sinh (Real.pi * x) / A) atTop atTop :=
    sinh_pi_atTop.atTop_div_const hA
  have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).div_const
    Real.pi
  have e : Real.pi / 2 / Real.pi = 1 / 2 := by
    have := Real.pi_pos
    field_simp
  rw [e] at h2
  exact h2

lemma G_atBot (A : ℝ) (hA : 0 < A) :
    Tendsto (fun x : ℝ => Real.arctan (Real.sinh (Real.pi * x) / A) / Real.pi) atBot
      (𝓝 (-(1 / 2))) := by
  have h1 : Tendsto (fun x : ℝ => Real.sinh (Real.pi * x) / A) atBot atBot :=
    sinh_pi_atBot.atBot_div_const hA
  have h2 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).div_const
    Real.pi
  have e : -(Real.pi / 2) / Real.pi = -(1 / 2) := by
    have := Real.pi_pos
    field_simp
  rw [e] at h2
  exact h2

lemma r_integrable (A : ℝ) (hA : 0 < A) :
    Integrable (fun u : ℝ =>
      A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2)) := by
  have hpos : ∀ u : ℝ,
      0 ≤ A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2) := by
    intro u
    have := Real.cosh_pos (Real.pi * u)
    positivity
  have h0 : IntegrableOn (fun u : ℝ =>
      A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2)) (Set.Ioi (-1)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDeriv_G A hA x) (fun x _ => hpos x)
      (G_atTop A hA)
  have h1 : IntegrableOn (fun u : ℝ =>
      A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2)) (Set.Ici 0) :=
    h0.mono_set (fun x hx => by
      have hx' : (0 : ℝ) ≤ x := hx
      show (-1 : ℝ) < x
      linarith)
  have hcomp : (fun u : ℝ =>
      A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2)) ∘ Neg.neg =
      fun u : ℝ => A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2) := by
    funext u
    simp [Real.cosh_neg, Real.sinh_neg]
  have h2 : IntegrableOn (fun u : ℝ =>
      A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2)) (Set.Iic 0) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici 0)
      (f := fun u : ℝ =>
        A * Real.cosh (Real.pi * u) / (A ^ 2 + Real.sinh (Real.pi * u) ^ 2))).mpr h1
    rw [hcomp] at h
    simpa using h
  have h3 := h2.union (h1.mono_set Set.Ioi_subset_Ici_self)
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at h3

lemma sin_pos_line (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) : 0 < Real.sin (Real.pi * σ) := by
  have hpi := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

lemma c_integrable (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    Integrable (fun u : ℝ =>
      (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹) := by
  have hA := sin_pos_line σ h0 h1
  have hr := (r_integrable _ hA).div_const (Real.sin (Real.pi * σ))
  refine Integrable.mono' hr ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹)).aestronglyMeasurable
  · have h := c_norm_le σ u hA
    have e : Real.sin (Real.pi * σ) * Real.cosh (Real.pi * u) /
        (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2) / Real.sin (Real.pi * σ) =
        Real.cosh (Real.pi * u) /
        (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2) := by
      field_simp
    rw [e]
    exact h

lemma c_integral (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    ∫ u : ℝ, (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹ = 1 := by
  have hA := sin_pos_line σ h0 h1
  have hc := c_integrable σ h0 h1
  have hre : (∫ u : ℝ,
      (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹).re = 1 := by
    have hcomm := Complex.reCLM.integral_comp_comm hc
    rw [← Complex.reCLM_apply, ← hcomm]
    simp only [Complex.reCLM_apply, c_re]
    have h := integral_of_hasDerivAt_of_tendsto (fun x => hasDeriv_G _ hA x)
      (r_integrable _ hA) (G_atBot _ hA) (G_atTop _ hA)
    rw [h]
    norm_num
  have him : (∫ u : ℝ,
      (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))⁻¹).im = 0 := by
    have hcomm := Complex.imCLM.integral_comp_comm hc
    rw [← Complex.imCLM_apply, ← hcomm]
    simp only [Complex.imCLM_apply, c_im]
    have hodd := integral_neg_eq_self (fun u : ℝ =>
      -(Real.cos (Real.pi * σ) * Real.sinh (Real.pi * u)) /
        (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2)) volume
    have e : (fun u : ℝ =>
        -(Real.cos (Real.pi * σ) * Real.sinh (Real.pi * -u)) /
          (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * -u) ^ 2)) =
        fun u : ℝ => -(-(Real.cos (Real.pi * σ) * Real.sinh (Real.pi * u)) /
          (Real.sin (Real.pi * σ) ^ 2 + Real.sinh (Real.pi * u) ^ 2)) := by
      funext u
      rw [mul_neg, Real.sinh_neg]
      ring
    rw [e, integral_neg] at hodd
    linarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

end AlpogeSignedSpectral

open MeasureTheory in
theorem Conjectures.Goldbach.AlpogeRouteParitySignedSpectralReduction : (∀ (σ : ℝ) (g : ℝ → ℂ), 0 < σ → σ < 1 → MeasureTheory.Integrable g →
  let c : ℝ → ℂ := fun u =>
    (Complex.sin ((Real.pi : ℂ)*((σ : ℂ)+(u : ℂ)*Complex.I)))⁻¹
  let F : ℝ × ℝ → ℂ := fun p => (c p.1 + c p.2) * g (p.1 + p.2)
  MeasureTheory.Integrable F ∧
    (∫ p : ℝ × ℝ, F p) = 2 * (∫ y : ℝ, g y)) := by
  intro σ g h0 h1 hg c F
  have hc : Integrable c := AlpogeSignedSpectral.c_integrable σ h0 h1
  have hci : ∫ u, c u = 1 := AlpogeSignedSpectral.c_integral σ h0 h1
  have hH : Integrable (fun p : ℝ × ℝ => c p.1 * g p.2) (volume.prod volume) :=
    hc.mul_prod hg
  have hHi : ∫ p : ℝ × ℝ, c p.1 * g p.2 ∂(volume.prod volume) = ∫ y, g y := by
    rw [integral_prod_mul, hci, one_mul]
  have hmp : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.1 + z.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    measurePreserving_prod_add volume volume
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) :=
    (Homeomorph.shearAddRight ℝ).measurableEmbedding
  have hT1 : Integrable (fun p : ℝ × ℝ => c p.1 * g (p.1 + p.2)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hH
  have hT1i : ∫ p : ℝ × ℝ, c p.1 * g (p.1 + p.2) ∂(volume.prod volume) = ∫ y, g y := by
    rw [← hHi]
    exact hmp.integral_comp hemb (fun p : ℝ × ℝ => c p.1 * g p.2)
  have hT2 : Integrable (fun p : ℝ × ℝ => c p.2 * g (p.1 + p.2)) (volume.prod volume) := by
    refine hT1.swap.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [add_comm]
  have hT2i : ∫ p : ℝ × ℝ, c p.2 * g (p.1 + p.2) ∂(volume.prod volume) = ∫ y, g y := by
    rw [← hT1i, ← integral_prod_swap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [add_comm]
  have hF : F = fun p : ℝ × ℝ => c p.1 * g (p.1 + p.2) + c p.2 * g (p.1 + p.2) := by
    funext p
    simp only [F]
    ring
  rw [hF]
  refine ⟨hT1.add hT2, ?_⟩
  rw [Measure.volume_eq_prod, integral_add hT1 hT2, hT1i, hT2i]
  ring
