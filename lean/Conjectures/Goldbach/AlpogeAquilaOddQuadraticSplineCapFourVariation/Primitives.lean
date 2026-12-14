import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FiniteRank

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def boundedField (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ ∃ C : ℝ, ∀ x, |h x| ≤ C

def energy (R : ℝ) (h : ℝ → ℝ) :=
  ∫ x in Ioo 0 R, (h x)^2

theorem boundedField.step {h : ℝ → ℝ} (hh : boundedField h) (a : ℝ) :
    boundedField (stepDiff a h) := by
  obtain ⟨hm, C, hC⟩ := hh
  refine ⟨hm.sub (hm.comp (measurable_id.add measurable_const)), 2*C, fun x ↦ ?_⟩
  exact (abs_sub _ _).trans (by linarith [hC x, hC (x+a)])

theorem boundedField.integrable {h : ℝ → ℝ} (hh : boundedField h)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable h μ := by
  rcases hh with ⟨hm, C, hC⟩
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

theorem boundedField.squared {h : ℝ → ℝ} (hh : boundedField h) :
    boundedField (fun x ↦ h x ^ 2) := by
  obtain ⟨hm, C, hC⟩ := hh
  refine ⟨hm.pow_const 2, C^2, fun x ↦ ?_⟩
  dsimp only
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (h x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x) _

theorem energy_nonneg (R : ℝ) (h : ℝ → ℝ) : 0 ≤ energy R h :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

def upperTriangle : Set (ℝ × ℝ) := {p | p.1 < p.2}

theorem upperTriangle_measurable : MeasurableSet upperTriangle :=
  measurableSet_lt measurable_fst measurable_snd

theorem triangle_square {h : ℝ → ℝ} (hh : boundedField h) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (∫ p in upperTriangle, (h p.1 - h p.2)^2 ∂μ.prod μ) =
      μ.real univ * (∫ x, (h x)^2 ∂μ) - (∫ x, h x ∂μ)^2 := by
  let F := fun p : ℝ × ℝ ↦ (h p.1 - h p.2)^2
  let A := upperTriangle.indicator F
  have hsq := hh.squared.integrable μ
  have h₁ : Integrable (fun p : ℝ × ℝ ↦ (h p.1)^2) (μ.prod μ) := hsq.comp_fst μ
  have h₂ : Integrable (fun p : ℝ × ℝ ↦ (h p.2)^2) (μ.prod μ) := hsq.comp_snd μ
  have h₃ : Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.2) (μ.prod μ) :=
    (hh.integrable μ).mul_prod (hh.integrable μ)
  have hF : F = fun p ↦ (h p.1)^2 + (h p.2)^2 - 2*(h p.1*h p.2) := by
    funext p
    dsimp [F]
    ring
  have hFi : Integrable F (μ.prod μ) := by
    rw [hF]
    exact (h₁.add h₂).sub (h₃.const_mul _)
  have hAi : Integrable A (μ.prod μ) := hFi.indicator upperTriangle_measurable
  have hmp : MeasurePreserving ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hfull : F = fun p ↦ A p + A p.swap := by
    funext p
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [A, upperTriangle, hlt, hlt.not_gt]
    · simp [A, upperTriangle, F, heq]
    · simp [A, upperTriangle, hgt, hgt.not_gt, F]
      ring
  have hi : ∫ p, F p ∂μ.prod μ = 2 * ∫ p, A p ∂μ.prod μ := by
    conv_lhs => rw [hfull]
    have hBi : Integrable (fun p : ℝ × ℝ ↦ A p.swap) (μ.prod μ) := hmp.integrable_comp_of_integrable hAi
    rw [integral_add hAi hBi]
    change _ + (∫ p, A ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) p) ∂μ.prod μ) = _
    rw [hmp.integral_comp' A]
    ring
  have hv : ∫ p, F p ∂μ.prod μ = 2 * (μ.real univ * (∫ x, (h x)^2 ∂μ) -
      (∫ x, h x ∂μ)^2) := by
    rw [hF]
    have ha : Integrable (fun p : ℝ × ℝ ↦ (h p.1)^2+(h p.2)^2) (μ.prod μ) := h₁.add h₂
    have hb : Integrable (fun p : ℝ × ℝ ↦ 2*(h p.1*h p.2)) (μ.prod μ) := h₃.const_mul 2
    rw [integral_sub ha hb, integral_add h₁ h₂,
      integral_const_mul, integral_prod_mul, integral_fun_fst (fun x ↦ (h x)^2),
      integral_fun_snd (fun x ↦ (h x)^2)]
    simp only [smul_eq_mul]
    ring
  change (∫ p in upperTriangle, F p ∂μ.prod μ) = _
  rw [← integral_indicator upperTriangle_measurable]
  change (∫ p, A p ∂μ.prod μ) = _
  linarith

theorem shifted_energy_integral {h : ℝ → ℝ} (hh : boundedField h) {R : ℝ} (hR : 0 < R) :
    (∫ a in Ioo 0 R, energy (R-a) (stepDiff a h)) =
      R * energy R h - (∫ x in Ioo 0 R, h x)^2 := by
  let s := Ioo 0 R
  let μ : Measure ℝ := volume.restrict s
  have hs : MeasurableSet s := measurableSet_Ioo
  have hfi : IsFiniteMeasure μ := by dsimp [μ,s]; infer_instance
  let F := fun p : ℝ × ℝ ↦ (h p.1 - h p.2)^2
  let A := ((s ×ˢ s) ∩ upperTriangle).indicator F
  let e := ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).trans (MeasurableEquiv.shearAddRight ℝ)
  have he : MeasurePreserving e volume volume := measurePreserving_prod_add_swap volume volume
  have heq (p : ℝ × ℝ) : e p = (p.2, p.2 + p.1) := rfl
  have hFm : Measurable F := (hh.1.comp measurable_fst |>.sub (hh.1.comp measurable_snd)).pow_const 2
  have hAm : Measurable A := hFm.indicator ((hs.prod hs).inter upperTriangle_measurable)
  have hAi : Integrable A := by
    apply (integrable_indicator_iff ((hs.prod hs).inter upperTriangle_measurable)).mpr
    apply IntegrableOn.mono_set (t := s ×ˢ s) _ Set.inter_subset_left
    change Integrable F ((volume.prod volume).restrict (s ×ˢ s))
    rw [← Measure.prod_restrict]
    change Integrable F (μ.prod μ)
    rcases hh.2 with ⟨C,hC⟩
    refine (integrable_const ((2*C)^2)).mono' hFm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    change ‖(h p.1-h p.2)^2‖ ≤ (2*C)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (h p.1-h p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hC p.1,hC p.2])) _
  have hpoint (a x : ℝ) :
      A (e (a,x)) = s.indicator (fun a ↦ (Ioo 0 (R-a)).indicator
        (fun x ↦ ((stepDiff a h) x)^2) x) a := by
    rw [heq]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha]
      by_cases hx : x ∈ Ioo 0 (R-a)
      · have hu : (x,x+a) ∈ (s ×ˢ s) ∩ upperTriangle :=
          ⟨⟨⟨hx.1, by linarith [hx.2, ha.1]⟩, ⟨by linarith [hx.1,ha.1], by linarith [hx.2]⟩⟩,
           by change x < x+a; linarith [ha.1]⟩
        simp [A, F, hu, hx, stepDiff]
      · have hu : (x,x+a) ∉ (s ×ˢ s) ∩ upperTriangle :=
          fun H ↦ hx ⟨H.1.1.1, by linarith [H.1.2.2]⟩
        simp [A, hu, hx]
    · have hu : (x,x+a) ∉ (s ×ˢ s) ∩ upperTriangle := by
        intro H
        have hl : x < x+a := H.2
        exact ha ⟨by linarith, by linarith [H.1.1.1, H.1.2.2]⟩
      simp [A, hu, ha]
  have hi : ∫ p : ℝ × ℝ, A (e p) = ∫ a in s, energy (R-a) (stepDiff a h) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod (fun p : ℝ × ℝ ↦ A (e p)) (he.integrable_comp_of_integrable hAi), ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with a
    simp only [hpoint]
    by_cases ha : a ∈ s
    · simp [ha, energy, integral_indicator measurableSet_Ioo]
    · simp [ha]
  rw [he.integral_comp' A] at hi
  rw [← hi, show (∫ p : ℝ × ℝ, A p) = ∫ p in upperTriangle, F p ∂μ.prod μ by
    simp only [A, integral_indicator ((hs.prod hs).inter upperTriangle_measurable)]
    change _ = ∫ p in upperTriangle, F p ∂(volume.restrict s).prod (volume.restrict s)
    rw [Measure.prod_restrict, Measure.restrict_restrict upperTriangle_measurable, Set.inter_comm]
    rfl]
  rw [triangle_square hh μ]
  simp [μ, s, energy, Measure.real, Real.volume_Ioo, hR.le]

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem boundedField.absField {h : ℝ → ℝ} (hh : boundedField h) :
    boundedField (fun x ↦ |h x|) :=
  ⟨hh.1.abs, hh.2.imp (fun C hC x ↦ by simpa using hC x)⟩

theorem boundedField.interval {h : ℝ → ℝ} (hh : boundedField h) (a b : ℝ) :
    IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff]
  exact hh.integrable (volume.restrict (Ioc (min a b) (max a b)))

theorem cauchy_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hmf : Measurable f) (hmg : Measurable g)
    (hnf : 0 ≤ᵐ[μ] f) (hng : 0 ≤ᵐ[μ] g)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf' := (memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).mpr hf
  have hg' := (memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).mpr hg
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hnf hng
    (h₂.symm ▸ hf') (h₂.symm ▸ hg')
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two] using hc

theorem abs_integral_le_energy {h : ℝ → ℝ} (hh : boundedField h) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Ioo 0 R, |h x|) ≤ Real.sqrt R * Real.sqrt (energy R h) := by
  let μ := volume.restrict (Ioo 0 R)
  have h₁ : Integrable (fun _ : ℝ ↦ (1 : ℝ)^2) μ := integrable_const _
  have h₂ : Integrable (fun x ↦ |h x|^2) μ := hh.absField.squared.integrable _
  have hc := cauchy_sqrt (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ |h x|)
    measurable_const hh.1.abs (ae_of_all _ (fun _ ↦ zero_le_one)) (ae_of_all _ (fun _ ↦ abs_nonneg _)) h₁ h₂
  simpa [μ, energy, Measure.real, Real.volume_Ioo, hR] using hc

structure primitivePair (f p h : ℝ → ℝ) : Prop where
  fieldBound : boundedField h
  slope : ∀ x, HasDerivAt f (p x) x
  slope_sub : ∀ x y, p y - p x = ∫ t in x..y, h t

theorem primitivePair.continuous {f p h : ℝ → ℝ} (hp : primitivePair f p h) :
    Continuous f :=
  continuous_iff_continuousAt.mpr (fun x ↦ (hp.slope x).continuousAt)

theorem primitivePair.step {f p h : ℝ → ℝ} (hp : primitivePair f p h) (a : ℝ) :
    primitivePair (stepDiff a f) (stepDiff a p) (stepDiff a h) := by
  refine ⟨hp.fieldBound.step a, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (hp.slope x).sub ((hp.slope (x+a)).comp_add_const x a)
  · have hi : boundedField (fun x ↦ h (x+a)) :=
      ⟨hp.fieldBound.1.comp (measurable_id.add measurable_const),
       hp.fieldBound.2.imp (fun C hC x ↦ hC (x+a))⟩
    unfold stepDiff
    rw [intervalIntegral.integral_sub (hp.fieldBound.interval x y) (hi.interval x y),
      intervalIntegral.integral_comp_add_right, ← hp.slope_sub, ← hp.slope_sub]
    ring

theorem primitivePair.slope_bound {f p h : ℝ → ℝ} (hp : primitivePair f p h)
    {R x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) :
    |p y - p x| ≤ Real.sqrt R * Real.sqrt (energy R h) := by
  rw [hp.slope_sub]
  calc
    _ ≤ ∫ t in x..y, |h t| := intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ t in (0 : ℝ)..R, |h t| := intervalIntegral.integral_mono_interval hx hxy hy
        (ae_of_all _ fun t ↦ abs_nonneg _) (hp.fieldBound.absField.interval 0 R)
    _ = ∫ t in Ioo 0 R, |h t| := by
      rw [intervalIntegral.integral_of_le (hx.trans (hxy.trans hy)), integral_Ioc_eq_integral_Ioo]
    _ ≤ _ := abs_integral_le_energy hp.fieldBound (hx.trans (hxy.trans hy))

theorem primitivePair.rectangle_bound {f p h : ℝ → ℝ} (hp : primitivePair f p h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |f 0 - f a - (f b - f (a+b))| ≤
      Real.sqrt (a+b) * Real.sqrt (energy (a+b) h) * b := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := b) (f := stepDiff a f) (f' := stepDiff a p)
    (C := Real.sqrt (a+b) * Real.sqrt (energy (a+b) h))
    (fun x _ ↦ ((hp.step a).slope x).hasDerivWithinAt) (fun x hx ↦ ?_) b ⟨hb, le_rfl⟩
  · rw [abs_sub_comm]
    simpa [Real.norm_eq_abs, stepDiff, add_comm b a] using h
  · rw [Real.norm_eq_abs, stepDiff, abs_sub_comm]
    exact hp.slope_bound hx.1 (by linarith) (by linarith [hx.2])

theorem primitivePair.rank_two_bound {f p h : ℝ → ℝ} (hp : primitivePair f p h)
    {R : ℝ} (hR : 0 < R) :
    absMass 1 R f ≤ ENNReal.ofReal (Real.sqrt R * Real.sqrt (energy R h)) := by
  let C := Real.sqrt R * Real.sqrt (energy R h)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (a : ℝ) (ha : a ∈ Ioo 0 R) :
      |f 0-f a-(f (R-a)-f R)| ≤ C * min a (R-a) := by
    have hn : 0 ≤ R-a := (sub_pos.mpr ha.2).le
    have hl := hp.rectangle_bound ha.1.le hn
    have hr := hp.rectangle_bound hn ha.1.le
    rw [show a+(R-a)=R by ring] at hl
    rw [sub_add_cancel] at hr
    rcases le_total a (R-a) with hle | hle
    · rw [min_eq_left hle]
      convert hr using 2 <;> ring
    · rwa [min_eq_right hle]
  have hcoord (u : Fin 1 → ℝ) :
      coord R u = Fin.cons (u 0) (fun _ : Fin 1 ↦ R-u 0) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [coord]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      change coord R u (Fin.last 1) = (Fin.cons (u 0) (fun _ : Fin 1 ↦ R-u 0) : Fin 2 → ℝ) (Fin.succ 0)
      simp only [coord, Fin.snoc_last, Fin.cons_succ, Fin.sum_univ_one]
  have hi : ∀ u ∈ simplex 1 R, density R f u ≤ C/R := by
    intro u hu
    have ha : u 0 ∈ Ioo 0 R := ⟨hu.1 0, by simpa using hu.2⟩
    have hb' := hb (u 0) ha
    have h1 : 0 < R-u 0 := sub_pos.mpr ha.2
    simp only [density, hcoord, diff_cons, diff_single, stepDiff, zero_add, Fin.prod_cons,
      Fin.prod_univ_one, Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one]
    rw [sub_add_cancel]
    change |f 0 - f (u 0) - (f (R-u 0)-f R)| / (2 * (u 0 * (R-u 0))) ≤ C/R
    apply (div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos ha.1 h1)) hR).mpr
    calc
      _ ≤ (C * min (u 0) (R-u 0))*R := mul_le_mul_of_nonneg_right hb' hR.le
      _ ≤ _ := by
        rcases le_total (u 0) (R-u 0) with hle | hle
        · rw [min_eq_left hle]
          nlinarith [mul_nonneg (mul_nonneg hC ha.1.le) (sub_nonneg.mpr hle)]
        · rw [min_eq_right hle]
          nlinarith [mul_nonneg (mul_nonneg hC h1.le) (sub_nonneg.mpr hle)]
  rw [absMass_eq_lintegral]
  calc
    _ ≤ ∫⁻ u in simplex 1 R, ENNReal.ofReal (C/R) :=
      setLIntegral_mono' (simplex_measurable _ _) (fun u hu ↦ ENNReal.ofReal_le_ofReal (hi u hu))
    _ = _ := by
      have he : simplex 1 R = Set.univ.pi (fun _ : Fin 1 ↦ Ioo 0 R) := by
        ext u
        simp [simplex, Fin.forall_fin_succ]
      rw [setLIntegral_const, he, volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul (div_nonneg hC hR.le), div_mul_cancel₀ _ hR.ne']

end AquilaSpline

end
end
