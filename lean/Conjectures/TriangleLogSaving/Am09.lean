import Mathlib
open MeasureTheory

namespace BS9

theorem radial (d b : ℕ) (_hd : 0 < d) (hb : 2*d < b) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : (Fin d → ℝ) → ℝ, Continuous P →
    (∀ x, 1 ≤ ‖x‖ → |P x| ≤ D * ‖x‖ ^ (-(b:ℝ)/2)) →
    Integrable P ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ x in {x | R ≤ ‖x‖}, |P x|) ≤ C * R ^ ((d:ℝ)-(b:ℝ)/2) := by
  let E := Fin d → ℝ
  let r := (b:ℝ)/2
  have he : Module.finrank ℝ E = d := by simp [E]
  have hc : (Module.finrank ℝ E:ℝ) < r := by
    rw [he]
    have h : 2*(d:ℝ) < b := by exact_mod_cast hb
    unfold r
    linarith
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hc
  let g := fun x : E => (1+‖x‖)^(-r)
  have hg : Integrable g := integrable_one_add_norm hc
  have hg0 (x : E) : 0 ≤ g x := by unfold g; positivity
  let A := D * (2:ℝ)^r
  have ha : 0 < A := by unfold A; positivity
  have hg' : 0 ≤ ∫ x, g x := integral_nonneg hg0
  refine ⟨A*(∫ x, g x)+1,by positivity,?_⟩
  intro P hP h
  have control (R : ℝ) (hR : 1 ≤ R) (x : E) (hx : R ≤ ‖x‖) :
      |P x| ≤ A*R^(-r)*g (R⁻¹ • x) := by
    have h0 : 0 < R := by linarith
    have hs : 0 < (1/2:ℝ)*R*(1+‖R⁻¹ • x‖) := by positivity
    have hu : (1/2:ℝ)*R*(1+‖R⁻¹ • x‖) ≤ ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0)]
      field_simp
      linarith
    have h' := h x (hR.trans hx)
    rw [neg_div] at h'
    refine h'.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs hu (neg_nonpos.mpr hr.le)) hD.le).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) h0.le,
      one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_inv]
    unfold A g
    ring
  have major (R : ℝ) (hR : 1 ≤ R) :
      Integrable (fun x : E => A*R^(-r)*g (R⁻¹ • x)) :=
    ((integrable_comp_smul_iff volume g (inv_ne_zero (by linarith : R ≠ 0))).mpr hg).const_mul _
  have ht (R : ℝ) (hR : 1 ≤ R) : IntegrableOn P {x | R ≤ ‖x‖} := by
    have hm : MeasurableSet {x : E | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
    refine (major R hR).integrableOn.mono' hP.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs]
    exact control R hR x hx
  constructor
  · have hcomp : IntegrableOn P (Metric.closedBall (0:E) 1) :=
      hP.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    rw [← integrableOn_univ]
    refine (hcomp.union (ht 1 le_rfl)).mono_set fun x _ => ?_
    rcases le_total ‖x‖ 1 with hh | hh
    · exact Or.inl (by simpa [Metric.mem_closedBall] using hh)
    · exact Or.inr hh
  intro R hR
  have hp : 0 < R := by linarith
  let S := {x : E | R ≤ ‖x‖}
  have hm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  calc
    _ ≤ ∫ x in S, A*R^(-r)*g (R⁻¹ • x) :=
      setIntegral_mono_on (ht R hR).integrable.abs (major R hR).integrableOn hm (control R hR)
    _ ≤ ∫ x : E, A*R^(-r)*g (R⁻¹ • x) := setIntegral_le_integral (major R hR)
      (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (hg0 _))
    _ = A*(∫ x, g x)*R^((d:ℝ)-r) := by
      rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume g hp.le,
        he,smul_eq_mul,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hp.le _)

end BS9


open MeasureTheory Real

namespace BS9
noncomputable def phi (r x : ℝ) : ℝ := cos (r*cos x)
noncomputable def J (r : ℝ) : ℝ := ∫ u in Set.Icc (0:ℝ) 1, phi r (2*π*u)

lemma j_cont : Continuous J := by
  exact continuous_parametric_integral_of_continuous
    (f := fun r u => phi r (2*π*u)) (by unfold Function.uncurry phi; fun_prop) isCompact_Icc

lemma j_one (r : ℝ) : |J r| ≤ 1 := by
  unfold J
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => phi r (2*π*u)) (a := 0) (b := 1) (C := 1)
    (by intro x _; rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  simpa using h

lemma fold_circle (r : ℝ) : J r = 2/π * ∫ x in (0:ℝ)..(π/2), phi r x := by
  have hc : Continuous (phi r) := by unfold phi; fun_prop
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (phi r) (2*π)
  rw [show 2*π-π = π by ring, sub_zero] at h1
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) (phi r) π
  rw [show π-π/2 = π/2 by ring, sub_zero] at h2
  have he1 : (fun x => phi r (2*π-x)) = phi r := by
    funext x
    unfold phi
    rw [cos_two_pi_sub]
  have he2 : (fun x => phi r (π-x)) = phi r := by
    funext x
    unfold phi
    rw [cos_pi_sub,mul_neg,cos_neg]
  rw [he1] at h1
  rw [he2] at h2
  unfold J
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (phi r) (show 2*π ≠ 0 by positivity), mul_zero, mul_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
      (hc.intervalIntegrable π (2*π)), ← h1,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π/2))
      (hc.intervalIntegrable (π/2) π), ← h2, smul_eq_mul]
  ring

noncomputable def ant (r c x : ℝ) := (c-sin (r*cos x))/(r*sin x)
noncomputable def rate (r c x : ℝ) := phi r x - (c-sin (r*cos x))*cos x/(r*sin x^2)

lemma aux {r δ : ℝ} (hr : 0 < r) (hp : 0 < δ) (hd : δ ≤ π/2) (c : ℝ) :
    IntervalIntegrable (rate r c) volume δ (π/2) ∧
    (∫ x in δ..(π/2), rate r c x) = ant r c (π/2) - ant r c δ := by
  have hs : ∀ x ∈ Set.uIcc δ (π/2), 0 < sin x := by
    rw [Set.uIcc_of_le hd]
    intro x hx
    exact sin_pos_of_pos_of_lt_pi (hp.trans_le hx.1) (by linarith [hx.2, pi_pos])
  have hint : IntervalIntegrable (rate r c) volume δ (π/2) := by
    apply ContinuousOn.intervalIntegrable
    have h1 : Continuous (phi r) := by unfold phi; fun_prop
    have h2 : Continuous (fun x : ℝ => (c-sin (r*cos x))*cos x) := by fun_prop
    have h3 : Continuous (fun x : ℝ => r*sin x^2) := by fun_prop
    exact h1.continuousOn.sub (h2.continuousOn.div h3.continuousOn
      (fun x hx => mul_ne_zero hr.ne' (pow_ne_zero 2 (hs x hx).ne')))
  refine ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hint⟩
  intro x hx
  have hsx := hs x hx
  have hm := (((hasDerivAt_cos x).const_mul r).sin.const_sub c).div
    ((hasDerivAt_sin x).const_mul r) (mul_ne_zero hr.ne' hsx.ne')
  unfold ant rate phi
  convert hm using 1
  field_simp

lemma far {r δ : ℝ} (hr : 0 < r) (hp : 0 < δ) (hd : δ ≤ π/2) :
    |∫ x in δ..(π/2), phi r x| ≤ 2/(r*sin δ) := by
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hn (x : ℝ) (hx : x ∈ Set.Icc δ (π/2)) := cos_nonneg_of_mem_Icc
    (show x ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos,hx.1],hx.2⟩)
  have hi : IntervalIntegrable (phi r) volume δ (π/2) :=
    Continuous.intervalIntegrable (by unfold phi; fun_prop) _ _
  obtain ⟨hp1, hpi⟩ := aux hr hp hd 1
  obtain ⟨hm1, hmi⟩ := aux hr hp hd (-1)
  have hleft : (∫ x in δ..(π/2), rate r 1 x) ≤ ∫ x in δ..(π/2), phi r x :=
    intervalIntegral.integral_mono_on hd hp1 hi (fun x hx => sub_le_self _
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (sin_le_one _)) (hn x hx)) (by positivity)))
  have hright : (∫ x in δ..(π/2), phi r x) ≤ ∫ x in δ..(π/2), rate r (-1) x :=
    intervalIntegral.integral_mono_on hd hi hm1 (fun x hx => le_sub_iff_add_le.mpr (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (neg_one_le_sin _)) (hn x hx)) (by positivity))))
  rw [hpi] at hleft
  rw [hmi] at hright
  unfold ant at hleft hright
  rw [sin_pi_div_two,cos_pi_div_two,mul_zero,sin_zero] at hleft hright
  apply abs_le.mpr
  constructor
  · apply le_trans _ hleft
    have h := div_le_div_of_nonneg_right (by linarith [neg_one_le_sin (r*cos δ)] :
      1-sin (r*cos δ) ≤ 2) (mul_pos hr hs).le
    linarith [show 0 ≤ (1-0)/(r*1) by positivity]
  · apply le_trans hright
    have h := div_le_div_of_nonneg_right (by linarith [sin_le_one (r*cos δ)] :
      -2 ≤ -1-sin (r*cos δ)) (mul_pos hr hs).le
    rw [neg_div] at h
    linarith [show (-1-0)/(r*1) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)]
end BS9

namespace BS9
lemma decay {r : ℝ} (hr : 0 < r) : |J r| ≤ 5/√r := by
  rcases le_total r 1 with h|h
  · refine (j_one r).trans ((le_div_iff₀ (sqrt_pos.mpr hr)).mpr ?_)
    have hh := sqrt_le_sqrt h
    rw [sqrt_one] at hh
    linarith
  let δ := 1/√r
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := (div_le_one (sqrt_pos.mpr hr)).mpr (one_le_sqrt.mpr h)
  have hpi : δ ≤ π/2 := by linarith [pi_gt_three]
  have hs := sin_pos_of_pos_of_lt_pi hd (by linarith [pi_pos])
  have hlo : δ/2 ≤ sin δ := by
    have hh : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hh hd.le]) (mul_le_sin hd.le hpi)
  have hid : δ*r*δ = 1 := by
    unfold δ
    field_simp
    rw [sq_sqrt hr.le]
  have hf := far hr hd hpi
  have hfar : |∫ x in δ..(π/2), phi r x| ≤ 4*δ := by
    refine hf.trans ((div_le_iff₀ (mul_pos hr hs)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hlo (mul_pos hd hr).le, hid]
  have hnear : |∫ x in (0:ℝ)..δ, phi r x| ≤ δ := by
    rw [← Real.norm_eq_abs]
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := phi r) (a := 0) (b := δ) (C := 1)
      (by intro x _; rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
    simpa [abs_of_pos hd] using h0
  have hc : Continuous (phi r) := by unfold phi; fun_prop
  rw [fold_circle, abs_mul, abs_of_pos (show 0 < 2/π by positivity),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 δ)
      (hc.intervalIntegrable δ (π/2))]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by
    exact (div_le_one pi_pos).mpr (by linarith [pi_gt_three]))).trans ?_
  refine (abs_add_le _ _).trans ?_
  rw [show 5/√r = 5*δ by unfold δ; ring]
  linarith only [hnear,hfar]
end BS9

open BS9
theorem Conjectures.TriangleLogSaving.Am09 : (open MeasureTheory in
open scoped Classical in
let J := fun r : ℝ => ∫ u in Set.Icc (0:ℝ) 1, Real.cos (r*Real.cos (2*Real.pi*u))

∀ d b : ℕ, 0 < d → 2*d < b → ∀ κ : ℝ, 0 < κ →
∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (A : Fin m → ((Fin d → ℝ) →L[ℝ] ℂ)),
(∀ x, b ≤ (Finset.univ.filter (fun j => κ*‖x‖ ≤ ‖A j x‖)).card) →
let P := fun x => ∏ j, J ‖A j x‖
Integrable P ∧ ∀ R : ℝ, 1 ≤ R →
  (∫ x in {x | R ≤ ‖x‖}, |P x|) ≤ C * R ^ ((d:ℝ) - (b:ℝ)/2)) := by
  intro j d b hd hb κ hk
  obtain ⟨C, hC, hrad⟩ := radial d b hd hb ((5/√κ)^b) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro m A hA P
  have hc : Continuous P := by
    unfold P
    exact continuous_finsetProd _ (fun i _ => j_cont.comp (A i).continuous.norm)
  apply hrad P hc
  intro x hx
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (hA x)
  have hbound : ∀ i ∈ T, |j ‖A i x‖| ≤ 5/√(κ*‖x‖) := by
    intro i hi
    have hy := (Finset.mem_filter.mp (hT hi)).2
    have hy0 := (mul_pos hk hx0).trans_le hy
    exact (decay hy0).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (sqrt_le_sqrt hy))
  unfold P
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ T)
    (fun _ _ => abs_nonneg _) (fun _ _ _ => j_one _)).trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hbound).trans_eq ?_
  rw [Finset.prod_const, hcard, sqrt_mul hk.le, show 5/(√κ * √‖x‖) = (5/√κ)/√‖x‖ by ring, div_pow,
    show -(b:ℝ)/2 = -((1/2:ℝ) * (b:ℝ)) by ring, Real.rpow_neg hx0.le,
    Real.rpow_mul_natCast hx0.le, ← sqrt_eq_rpow, div_eq_mul_inv]
