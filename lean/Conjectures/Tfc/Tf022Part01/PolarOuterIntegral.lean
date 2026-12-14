import Conjectures.Tfc.Tf022Part01.KelvinCovariance
open TfcTf000 SmallSetInteraction MeasureTheory
namespace CriticalScale

theorem polar_outer_integrable {N : ℕ} {α θ : ℝ} (ha : 0<α) (han : α<N) (ht : 0≤θ)
    (f k P : Profile N) (hnf : ∀ x, 0≤f x) (hnk : ∀ x, 0≤k x) (hnP : ∀ x, 0≤P x)
    (hP : ∀ x, P x≤f x+k x) (hm : Measurable P)
    (hf : Integrable (fun x => (f x)^(θ+1)) volume)
    (hk : Integrable (fun x => (k x)^(θ+1)) volume)
    (hr : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*P y) volume)
    (hVf : ∀ᵐ x ∂volume, densityPotential N α f x=(f x)^θ ∧ 0<f x)
    (hVk : ∀ᵐ x ∂volume, densityPotential N α k x=(k x)^θ ∧ 0<k x) :
    Integrable (fun x => densityPotential N α P x * P x) volume := by
  apply ((hf.add hk).const_mul 4).mono' ((densityPotential_aestronglyMeasurable hm.aestronglyMeasurable).mul hm.aestronglyMeasurable)
  filter_upwards [hVf,hVk] with x hx hy
  let K := fun y : Space N => rieszKernel N α (x-y)
  have hnK y : 0≤K y := rieszKernel_nonneg ha han _
  have hif : Integrable (fun y => K y*f y) volume := by
    by_contra hh
    have hh' : densityPotential N α f x=0 := integral_undef hh
    linarith [hx.1,Real.rpow_pos_of_pos hx.2 θ]
  have hik : Integrable (fun y => K y*k y) volume := by
    by_contra hh
    have hh' : densityPotential N α k x=0 := integral_undef hh
    linarith [hy.1,Real.rpow_pos_of_pos hy.2 θ]
  have hV : densityPotential N α P x≤(f x)^θ+(k x)^θ := by
    rw [←hx.1,←hy.1]
    change (∫ y, K y*P y) ≤ (∫ y, K y*f y) + ∫ y, K y*k y
    rw [←integral_add hif hik]
    apply integral_mono (hr x) (hif.add hik)
    intro y
    change K y * P y ≤ K y * f y + K y * k y
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hP y) (hnK y)
  have hVp : 0≤densityPotential N α P x := integral_nonneg fun y => mul_nonneg (hnK y) (hnP y)
  change ‖densityPotential N α P x * P x‖ ≤ 4*((f x)^(θ+1)+(k x)^(θ+1))
  rw [Real.norm_of_nonneg (mul_nonneg hVp (hnP x)),Real.rpow_add_one hx.2.ne',Real.rpow_add_one hy.2.ne']
  apply (mul_le_mul hV (hP x) (hnP x) (hVp.trans hV)).trans
  rcases le_total (f x) (k x) with h|h
  · have hθ := Real.rpow_le_rpow (hnf x) h ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (hnk x),mul_nonneg (sub_nonneg.mpr h) (Real.rpow_nonneg (hnk x) θ),
      mul_nonneg (hnf x) (Real.rpow_nonneg (hnf x) θ)]
  · have hθ := Real.rpow_le_rpow (hnk x) h ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (hnf x),mul_nonneg (sub_nonneg.mpr h) (Real.rpow_nonneg (hnf x) θ),
      mul_nonneg (hnk x) (Real.rpow_nonneg (hnk x) θ)]
end CriticalScale
