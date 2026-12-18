import Conjectures.MathEncyclopedia.BrennanBoundedSpectrum.Spectrum

-- Adapted from OpenAI math repository (Apache-2.0):
-- lean/OAI/Analysis/IntegralMeans, Brennan bounded spectrum.

open Set MeasureTheory Filter
open scoped Topology
noncomputable section

namespace BrennanEntry
open OAI.Brennan


private def polyF (z : ℂ) : ℂ := z + z^2 / 2

private lemma polyF_analytic (U : Set ℂ) : AnalyticOn ℂ polyF U := by
  have h1 : AnalyticOn ℂ (fun z : ℂ => z) U := analyticOn_id
  have h2 : AnalyticOn ℂ (fun z : ℂ => z^2 / 2) U := by
    have hm : AnalyticOn ℂ (fun z : ℂ => z * z) U :=
      AnalyticOn.mul (f := fun z : ℂ => z) (g := fun z : ℂ => z) analyticOn_id analyticOn_id
    have hp : AnalyticOn ℂ (fun z : ℂ => z ^ 2) U :=
      AnalyticOn.congr hm (fun z _ => by rw [pow_two])
    have hd := AnalyticOn.div_const (f := fun z : ℂ => z ^ 2) hp (c := (2 : ℂ))
    exact AnalyticOn.congr hd (fun z _ => rfl)
  have h3 : AnalyticOn ℂ (fun z : ℂ => z + z^2 / 2) U := AnalyticOn.add h1 h2
  exact AnalyticOn.congr h3 (fun z _ => by rfl)

private lemma polyF_inj {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) (h : polyF z = polyF w) : z = w := by
  have hfac : polyF z - polyF w = (z - w) * (1 + (z + w)/2) := by
    simp only [polyF]; ring
  have hne : 1 + (z + w)/2 ≠ 0 := by
    intro h0
    have hsum : z + w = -2 := by
      linear_combination (2:ℂ) * h0
    have hz' : ‖z‖ < 1 := by simpa [disk] using hz
    have hw' : ‖w‖ < 1 := by simpa [disk] using hw
    have hle : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
    rw [hsum] at hle
    norm_num at hle
    linarith
  have hprod : (z - w) * (1 + (z + w)/2) = 0 := by
    rw [← hfac, sub_eq_zero.mpr h]
  have hzw : z - w = 0 := (mul_eq_zero.mp hprod).resolve_right hne
  exact sub_eq_zero.mp hzw

private lemma polyF_bounded : Bornology.IsBounded (polyF '' ({z : ℂ | ‖z‖ < 1} : Set ℂ)) := by
  apply Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 3/2))
  rintro _ ⟨z, hz, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hz' : ‖z‖ < 1 := hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : ‖polyF z‖ ≤ ‖z‖ + ‖z‖^2 / 2 := by
    have h := norm_add_le z (z^2 / 2)
    simp only [norm_div, norm_pow] at h
    norm_num at h
    exact h
  calc
    ‖polyF z‖ ≤ ‖z‖ + ‖z‖^2 / 2 := h1
    _ ≤ 3/2 := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz'.le), hz', hz0]

private lemma polyF_hasDerivAt (z : ℂ) : HasDerivAt polyF (1 + z) z := by
  have h1 : HasDerivAt (fun z : ℂ => z) 1 z := hasDerivAt_id z
  have h2 : HasDerivAt (fun z : ℂ => z^2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z)
  have h3 : HasDerivAt (fun z : ℂ => z^2 / 2) (2 * z / 2) z := h2.div_const 2
  have h4 := h1.add h3
  convert h4 using 1
  · funext z; rfl
  · ring

private lemma polyF_deriv_eq (z : ℂ) : deriv polyF z = 1 + z :=
  (polyF_hasDerivAt z).deriv

private lemma polyF_schlicht : Schlicht polyF := by
  refine ⟨⟨?_, ?_⟩, by simp [polyF], ?_⟩
  · intro z _
    exact (polyF_hasDerivAt z).differentiableAt.differentiableWithinAt
  · intro z hz w hw h
    have hfac : polyF z - polyF w = (z - w) * (1 + (z + w)/2) := by
      simp only [polyF]; ring
    have hne : 1 + (z + w)/2 ≠ 0 := by
      intro h0
      have hsum : z + w = -2 := by linear_combination (2:ℂ) * h0
      have hz' : ‖z‖ < 1 := by simpa [disk] using hz
      have hw' : ‖w‖ < 1 := by simpa [disk] using hw
      have hle : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
      rw [hsum] at hle
      norm_num at hle
      linarith
    have hprod : (z - w) * (1 + (z + w)/2) = 0 := by
      rw [← hfac, sub_eq_zero.mpr h]
    have hzw : z - w = 0 := (mul_eq_zero.mp hprod).resolve_right hne
    exact sub_eq_zero.mp hzw
  · simp [polyF_deriv_eq]

private lemma circle_norm_sq (r θ : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2
      = (1 - r)^2 + 4*r*(Real.cos (θ/2))^2 := by
  have hre : ((1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 1 + r * Real.cos θ := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have him : ((1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcos : Real.cos θ = 2 * Real.cos (θ/2)^2 - 1 := by
    have := Real.cos_two_mul (θ/2)
    have hθ : 2 * (θ/2) = θ := by ring
    rwa [hθ] at this
  calc
    (1 + r * Real.cos θ) * (1 + r * Real.cos θ) + r * Real.sin θ * (r * Real.sin θ)
      = 1 + 2*r*Real.cos θ + r^2*(Real.cos θ^2 + Real.sin θ^2) := by ring
    _ = 1 + 2*r*Real.cos θ + r^2 := by
      have hsq : Real.cos θ^2 + Real.sin θ^2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsq]; ring
    _ = (1-r)^2 + 4*r*(Real.cos (θ/2))^2 := by rw [hcos]; ring

private lemma polyF_circle_deriv (r θ : ℝ) :
    deriv polyF (circlePoint r θ) = (1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [polyF_deriv_eq]
  simp [circlePoint]

private lemma polyF_circle_integrand_bound {r θ : ℝ} (hr0 : 1/2 ≤ r) (hr1 : r < 1)
    (hθ : θ ∈ Icc (Real.pi - (1-r)/2) Real.pi) :
    (4 : ℝ) / (5 * (1-r)^2) ≤
      ‖deriv polyF (circlePoint r θ)‖ ^ (-2 : ℝ) := by
  set δ : ℝ := 1 - r
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set y : ℝ := Real.pi - θ
  have hy0 : 0 ≤ y := by dsimp [y]; linarith [hθ.2]
  have hy1 : y ≤ δ/2 := by dsimp [y, δ]; linarith [hθ.1]
  have hderiv := polyF_circle_deriv r θ
  have hnorm_sq : ‖deriv polyF (circlePoint r θ)‖ ^ 2 = δ^2 + 4*r*(Real.cos (θ/2))^2 := by
    rw [hderiv]
    exact circle_norm_sq r θ
  have hθ_eq : θ = Real.pi - y := by dsimp [y]; ring
  have hcos_eq : Real.cos (θ/2) = Real.sin (y/2) := by
    rw [hθ_eq]
    have harg : (Real.pi - y) / 2 = Real.pi / 2 - y / 2 := by ring
    rw [harg, Real.cos_pi_div_two_sub]
  have hy_half_nonneg : 0 ≤ y/2 := by linarith
  have hy_half_le_pi : y/2 ≤ Real.pi := by
    have hδle : δ ≤ 1/2 := by dsimp [δ]; linarith
    have hy2 : y/2 ≤ 1/4 := by linarith
    linarith [Real.pi_gt_three]
  have hsin_nonneg : 0 ≤ Real.sin (y/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy_half_nonneg hy_half_le_pi
  have hsin_le : Real.sin (y/2) ≤ y/2 := Real.sin_le hy_half_nonneg
  have hcos_sq_le : (Real.cos (θ/2))^2 ≤ (y/2)^2 := by
    rw [hcos_eq]
    exact pow_le_pow_left₀ hsin_nonneg hsin_le 2
  have hrle : r ≤ 1 := le_of_lt hr1
  have hmul_le : r * (Real.cos (θ/2))^2 ≤ 1 * (y/2)^2 :=
    mul_le_mul hrle hcos_sq_le (sq_nonneg _) (by norm_num)
  have hnorm_upper : δ^2 + 4*r*(Real.cos (θ/2))^2 ≤ 5 * δ^2 / 4 := by
    have hy_le : y^2 ≤ δ^2 / 4 := by
      have h := mul_self_le_mul_self hy0 hy1
      nlinarith
    nlinarith
  have hnorm_sq_le : ‖deriv polyF (circlePoint r θ)‖ ^ 2 ≤ 5 * δ^2 / 4 := by
    rw [hnorm_sq]; exact hnorm_upper
  have hnorm_pos : 0 < ‖deriv polyF (circlePoint r θ)‖ := by
    have hnonneg : 0 ≤ ‖deriv polyF (circlePoint r θ)‖ := norm_nonneg _
    have hlower : δ^2 ≤ ‖deriv polyF (circlePoint r θ)‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg (Real.cos (θ/2)), hr0, hδ]
    nlinarith
  have hrpow_neg : ‖deriv polyF (circlePoint r θ)‖ ^ (-2 : ℝ) =
      (‖deriv polyF (circlePoint r θ)‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _)]
    norm_num [Real.rpow_two]
  rw [hrpow_neg]
  have hBpos : 0 < (5 : ℝ) * δ^2 / 4 := by positivity
  have hsqpos : 0 < ‖deriv polyF (circlePoint r θ)‖ ^ 2 := pow_pos hnorm_pos 2
  have hres := inv_anti₀ hsqpos hnorm_sq_le
  have heq : ((5 : ℝ) * δ^2 / 4)⁻¹ = (4 : ℝ) / (5 * δ^2) := by field_simp
  dsimp [δ] at heq hres ⊢
  rwa [heq] at hres

private lemma polyF_integral_lower {r : ℝ} (hr0 : 1/2 ≤ r) (hr1 : r < 1) :
    (2 : ℝ) / (5 * (1 - r)) ≤
      (∫ θ in (-Real.pi)..Real.pi,
        ‖deriv polyF (circlePoint r θ)‖ ^ (-2 : ℝ)) := by
  set δ : ℝ := 1 - r
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hr0' : 0 ≤ r := by linarith
  let g : ℝ → ℝ := fun θ => ‖deriv polyF (circlePoint r θ)‖ ^ (-2 : ℝ)
  have hcont : Continuous g := by
    dsimp [g]
    exact continuous_circle_deriv_rpow polyF_schlicht.1 hr0' hr1 (-2)
  have hfull_int : IntervalIntegrable g volume (-Real.pi) Real.pi := hcont.intervalIntegrable _ _
  have hleft : -Real.pi ≤ Real.pi - δ/2 := by
    have hδle : δ ≤ 1/2 := by dsimp [δ]; linarith
    nlinarith [Real.pi_gt_three]
  have hright : Real.pi - δ/2 ≤ Real.pi := by linarith
  have hsub_int : IntervalIntegrable g volume (Real.pi - δ/2) Real.pi := hcont.intervalIntegrable _ _
  have hconst_int : IntervalIntegrable (fun _ : ℝ => (4:ℝ)/(5*δ^2)) volume (Real.pi - δ/2) Real.pi :=
    intervalIntegrable_const
  have hpoint : ∀ θ ∈ Icc (Real.pi - δ/2) Real.pi, (4:ℝ)/(5*δ^2) ≤ g θ := by
    intro θ hθ
    have h := polyF_circle_integrand_bound (r := r) (θ := θ) hr0 hr1 (by
      dsimp [δ] at hθ; exact hθ)
    dsimp [g, δ]
    exact h
  have hmono_sub := intervalIntegral.integral_mono_on hright hconst_int hsub_int hpoint
  have hconst_val : (∫ _θ in (Real.pi - δ/2)..Real.pi, (4:ℝ)/(5*δ^2)) = (2:ℝ)/(5*δ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have hmono_full := intervalIntegral.integral_mono_interval
    (f := g) (c := -Real.pi) (d := Real.pi) (a := Real.pi - δ/2) (b := Real.pi)
    hleft hright le_rfl
    (Eventually.of_forall (fun θ => Real.rpow_nonneg (norm_nonneg _) (-2)))
    hfull_int
  calc
    (2 : ℝ) / (5 * (1 - r)) = (2:ℝ) / (5 * δ) := by dsimp [δ]
    _ = ∫ _θ in (Real.pi - δ/2)..Real.pi, (4:ℝ)/(5*δ^2) := hconst_val.symm
    _ ≤ ∫ θ in (Real.pi - δ/2)..Real.pi, g θ := hmono_sub
    _ ≤ ∫ θ in (-Real.pi)..Real.pi, g θ := hmono_full
    _ = ∫ θ in (-Real.pi)..Real.pi, ‖deriv polyF (circlePoint r θ)‖ ^ (-2 : ℝ) := rfl


private def platformVal (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) /
    |Real.log (1 - r)|

private lemma abs_log_one_sub {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    |Real.log (1 - r)| = Real.log (1 / (1 - r)) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr
  have hlt : 1 - r < 1 := by linarith
  have hneg : Real.log (1 - r) < 0 := Real.log_neg hpos hlt
  rw [abs_of_neg hneg, one_div, Real.log_inv]

private lemma log_inv_one_sub_pos {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    0 < Real.log (1 / (1 - r)) := by
  have hδ : 0 < 1 - r := sub_pos.mpr hr
  exact Real.log_pos ((one_lt_div hδ).mpr (by linarith))

private lemma platform_integrand_eq (f : ℂ → ℂ) (r θ : ℝ) :
    ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)
      = ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ) := by
  have harg : r • Complex.exp (Complex.I * θ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.real_smul]
    congr 2
    ring
  rw [harg]

private lemma platformIntegral_eq_interval (f : ℂ → ℂ) (r : ℝ) :
    (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ))
      = ∫ θ in (-Real.pi)..Real.pi,
        ‖deriv f (circlePoint r θ)‖ ^ (-2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  apply intervalIntegral.integral_congr
  intro θ _
  exact platform_integrand_eq f r θ

private lemma platformIntegral_circle_eq_interval (f : ℂ → ℂ) (r : ℝ) :
    (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ))
      = ∫ θ in (-Real.pi)..Real.pi,
        ‖deriv f (circlePoint r θ)‖ ^ (-2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  apply intervalIntegral.integral_congr
  intro θ _
  rfl

private lemma platformVal_lower_bound {f : ℂ → ℂ} (hf : Schlicht f) {r : ℝ}
    (hr0 : 1/2 ≤ r) (hr1 : r < 1) : (-6 : ℝ) ≤ platformVal f r := by
  let g : ℝ → ℝ := fun θ => ‖deriv f (circlePoint r θ)‖ ^ (-2 : ℝ)
  have hr0' : 0 ≤ r := by linarith
  have hcont : Continuous g := by
    dsimp [g]
    exact continuous_circle_deriv_rpow hf.1 hr0' hr1 (-2)
  have hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi := hcont.intervalIntegrable _ _
  have hconst : ∀ θ ∈ Icc (-Real.pi) Real.pi, ((1-r)^6/4 : ℝ) ≤ g θ := by
    intro θ _
    have hz : circlePoint r θ ∈ disk := circlePoint_mem_disk hr0' hr1 θ
    have hnorm : ‖circlePoint r θ‖ = r := by
      rw [circlePoint_norm, abs_of_nonneg hr0']
    have hb := (schlicht_deriv_bounds hf hz).2
    rw [hnorm] at hb
    have hbase : 0 < ‖deriv f (circlePoint r θ)‖ := norm_pos_iff.mpr
      (univalent_deriv_ne_zero Metric.isOpen_ball hf.1 hz)
    have hδ : 0 < 1 - r := sub_pos.mpr hr1
    have hpos2 : 0 < 1 + r := by linarith
    have hden : 0 < (1-r)^3 := pow_pos hδ 3
    have hb2 : ‖deriv f (circlePoint r θ)‖ ≤ 2 / (1-r)^3 := by
      refine hb.trans ?_
      rw [div_le_div_iff₀ hden hden]
      nlinarith [mul_pos hden hden]
    have hrpow := Real.rpow_le_rpow_of_nonpos hbase hb2 (by norm_num : (-2:ℝ) ≤ 0)
    have hleft : (2 / (1-r)^3 : ℝ) ^ (-2 : ℝ) = (1-r)^6 / 4 := by
      rw [Real.rpow_neg (by positivity)]
      have hsq : (2 / (1-r)^3 : ℝ) ^ (2 : ℝ) = (2 / (1-r)^3)^2 := Real.rpow_two _
      rw [hsq]
      field_simp
      ring
    rw [hleft] at hrpow
    dsimp [g]
    exact hrpow
  have hmono := intervalIntegral.integral_mono_on
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    intervalIntegrable_const hg_int hconst
  have hconst_val : (∫ _θ in (-Real.pi)..Real.pi, ((1-r)^6/4 : ℝ)) =
      2 * Real.pi * ((1-r)^6 / 4) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI_lower : 2 * Real.pi * ((1-r)^6 / 4) ≤
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) := by
    rw [platformIntegral_circle_eq_interval, ← hconst_val]
    exact hmono
  have hδ : 0 < 1 - r := sub_pos.mpr hr1
  have hprod_pos : 0 < 2 * Real.pi * ((1-r)^6 / 4) := by positivity
  have hIpos : 0 < (∫ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) :=
    lt_of_lt_of_le hprod_pos hI_lower
  have hlog := Real.log_le_log hprod_pos hI_lower
  have hprod_eq : 2 * Real.pi * ((1-r)^6 / 4) = (Real.pi / 2) * (1-r)^6 := by ring
  have hlogprod : Real.log (2 * Real.pi * ((1-r)^6 / 4)) =
      Real.log (Real.pi / 2) + 6 * Real.log (1-r) := by
    rw [hprod_eq, Real.log_mul (by positivity) (pow_ne_zero 6 (ne_of_gt hδ)),
      Real.log_pow]
    norm_num
  have hlogpi : 0 ≤ Real.log (Real.pi / 2) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hrpos : 0 < r := by linarith
  have hLpos : 0 < Real.log (1 / (1 - r)) := log_inv_one_sub_pos hrpos hr1
  have hLabs : |Real.log (1 - r)| = Real.log (1 / (1 - r)) := abs_log_one_sub hrpos hr1
  have hlog_ge : -6 * Real.log (1 / (1 - r)) ≤
      Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) := by
    rw [hlogprod] at hlog
    have hlogsub : Real.log (1-r) = -Real.log (1/(1-r)) := by
      rw [one_div, Real.log_inv]
      ring
    linarith
  dsimp [platformVal]
  rw [hLabs]
  exact (le_div_iff₀ hLpos).mpr hlog_ge


private lemma platformIntegral_eq_measure (f : ℂ → ℂ) (r : ℝ) :
    (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ))
      = (2 * Real.pi) * integralMean f (-2) r := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcongr : (∫ θ in (-Real.pi)..Real.pi,
        ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ))
      = ∫ θ in (-Real.pi)..Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact platform_integrand_eq f r θ
  rw [hcongr, integralMean]
  rw [← mul_assoc]
  rw [show (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 from mul_inv_cancel₀ (by positivity)]
  rw [one_mul]

private lemma platformVal_eq_openai_add {f : ℂ → ℂ} (hf : Schlicht f) {r : ℝ}
    (hr0 : 1/2 ≤ r) (hr1 : r < 1) :
    platformVal f r =
      Real.log (integralMean f (-2) r) / Real.log (1 / (1 - r))
        + Real.log (2 * Real.pi) / Real.log (1 / (1 - r)) := by
  have hrpos : 0 < r := by linarith
  have hm : 0 < integralMean f (-2) r :=
    integralMean_pos hf.1 (by linarith) hr1 (-2)
  have hI := platformIntegral_eq_measure f r
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hIcircle : (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) =
      (2 * Real.pi) * integralMean f (-2) r := by
    calc
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
          ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ))
        = ∫ θ in (-Real.pi)..Real.pi,
            ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ) :=
          (intervalIntegral.integral_of_le hpi_le).symm
      _ = ∫ θ in (-Real.pi)..Real.pi,
            ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact (platform_integrand_eq f r θ).symm
      _ = ∫ θ in Set.Ioc (-Real.pi) Real.pi,
            ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ) :=
          intervalIntegral.integral_of_le hpi_le
      _ = (2 * Real.pi) * integralMean f (-2) r := platformIntegral_eq_measure f r
  have hlogI : Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) =
      Real.log (2 * Real.pi) + Real.log (integralMean f (-2) r) := by
    rw [hIcircle, Real.log_mul (ne_of_gt (by positivity : (0:ℝ) < 2 * Real.pi))
      (ne_of_gt hm)]
  have hLabs : |Real.log (1 - r)| = Real.log (1 / (1 - r)) := abs_log_one_sub hrpos hr1
  dsimp [platformVal]
  rw [hlogI, hLabs, add_div, add_comm]

private lemma platformVal_eventually_lt {f : ℂ → ℂ} (hf : Schlicht f) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), platformVal f r < 1 + ε := by
  have hbeta := beta_inverse_le_one hf
  have hlt_ereal : beta f (-2) < ((1 + ε/2 : ℝ) : EReal) := by
    refine lt_of_le_of_lt hbeta ?_
    exact EReal.coe_lt_coe (by linarith)
  let u : ℝ → EReal := fun r =>
    ((Real.log (integralMean f (-2) r) / Real.log (1 / (1 - r)) : ℝ) : EReal)
  have hbdd : (nhdsWithin (1 : ℝ) (Set.Iio 1)).IsBoundedUnder
      (fun x1 x2 : EReal => x2 ≥ x1) u := by
    refine ⟨⊤, ?_⟩
    exact Eventually.of_forall (fun r => le_top)
  have hev1 := Filter.eventually_lt_of_limsup_lt hlt_ereal hbdd
  have hev1' : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      Real.log (integralMean f (-2) r) / Real.log (1 / (1 - r)) < 1 + ε/2 := by
    filter_upwards [hev1] with r hr
    exact EReal.coe_lt_coe_iff.mp hr
  have hc : Tendsto (fun r : ℝ => Real.log (2 * Real.pi) / Real.log (1 / (1 - r)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (𝓝 0) :=
    OAI.Brennan.tendsto_log_boundary.const_div_atTop (Real.log (2 * Real.pi))
  have hev2 : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      Real.log (2 * Real.pi) / Real.log (1 / (1 - r)) < ε/2 := by
    have hmem : Set.Iio (ε/2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by linarith)
    filter_upwards [hc.eventually hmem] with r hr
    exact hr
  filter_upwards [OAI.Brennan.eventually_radius, hev1', hev2] with r hr hr1 hr2
  rw [platformVal_eq_openai_add hf hr.1 hr.2]
  linarith

private lemma platformVal_limsup_le_one {f : ℂ → ℂ} (hf : Schlicht f) :
    Filter.limsup (fun r => platformVal f r) (nhdsWithin (1 : ℝ) (Set.Iio 1)) ≤ 1 := by
  have hlower : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), (-6 : ℝ) ≤ platformVal f r := by
    filter_upwards [OAI.Brennan.eventually_radius] with r hr
    exact platformVal_lower_bound hf hr.1 hr.2
  have hcob : (nhdsWithin (1 : ℝ) (Set.Iio 1)).IsCoboundedUnder
      (fun x1 x2 : ℝ => x1 ≤ x2) (fun r => platformVal f r) := by
    refine ⟨-6, ?_⟩
    intro a ha
    have hne : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
      nhdsWithin_Iio_neBot le_rfl
    rw [Filter.eventually_map] at ha
    obtain ⟨r, hra, hrb⟩ := (ha.and hlower).exists
    linarith
  have hbdd : (nhdsWithin (1 : ℝ) (Set.Iio 1)).IsBoundedUnder
      (fun x1 x2 : ℝ => x1 ≤ x2) (fun r => platformVal f r) := by
    have hev := platformVal_eventually_lt hf zero_lt_one
    refine ⟨2, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hev] with r hr
    linarith
  rw [Filter.limsup_le_iff hcob hbdd]
  intro y hy
  have hε : 0 < y - 1 := by linarith
  have hev := platformVal_eventually_lt hf hε
  filter_upwards [hev] with r hr
  linarith



private lemma platformVal_eq_raw (f : ℂ → ℂ) (r : ℝ) :
    platformVal f r =
      Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi,
          ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)) /
        |Real.log (1 - r)| := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hInt : (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) =
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)) := by
    calc
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
          ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ))
        = ∫ θ in (-Real.pi)..Real.pi,
            ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ) :=
          (intervalIntegral.integral_of_le hpi_le).symm
      _ = ∫ θ in (-Real.pi)..Real.pi,
            ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact (platform_integrand_eq f r θ).symm
      _ = ∫ θ in Set.Ioc (-Real.pi) Real.pi,
            ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ) :=
          intervalIntegral.integral_of_le hpi_le
  dsimp [platformVal]
  rw [hInt]
  rfl

private lemma polyF_platformVal_ge {r : ℝ} (hr0 : 1/2 ≤ r) (hr1 : r < 1) :
    1 + Real.log ((2 : ℝ) / 5) / Real.log (1 / (1 - r)) ≤ platformVal polyF r := by
  have hI_lower : (2 : ℝ) / (5 * (1 - r)) ≤
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ‖deriv polyF ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) := by
    rw [platformIntegral_circle_eq_interval]
    exact polyF_integral_lower hr0 hr1
  have hrpos : 0 < r := by linarith
  have hbase_pos : 0 < (2 : ℝ) / (5 * (1 - r)) := by
    have hδ : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  have hIpos : 0 < (∫ θ in Set.Ioc (-Real.pi) Real.pi,
      ‖deriv polyF ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 : ℝ)) :=
    lt_of_lt_of_le hbase_pos hI_lower
  have hlog := Real.log_le_log hbase_pos hI_lower
  have hlogbase : Real.log ((2 : ℝ) / (5 * (1 - r))) =
      Real.log ((2 : ℝ) / 5) + Real.log (1 / (1 - r)) := by
    have hEq : (2 : ℝ) / (5 * (1 - r)) = ((2 : ℝ) / 5) * (1 / (1 - r)) := by
      field_simp
    rw [hEq, Real.log_mul (by norm_num) (by positivity)]
  have hLpos : 0 < Real.log (1 / (1 - r)) := log_inv_one_sub_pos hrpos hr1
  have hLabs : |Real.log (1 - r)| = Real.log (1 / (1 - r)) := abs_log_one_sub hrpos hr1
  dsimp [platformVal]
  rw [hLabs, le_div_iff₀ hLpos]
  have hLHS : (1 + Real.log ((2 : ℝ) / 5) / Real.log (1 / (1 - r))) *
      Real.log (1 / (1 - r)) =
      Real.log (1 / (1 - r)) + Real.log ((2 : ℝ) / 5) := by
    field_simp
  rw [hlogbase] at hlog
  rw [hLHS]
  linarith

private lemma polyF_platformVal_eventually_gt {y : ℝ} (hy : y < 1) :
    ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), y < platformVal polyF r := by
  have hc : Tendsto (fun r : ℝ => Real.log ((2 : ℝ) / 5) / Real.log (1 / (1 - r)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (𝓝 0) :=
    OAI.Brennan.tendsto_log_boundary.const_div_atTop (Real.log ((2 : ℝ) / 5))
  have hevRatio : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1),
      y - 1 < Real.log ((2 : ℝ) / 5) / Real.log (1 / (1 - r)) := by
    exact hc.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [OAI.Brennan.eventually_radius, hevRatio] with r hr hratio
  have hge := polyF_platformVal_ge hr.1 hr.2
  linarith

private lemma polyF_limsup_ge_one :
    1 ≤ Filter.limsup (fun r => platformVal polyF r) (nhdsWithin (1 : ℝ) (Set.Iio 1)) := by
  have hbdd : (nhdsWithin (1 : ℝ) (Set.Iio 1)).IsBoundedUnder
      (fun x1 x2 : ℝ => x1 ≤ x2) (fun r => platformVal polyF r) := by
    have hev := platformVal_eventually_lt polyF_schlicht (by norm_num : (0 : ℝ) < 1)
    refine ⟨2, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hev] with r hr
    linarith
  refine le_of_forall_lt (fun y hy => ?_)
  obtain ⟨z, hyz, hz1⟩ := exists_between hy
  have hfreq : ∃ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), z ≤ platformVal polyF r :=
    (polyF_platformVal_eventually_gt hz1).mono (fun r hr => le_of_lt hr) |>.frequently
  have hzle : z ≤ Filter.limsup (fun r => platformVal polyF r)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) :=
    Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

end BrennanEntry

theorem Conjectures.MathEncyclopedia.BrennanBoundedSpectrum : (
by
  classical
  exact
    let U := {z : ℂ | ‖z‖ < 1}
    sSup {β : ℝ | ∃ f : ℂ → ℂ, (AnalyticOn ℂ f U ∧ Set.InjOn f U ∧ f 0 = 0 ∧ deriv f 0 = 1) ∧
      Bornology.IsBounded (f '' U) ∧ β = Filter.limsup
        (fun r : ℝ => Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)) / |Real.log (1 - r)|)
        (nhdsWithin (1 : ℝ) (Set.Iio 1))} = 1
) := by
  classical
  dsimp only
  let U : Set ℂ := {z : ℂ | ‖z‖ < 1}
  let S : Set ℝ := {β : ℝ | ∃ f : ℂ → ℂ, (AnalyticOn ℂ f U ∧ Set.InjOn f U ∧ f 0 = 0 ∧ deriv f 0 = 1) ∧
      Bornology.IsBounded (f '' U) ∧ β = Filter.limsup
        (fun r : ℝ => Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)) / |Real.log (1 - r)|)
        (nhdsWithin (1 : ℝ) (Set.Iio 1))}
  change sSup S = 1
  have hpoly_schlicht : OAI.Brennan.Schlicht BrennanEntry.polyF := BrennanEntry.polyF_schlicht
  have h_upper : ∀ β ∈ S, β ≤ 1 := by
    intro β hβ
    rcases hβ with ⟨f, ⟨hAn, hInj, h0, hd0⟩, hBound, rfl⟩
    have hSch : OAI.Brennan.Schlicht f := by
      refine ⟨⟨?_, ?_⟩, h0, hd0⟩
      · have hUeq : U = OAI.Brennan.disk := by
          ext z
          simp [U, OAI.Brennan.disk, Metric.mem_ball, dist_zero_right]
        rw [hUeq] at hAn
        exact hAn.differentiableOn
      · intro z hz w hw hzw
        have hzU : z ∈ U := by
          simpa [U, OAI.Brennan.disk, Metric.mem_ball, dist_zero_right] using hz
        have hwU : w ∈ U := by
          simpa [U, OAI.Brennan.disk, Metric.mem_ball, dist_zero_right] using hw
        exact hInj hzU hwU hzw
    have hplat : Filter.limsup (fun r => BrennanEntry.platformVal f r)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) ≤ 1 :=
      BrennanEntry.platformVal_limsup_le_one hSch
    have heq := Filter.limsup_congr (f := nhdsWithin (1 : ℝ) (Set.Iio 1))
      (u := fun r : ℝ => Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi,
          ‖deriv f (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)) / |Real.log (1 - r)|)
      (v := fun r => BrennanEntry.platformVal f r)
      (Eventually.of_forall (fun r => (BrennanEntry.platformVal_eq_raw f r).symm))
    rw [heq]
    exact hplat
  have hpoly_feasible : (1 : ℝ) ∈ S := by
    refine ⟨BrennanEntry.polyF, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact BrennanEntry.polyF_analytic U
    · intro z hz w hw h
      exact BrennanEntry.polyF_inj
        (by simpa [U, OAI.Brennan.disk, Metric.mem_ball, dist_zero_right] using hz)
        (by simpa [U, OAI.Brennan.disk, Metric.mem_ball, dist_zero_right] using hw) h
    · simp [BrennanEntry.polyF]
    · rw [BrennanEntry.polyF_deriv_eq]
      norm_num
    · have hb := BrennanEntry.polyF_bounded
      simpa [U] using hb
    · have heq := Filter.limsup_congr (f := nhdsWithin (1 : ℝ) (Set.Iio 1))
        (u := fun r : ℝ => Real.log (∫ θ in Set.Ioc (-Real.pi) Real.pi,
            ‖deriv BrennanEntry.polyF (r • Complex.exp (Complex.I * θ))‖ ^ (-2 : ℝ)) / |Real.log (1 - r)|)
        (v := fun r => BrennanEntry.platformVal BrennanEntry.polyF r)
        (Eventually.of_forall (fun r => (BrennanEntry.platformVal_eq_raw BrennanEntry.polyF r).symm))
      have hplat : Filter.limsup (fun r => BrennanEntry.platformVal BrennanEntry.polyF r)
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) = 1 :=
        le_antisymm (BrennanEntry.platformVal_limsup_le_one hpoly_schlicht)
          BrennanEntry.polyF_limsup_ge_one
      rw [heq, hplat]
  have hbdd : BddAbove S := ⟨1, fun β hβ => h_upper β hβ⟩
  exact le_antisymm (csSup_le ⟨1, hpoly_feasible⟩ h_upper) (le_csSup hbdd hpoly_feasible)
