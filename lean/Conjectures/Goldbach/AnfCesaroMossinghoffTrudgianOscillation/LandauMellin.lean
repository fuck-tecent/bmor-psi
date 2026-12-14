import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
Mellin integrals on the unit interval. We differentiate by domination as in
Mathlib's `mellin_hasDerivAt_of_isBigO_rpow`, using a smaller real parameter
in the half-plane of absolute convergence to absorb the extra logarithm.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc
namespace Landau

def ker (f : ℝ → ℝ) (z : ℂ) (t : ℝ) := (t : ℂ) ^ (z - 1) * (f t : ℂ)

theorem ker_meas {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (z : ℂ) :
    AEStronglyMeasurable (ker f z) (volume.restrict (Ioc 0 1)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
  refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp_continuousOn
    (hf.mono (fun _ ht ↦ ht.1)))
  exact continuousOn_of_forall_continuousAt fun t ht ↦
    Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')

theorem norm_ker (f : ℝ → ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖ker f z t‖ = t ^ (z.re - 1) * |f t| := by
  rw [ker, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_real, Real.norm_eq_abs]

theorem norm_ker_mono (f : ℝ → ℝ) {z w : ℂ} (h : z.re ≤ w.re)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : ‖ker f w t‖ ≤ ‖ker f z t‖ := by
  rw [norm_ker f w ht.1, norm_ker f z ht.1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (sub_le_sub_right h 1)) (abs_nonneg _)

theorem good_mono {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {z w : ℂ}
    (hg : good01 f z) (h : z.re ≤ w.re) : good01 f w := by
  exact Integrable.mono hg (ker_meas hf w)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ norm_ker_mono f h ht)

theorem cont_log_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun t ↦ Real.log t * f t) (Ioi 0) :=
  (Real.continuousOn_log.mono (fun _ ht ↦ (show (0 : ℝ) < _ from ht).ne')).mul hf

theorem good_log_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) (z : ℂ) (hz : a < z.re) :
    good01 (fun t ↦ Real.log t * f t) z := by
  obtain ⟨b,hb,hbz⟩ := exists_between hz
  have hb' : Integrable (ker f (b : ℂ)) (volume.restrict (Ioc 0 1)) := hg b hb
  change Integrable (ker (fun t ↦ Real.log t * f t) z) (volume.restrict (Ioc 0 1))
  refine (hb'.norm.const_mul (z.re - b)⁻¹).mono' (ker_meas (cont_log_mul hf) z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_ker _ _ ht.1, norm_ker _ _ ht.1, Complex.ofReal_re, abs_mul]
  have hlog : |Real.log t| ≤ (z.re - b)⁻¹ * t ^ (b - z.re) := by
    rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2),
      Real.rpow_def_of_pos ht.1, le_inv_mul_iff₀ (sub_pos.mpr hbz)]
    linarith [Real.add_one_le_exp (Real.log t * (b - z.re))]
  calc
    _ ≤ t ^ (z.re - 1) * (((z.re - b)⁻¹ * t ^ (b - z.re)) * |f t|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
        (Real.rpow_pos_of_pos ht.1 _).le
    _ = (z.re - b)⁻¹ * ((t ^ (z.re - 1) * t ^ (b - z.re)) * |f t|) := by ring
    _ = _ := by rw [← Real.rpow_add ht.1, show z.re - 1 + (b - z.re) = b - 1 by ring]

theorem hasDeriv_mell01 {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) {z : ℂ} (hz : a < z.re) :
    HasDerivAt (mell01 f) (mell01 (fun t ↦ Real.log t * f t) z) z := by
  obtain ⟨b,hb,hbz⟩ := exists_between hz
  let g (t : ℝ) := Real.log t * f t
  have hi : Integrable (ker g (b : ℂ)) (volume.restrict (Ioc 0 1)) := good_log_mul hf hg b hb
  have hnh : {w : ℂ | b < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbz
  have hd : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ w ∈ {w : ℂ | b < w.re}, HasDerivAt (fun s ↦ ker f s t) (ker g w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro w _
    have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    unfold ker g
    convert (((hasDerivAt_id' w).sub_const 1).const_cpow (Or.inl h0)).mul_const (f t : ℂ)
      using 1
    rw [Complex.ofReal_mul, Complex.ofReal_log ht.1.le]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := ker f) (F' := ker g)
    hnh (Eventually.of_forall (ker_meas hf)) (hg z hz) (ker_meas (cont_log_mul hf) z)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht _ hw ↦
      norm_ker_mono g (show (b : ℂ).re ≤ _ from le_of_lt hw) ht) hi.norm hd).2

def moment (f : ℝ → ℝ) (n : ℕ) (t : ℝ) := Real.log t ^ n * f t

theorem moment_zero (f : ℝ → ℝ) : moment f 0 = f := by
  funext t
  simp [moment]

theorem moment_succ (f : ℝ → ℝ) (n : ℕ) :
    moment f (n + 1) = (fun t ↦ Real.log t * moment f n t) := by
  funext t
  rw [moment, moment, pow_succ']
  ring

theorem cont_moment {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (n : ℕ) :
    ContinuousOn (moment f n) (Ioi 0) :=
  ((Real.continuousOn_log.mono (fun _ ht ↦ (show (0 : ℝ) < _ from ht).ne')).pow n).mul hf

theorem good_moment {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) (n : ℕ) :
    ∀ z : ℂ, a < z.re → good01 (moment f n) z := by
  induction n with
  | zero => simpa [moment_zero] using hg
  | succ n ih =>
    rw [moment_succ]
    exact good_log_mul (cont_moment hf n) ih

theorem iterated_mell01 {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) (n : ℕ) {z : ℂ} (hz : a < z.re) :
    iteratedDeriv n (mell01 f) z = mell01 (moment f n) z := by
  induction n generalizing z with
  | zero => simp [moment_zero]
  | succ n ih =>
    have heq : iteratedDeriv n (mell01 f) =ᶠ[𝓝 z] mell01 (moment f n) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz]
        with w hw using ih hw
    rw [iteratedDeriv_succ, heq.deriv_eq, moment_succ]
    exact (hasDeriv_mell01 (cont_moment hf n) (good_moment hf hg n) hz).deriv

end Landau

theorem analyticAt_mell01 {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {a : ℝ} (hg : ∀ z : ℂ, a < z.re → good01 f z) {z : ℂ} (hz : a < z.re) :
    AnalyticAt ℂ (mell01 f) z := by
  apply DifferentiableOn.analyticAt (s := {w : ℂ | a < w.re})
  · exact fun _ hw ↦ (Landau.hasDeriv_mell01 hf hg hw).differentiableAt.differentiableWithinAt
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

end CesOsc
