import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part040
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part007
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10

section
namespace DiAdditiveResearch
open MeasureTheory Set Complex Erdos287.BesselSeries Erdos287.BesselConnection Erdos287.BesselTransform
noncomputable section

set_option maxHeartbeats 900000 in
def branchFactor (τ r : ℝ) : ℂ :=
  Complex.Gamma (-((r:ℂ)*Complex.I))/2 * ((τ/2:ℝ):ℂ)^((r:ℂ)*Complex.I)

set_option maxHeartbeats 900000 in
def branchIntegrand (τ v r : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  w t * Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*Complex.I) *
    ∑' n : ℕ, term ((((τ*t:ℝ):ℂ)/2)^2) ((r:ℂ)*Complex.I) n

set_option maxHeartbeats 900000 in
theorem branchIntegrand_cont {τ v r : ℝ} {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 1 8)) :
    ContinuousOn (branchIntegrand τ v r w) (Icc 1 8) := by
  have hE : ContinuousOn (fun t : ℝ => Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*Complex.I)) (Icc 1 8) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop (disch := assumption)
  apply (hw.mul hE).mul
  let c (n : ℕ) := term (((4*τ:ℝ):ℂ)^2) ((r:ℂ)*Complex.I) n
  have hs : Summable (fun n => ‖c n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_term_le_exponential (z:=(r:ℂ)*Complex.I) (by norm_num) (((4*τ:ℝ):ℂ)^2))
    (Real.summable_pow_div_factorial _)
  simp_rw [rescale_term]
  refine continuousOn_tsum ?_ hs ?_
  · intro n
    apply Continuous.continuousOn
    unfold seriesPower
    fun_prop
  · intro n t ht
    rw [norm_mul]
    have hp := (seriesPower_bounds (2*n) ht).1
    simpa [c] using mul_le_mul_of_nonneg_left
      (show ‖(seriesPower (2*n) t:ℂ)‖ ≤ 1 by simpa using hp) (norm_nonneg (c n))

set_option maxHeartbeats 900000 in
theorem scale_imaginary_phase {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (v r : ℝ) :
    Complex.exp (((v*t:ℝ):ℂ)*Complex.I) * ((((τ*t:ℝ):ℂ)/2)^((r:ℂ)*Complex.I)) =
    ((τ/2:ℝ):ℂ)^((r:ℂ)*Complex.I) * Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*Complex.I) := by
  have hscale : (((τ*t:ℝ):ℂ)/2) = ((τ/2:ℝ):ℂ)*(t:ℂ) := by push_cast; ring
  rw [hscale,Complex.mul_cpow_ofReal_nonneg (by positivity) ht.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le]
  push_cast
  rw [add_mul,Complex.exp_add]
  ring_nf

set_option maxHeartbeats 900000 in
theorem physical_K_branches {τ t y : ℝ} (hτ : 0 < τ) (ht : 0 < t) (hsmall : τ*t < 1/4)
    (hy : y ≠ 0) (v : ℝ) (w : ℝ → ℂ) :
    w t * Complex.exp (((v*t:ℝ):ℂ)*Complex.I) * K ((y:ℂ)*Complex.I) (τ*t) =
      branchFactor τ (-y)*branchIntegrand τ v (-y) w t +
      branchFactor τ y*branchIntegrand τ v y w t := by
  let ν := (y:ℂ)*Complex.I
  have hstrip : ν ∈ orderStrip := by norm_num [ν,orderStrip]
  have hm : -(1/2 : ℝ) ≤ (-ν).re := by norm_num [ν]
  have he := K_eq_gamma_expansion hstrip (sin_pi_imag_ne_zero hy) (mul_pos hτ ht) hsmall
  rw [← tsum_term_eq_one_add_remainder hm,← tsum_term_eq_one_add_remainder hstrip.1.le] at he
  change _ * K ν _ = _
  rw [he]
  unfold branchFactor branchIntegrand
  have h₁ := scale_imaginary_phase hτ ht v (-y)
  have h₂ := scale_imaginary_phase hτ ht v y
  have hn : ((-y:ℝ):ℂ)*Complex.I = -ν := by simp [ν]
  rw [hn] at h₁ ⊢
  change _ * (((Complex.Gamma ν / 2 * _)*_) + ((Complex.Gamma (-ν) / 2 * _)*_)) = _
  simp only [neg_neg]
  rw [show (y:ℂ)*Complex.I = ν by rfl] at h₂ ⊢
  linear_combination (norm := ring_nf)
    (w t * (Complex.Gamma ν / 2) * (∑' n : ℕ, term ((((τ*t:ℝ):ℂ)/2)^2) (-ν) n)) * h₁ +
    (w t * (Complex.Gamma (-ν) / 2) * (∑' n : ℕ, term ((((τ*t:ℝ):ℂ)/2)^2) ν n)) * h₂

set_option maxHeartbeats 900000 in
theorem integrate_physical_K_branches {τ y : ℝ} (hτ : 0 < τ) (hsmall : 8*τ < 1/4)
    (hy : y ≠ 0) (v : ℝ) (w : ℝ → ℂ) {W : ℝ} (hw : ContinuousOn w (Icc 1 8))
    (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W) :
    (∫ t in (1:ℝ)..8, w t*Complex.exp (((v*t:ℝ):ℂ)*Complex.I)*K ((y:ℂ)*Complex.I) (τ*t)) =
    branchFactor τ (-y)*branchSum τ v (-y) w + branchFactor τ y*branchSum τ v y w := by
  have hi (r : ℝ) : IntervalIntegrable (fun t => branchFactor τ r * branchIntegrand τ v r w t) volume 1 8 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8)]
    exact continuousOn_const.mul (branchIntegrand_cont hw)
  calc _ = ∫ t in (1:ℝ)..8, (branchFactor τ (-y)*branchIntegrand τ v (-y) w t +
              branchFactor τ y*branchIntegrand τ v y w t) := by
            apply intervalIntegral.integral_congr
            rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 8)]
            intro t ht
            exact physical_K_branches hτ (lt_of_lt_of_le (by norm_num) ht.1)
              (lt_of_le_of_lt (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hτ.le]) hsmall) hy v w
       _ = _ := by
            rw [intervalIntegral.integral_add (hi _) (hi _),intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
            unfold branchIntegrand
            rw [integrate_bessel_branch τ v (-y) w hw hW,integrate_bessel_branch τ v y w hw hW]
end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open MeasureTheory Complex Set Erdos287 Erdos287.BesselTransform
noncomputable section

/-- The oscillatory integral in the physical variable, before averaging over
the hyperbolic coordinate of the K-kernel. All derivative costs fall on w. -/
theorem k_line_oscillation {a b τ v W : ℝ} (hab : a ≤ b) (hτ : 0 ≤ τ) (hv : v ≠ 0)
    (N : ℕ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j < N, ∀ t ∈ Icc a b, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc a b))
    (hzero : ∀ j < N, w j a = 0 ∧ w j b = 0)
    (hW : ∀ t ∈ Icc a b, ‖w N t‖ ≤ W) (ν : ℂ) (u : ℝ) :
    ‖∫ t in a..b, w 0 t * Complex.exp (((v*t:ℝ):ℂ)*I) * kIntegrand ν (τ*t) u‖ ≤
      ((b-a)*W/|v|^N) * SpectralKernel.integrand ν.re (τ*a) u := by
  let z : ℂ := ((-τ*Real.cosh u:ℝ):ℂ)+(v:ℂ)*I
  have hzr : z.re = -τ*Real.cosh u := by simp [z]
  have hzi : z.im = v := by simp [z]
  have hz : z ≠ 0 := fun hx => hv (by rw [← hzi,hx]; rfl)
  have hzre : z.re ≤ 0 := by rw [hzr]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) (Real.cosh_pos _).le
  have hh := damped_oscillation hab z hz hzre N w hw hc hzero hW
  have hex (t : ℝ) : Complex.exp (((v*t:ℝ):ℂ)*I) * (Real.exp (-(τ*t)*Real.cosh u):ℂ) =
      Complex.exp (z*(t:ℂ)) := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    dsimp [z]
    push_cast
    ring
  have hInt : (∫ t in a..b, w 0 t * Complex.exp (((v*t:ℝ):ℂ)*I) * kIntegrand ν (τ*t) u) =
      (∫ t in a..b, w 0 t * Complex.exp (z*(t:ℂ))) * Complex.cosh (ν*(u:ℂ)) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    change _ * ((Real.exp (-(τ*t)*Real.cosh u):ℂ) * _) = w 0 t * Complex.exp (z*(t:ℂ)) * _
    rw [← hex t]; ring
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW a (left_mem_Icc.mpr hab))
  have hcos : ‖Complex.cosh (ν*(u:ℂ))‖ ≤ Real.cosh (ν.re*u) := by
    simpa [Complex.mul_re] using norm_cosh_le_real_cosh (ν*(u:ℂ))
  have hvz : |v| ≤ ‖z‖ := hzi ▸ Complex.abs_im_le_norm z
  have hdiv := div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hW0) (Real.exp_pos (z.re*a)).le)
    (pow_pos (abs_pos.mpr hv) N) (pow_le_pow_left₀ (abs_nonneg v) hvz N)
  rw [hInt,norm_mul]
  refine (mul_le_mul (hh.trans hdiv) hcos (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [hzr,SpectralKernel.integrand,show (-τ*Real.cosh u)*a = -(τ*a)*Real.cosh u by ring]
  ring

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open MeasureTheory Complex Set Filter Erdos287 Erdos287.BesselTransform
noncomputable section

set_option maxHeartbeats 1200000 in
/-- A modulated K-Bessel integral of arbitrary complex order. In particular
this works at zero order and on the complementary spectrum without a singular
Gamma factor. The oscillation parameter is independent of the Bessel scale. -/
theorem oscillatory_K_integral {a b τ v W : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hτ : 0 < τ) (hv : v ≠ 0) (N : ℕ) (w : ℕ → ℝ → ℂ) (hw0 : Continuous (w 0))
    (hw : ∀ j < N, ∀ t ∈ Icc a b, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc a b))
    (hzero : ∀ j < N, w j a = 0 ∧ w j b = 0) (hW : ∀ t ∈ Icc a b, ‖w N t‖ ≤ W)
    (ν : ℂ) :
    ‖∫ t in a..b, w 0 t * Complex.exp (((v*t:ℝ):ℂ)*I) * K ν (τ*t)‖ ≤
      ((b-a)*W/|v|^N)*SpectralKernel.K ν.re (τ*a) := by
  let μ := volume.restrict (Ioc a b)
  let η := volume.restrict (Ici (0:ℝ))
  let F (p : ℝ × ℝ) := w 0 p.1 * Complex.exp (((v*p.1:ℝ):ℂ)*I) * kIntegrand ν (τ*p.1) p.2
  have hcont : Continuous F := by
    dsimp [F,kIntegrand]
    fun_prop
  have hdom : Integrable (fun p : ℝ × ℝ => ‖w 0 p.1‖ * SpectralKernel.integrand ν.re (τ*a) p.2) (μ.prod η) :=
    Integrable.mul_prod ((hw0.norm.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (SpectralKernel.integrable_integrand ν.re (mul_pos hτ ha))
  have hj : Integrable F (μ.prod η) := by
    apply hdom.mono' hcont.aestronglyMeasurable
    have hae := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=η)).ae
      (show ∀ᵐ t : ℝ ∂μ, t ∈ Ioc a b from ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    change a < p.1 ∧ p.1 ≤ b at hp
    simp only [F,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_kIntegrand_le ν (τ*p.1) p.2).trans ?_
    unfold SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hp.1.le hτ.le)) (Real.cosh_pos _).le
  have hEq : (∫ t in a..b, w 0 t * Complex.exp (((v*t:ℝ):ℂ)*I) * K ν (τ*t)) =
      ∫ u, (∫ t, F (t,u) ∂μ) ∂η := by
    rw [intervalIntegral.integral_of_le hab]
    calc _ = ∫ t, (∫ u, F (t,u) ∂η) ∂μ := by
              apply integral_congr_ae
              apply Eventually.of_forall
              intro t
              change _ * (∫ u, kIntegrand ν (τ*t) u ∂η) = ∫ u, _ * kIntegrand ν (τ*t) u ∂η
              exact (integral_const_mul (w 0 t * Complex.exp (((v*t:ℝ):ℂ)*I)) (fun u => kIntegrand ν (τ*t) u)).symm
         _ = _ := integral_integral_swap (f:=fun t u : ℝ => F (t,u)) hj
  rw [hEq]
  let C := (b-a)*W/|v|^N
  have hi : Integrable (fun u => C*SpectralKernel.integrand ν.re (τ*a) u) η :=
    (SpectralKernel.integrable_integrand ν.re (mul_pos hτ ha)).const_mul C
  calc _ ≤ ∫ u, C*SpectralKernel.integrand ν.re (τ*a) u ∂η := by
            apply norm_integral_le_of_norm_le hi
            apply Eventually.of_forall
            intro u
            have h := k_line_oscillation hab hτ.le hv N w hw hc hzero hW ν u
            rw [intervalIntegral.integral_of_le hab] at h
            exact h
       _ = _ := integral_const_mul _ _

end
end DiAdditiveResearch
end
