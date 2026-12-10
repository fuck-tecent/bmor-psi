import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Defs

/-!
Auxiliary lemmas for `Kernel.lean`, part 1: the window `PhiK` and its Fourier transform.
-/

namespace GouLegendre

namespace KernelAux

open Complex MeasureTheory

noncomputable section

/-! ### The oscillatory integral `J v = ∫_0^M exp (i v y) dy` -/

lemma continuous_J (M : ℝ) :
    Continuous fun v : ℝ => ∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  show Continuous fun p : ℝ × ℝ => Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ))
  fun_prop

lemma norm_exp_I_mul (v y : ℝ) : ‖Complex.exp (I * (v : ℂ) * (y : ℂ))‖ = 1 := by
  have h : I * (v : ℂ) * (y : ℂ) = ((v * y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_J_le {M : ℝ} (hM : 0 ≤ M) (v : ℝ) :
    ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := M) (C := 1)
    (f := fun y : ℝ => Complex.exp (I * (v : ℂ) * (y : ℂ)))
    (fun y _ => (norm_exp_I_mul v y).le)
  simpa [abs_of_nonneg hM] using h

lemma re_J (M v : ℝ) :
    (∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))).re =
      ∫ y in (0 : ℝ)..M, Real.cos (v * y) := by
  have hc : Continuous fun y : ℝ => Complex.exp (I * (v : ℂ) * (y : ℂ)) := by fun_prop
  have h := intervalIntegral.intervalIntegral_re (μ := volume) (hc.intervalIntegrable 0 M)
  have h2 : ∀ y : ℝ, RCLike.re (Complex.exp (I * (v : ℂ) * (y : ℂ))) = Real.cos (v * y) := by
    intro y
    have h : I * (v : ℂ) * (y : ℂ) = ((v * y : ℝ) : ℂ) * I := by push_cast; ring
    rw [h]
    exact Complex.exp_ofReal_mul_I_re (v * y)
  simp only [h2] at h
  rw [h]
  rfl

theorem PhiK_nonneg' {M : ℝ} (hM : 0 < M) (v : ℝ) : 0 ≤ PhiK M v := by
  unfold PhiK
  positivity

lemma PhiK_le {M : ℝ} (hM : 0 < M) (v : ℝ) : PhiK M v ≤ M * Real.exp (-(1 / 4) * v ^ 2) := by
  unfold PhiK
  have h1 := norm_J_le hM.le v
  have h0 : 0 ≤ ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ := norm_nonneg _
  have h2 : ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have h3 : (1 / M) * ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ^ 2 ≤ M := by
    calc (1 / M) * ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ^ 2
        ≤ (1 / M) * M ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = M := by field_simp
  have he : Real.exp (-v ^ 2 / 4) = Real.exp (-(1 / 4) * v ^ 2) := by
    congr 1; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

theorem PhiK_lower' {M v : ℝ} (hM : 1 ≤ M) (hv : |v| ≤ 1 / M) : M / 6 ≤ PhiK M v := by
  have hM0 : 0 < M := by linarith
  -- lower bound for the real part
  have hcos : ∀ y ∈ Set.Icc (0 : ℝ) M, (1 / 2 : ℝ) ≤ Real.cos (v * y) := by
    intro y hy
    have h1 : |v * y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hy.1]
      calc |v| * y ≤ (1 / M) * M := mul_le_mul hv hy.2 hy.1 (by positivity)
        _ = 1 := by field_simp
    have h2 : (v * y) ^ 2 ≤ 1 := by
      have := abs_le.mp h1
      nlinarith [this.1, this.2]
    have h3 := Real.one_sub_sq_div_two_le_cos (x := v * y)
    linarith
  have hre : M / 2 ≤ ∫ y in (0 : ℝ)..M, Real.cos (v * y) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hM0.le
      (f := fun _ : ℝ => (1 / 2 : ℝ)) (g := fun y : ℝ => Real.cos (v * y))
      (intervalIntegrable_const) ((by fun_prop : Continuous fun y : ℝ => Real.cos (v * y)).intervalIntegrable 0 M)
      hcos
    have hc : ∫ _ in (0 : ℝ)..M, (1 / 2 : ℝ) = M / 2 := by
      rw [intervalIntegral.integral_const]
      simp
      ring
    linarith
  have hnorm : M / 2 ≤ ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ := by
    calc M / 2 ≤ ∫ y in (0 : ℝ)..M, Real.cos (v * y) := hre
      _ = (∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))).re := (re_J M v).symm
      _ ≤ _ := Complex.re_le_norm _
  have hsq : (M / 2) ^ 2 ≤ ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm 2
  have hv2 : v ^ 2 ≤ 1 := by
    have h1 : |v| ≤ 1 := hv.trans (by rw [div_le_one hM0]; exact hM)
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  have hexp : (3 / 4 : ℝ) ≤ Real.exp (-v ^ 2 / 4) := by
    have := Real.add_one_le_exp (-v ^ 2 / 4)
    linarith
  unfold PhiK
  calc M / 6 ≤ (1 / M) * (M / 2) ^ 2 * (3 / 4) := by
        have : (1 / M) * (M / 2) ^ 2 * (3 / 4) = 3 * M / 16 := by field_simp; ring
        rw [this]; linarith
    _ ≤ (1 / M) * ‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ ^ 2 *
          Real.exp (-v ^ 2 / 4) := by
        apply mul_le_mul _ hexp (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem PhiK_continuous' (M : ℝ) : Continuous (PhiK M) := by
  unfold PhiK
  exact (continuous_const.mul ((continuous_J M).norm.pow 2)).mul (by fun_prop)

theorem PhiK_integrable' {M : ℝ} (hM : 0 < M) : Integrable (PhiK M) := by
  have hg : Integrable (fun v : ℝ => M * Real.exp (-(1 / 4) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul M
  refine hg.mono' (PhiK_continuous' M).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (PhiK_nonneg' hM v)]
  exact PhiK_le hM v

/-! ### Fubini with a Gaussian majorant -/

lemma swap_gauss {F : ℝ → ℝ → ℂ} (a b C : ℝ) (hF : Continuous (Function.uncurry F))
    (hbd : ∀ y v, ‖F y v‖ ≤ C * Real.exp (-(1 / 4) * v ^ 2)) :
    ∫ v : ℝ, ∫ y in a..b, F y v = ∫ y in a..b, ∫ v : ℝ, F y v := by
  symm
  apply MeasureTheory.intervalIntegral_integral_swap
  have hg : Integrable (fun v : ℝ => C * Real.exp (-(1 / 4) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  exact (hg.comp_snd (volume.restrict (Set.uIoc a b))).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hbd p.1 p.2)

/-! ### The Gaussian Fourier transform -/

lemma gauss_fourier (w : ℂ) :
    ∫ v : ℝ, Complex.exp (I * w * (v : ℂ)) * Complex.exp (-(1 / 4 : ℂ) * (v : ℂ) ^ 2) =
      2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-w ^ 2) := by
  have hb : 0 < ((1 / 4 : ℂ)).re := by norm_num
  have h := fourierIntegral_gaussian (b := (1 / 4 : ℂ)) hb w
  rw [h]
  have h1 : ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = 2 * (Real.sqrt Real.pi : ℂ) := by
    have h2 : (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have h4 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
    have h5 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, h5, ← Complex.ofReal_cpow h4, ← Real.sqrt_eq_rpow,
      show (4 * Real.pi : ℝ) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    push_cast; ring
  rw [h1]
  congr 2
  ring

/-- The integrand of the Fourier identity after expanding the square of the norm. -/
def gk (s v y y' : ℝ) : ℂ :=
  Complex.exp (I * ((s : ℂ) + (y : ℂ) - (y' : ℂ)) * (v : ℂ)) *
    Complex.exp (-(1 / 4 : ℂ) * (v : ℂ) ^ 2)

lemma norm_gk (s v y y' : ℝ) : ‖gk s v y y'‖ = Real.exp (-(1 / 4) * v ^ 2) := by
  unfold gk
  have h1 : I * ((s : ℂ) + (y : ℂ) - (y' : ℂ)) * (v : ℂ) = (((s + y - y') * v : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : -(1 / 4 : ℂ) * (v : ℂ) ^ 2 = ((-(1 / 4) * v ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, h2, Complex.norm_exp, Complex.ofReal_re, one_mul]

lemma integral_gk (s y y' : ℝ) :
    ∫ v : ℝ, gk s v y y' =
      2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-((s : ℂ) + (y : ℂ) - (y' : ℂ)) ^ 2) := by
  unfold gk
  exact gauss_fourier _

lemma conj_J (M v : ℝ) :
    (starRingEnd ℂ) (∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))) =
      ∫ y in (0 : ℝ)..M, Complex.exp (-(I * (v : ℂ) * (y : ℂ))) := by
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  funext y
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma PhiK_cast (M s v : ℝ) :
    (PhiK M v : ℂ) * Complex.exp (I * (s : ℂ) * (v : ℂ)) =
      (1 / (M : ℂ)) * ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, gk s v y y' := by
  have hJ : ((‖∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))‖ : ℝ) : ℂ) ^ 2 =
      (∫ y in (0 : ℝ)..M, Complex.exp (I * (v : ℂ) * (y : ℂ))) *
        ∫ y' in (0 : ℝ)..M, Complex.exp (-(I * (v : ℂ) * (y' : ℂ))) := by
    rw [← Complex.mul_conj', conj_J]
  have hinner : ∀ y : ℝ, (∫ y' in (0 : ℝ)..M, gk s v y y') =
      Complex.exp (I * (v : ℂ) * (y : ℂ)) *
        (∫ y' in (0 : ℝ)..M, Complex.exp (-(I * (v : ℂ) * (y' : ℂ)))) *
        (Complex.exp (-(1 / 4 : ℂ) * (v : ℂ) ^ 2) * Complex.exp (I * (s : ℂ) * (v : ℂ))) := by
    intro y
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    congr 1
    funext y'
    unfold gk
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have he : Real.exp (-v ^ 2 / 4) = Real.exp (-(1 / 4) * v ^ 2) := by
    congr 1; ring
  have he2 : ((Real.exp (-(1 / 4) * v ^ 2) : ℝ) : ℂ) = Complex.exp (-(1 / 4 : ℂ) * (v : ℂ) ^ 2) := by
    push_cast; ring_nf
  unfold PhiK
  rw [he]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, hJ, he2]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  push_cast
  ring

lemma continuous_gk (s : ℝ) {X : Type*} [TopologicalSpace X] {fv fy fy' : X → ℝ}
    (hv : Continuous fv) (hy : Continuous fy) (hy' : Continuous fy') :
    Continuous fun x : X => gk s (fv x) (fy x) (fy' x) := by
  unfold gk
  fun_prop

theorem PhiK_fourier' {M : ℝ} (hM : 0 < M) (s : ℝ) :
    ∫ v : ℝ, (PhiK M v : ℂ) * Complex.exp (I * (s : ℂ) * (v : ℂ)) =
      2 * Real.pi * phiM M (s : ℂ) := by
  simp_rw [PhiK_cast]
  rw [MeasureTheory.integral_const_mul]
  -- first swap
  have hc1 : Continuous (Function.uncurry fun (y v : ℝ) => ∫ y' in (0 : ℝ)..M, gk s v y y') := by
    show Continuous fun p : ℝ × ℝ => ∫ y' in (0 : ℝ)..M, gk s p.2 p.1 y'
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    show Continuous fun q : (ℝ × ℝ) × ℝ => gk s q.1.2 q.1.1 q.2
    exact continuous_gk s (by fun_prop) (by fun_prop) (by fun_prop)
  have hb1 : ∀ y v : ℝ, ‖∫ y' in (0 : ℝ)..M, gk s v y y'‖ ≤ M * Real.exp (-(1 / 4) * v ^ 2) := by
    intro y v
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := M)
      (C := Real.exp (-(1 / 4) * v ^ 2)) (f := fun y' : ℝ => gk s v y y')
      (fun y' _ => (norm_gk s v y y').le)
    rw [sub_zero, abs_of_pos hM, mul_comm] at h
    exact h
  rw [swap_gauss 0 M M hc1 hb1]
  -- second swap
  have hin : ∀ y : ℝ, ∫ v : ℝ, ∫ y' in (0 : ℝ)..M, gk s v y y' =
      ∫ y' in (0 : ℝ)..M,
        2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-((s : ℂ) + (y : ℂ) - (y' : ℂ)) ^ 2) := by
    intro y
    have hc2 : Continuous (Function.uncurry fun (y' v : ℝ) => gk s v y y') := by
      show Continuous fun p : ℝ × ℝ => gk s p.2 y p.1
      exact continuous_gk s (by fun_prop) (by fun_prop) (by fun_prop)
    have hb2 : ∀ y' v : ℝ, ‖gk s v y y'‖ ≤ 1 * Real.exp (-(1 / 4) * v ^ 2) := by
      intro y' v
      rw [one_mul]
      exact (norm_gk s v y y').le
    rw [swap_gauss 0 M 1 hc2 hb2]
    congr 1
    funext y'
    exact integral_gk s y y'
  simp_rw [hin]
  unfold phiM
  simp_rw [intervalIntegral.integral_const_mul]
  have hpi : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hMne : (M : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact hM.ne'
  have hconst : (2 * (Real.pi : ℂ)) * (1 / ((Real.sqrt Real.pi : ℂ) * (M : ℂ))) =
      (1 / (M : ℂ)) * (2 * (Real.sqrt Real.pi : ℂ)) := by
    rw [hpi]
    field_simp
  have key : ∀ D : ℂ, 1 / (M : ℂ) * (2 * (Real.sqrt Real.pi : ℂ) * D) =
      2 * (Real.pi : ℂ) * (1 / ((Real.sqrt Real.pi : ℂ) * (M : ℂ)) * D) := by
    intro D
    rw [← mul_assoc (2 * (Real.pi : ℂ)), hconst]
    ring
  exact key _

end

end KernelAux

end GouLegendre
