import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Defs

/-!
Auxiliary lemmas for `Kernel.lean`, part 2: the test function `phiM` / `phiR`
(holomorphy, restriction to the real line, pointwise bounds).
-/

namespace GouLegendre

namespace KernelAux

open Complex MeasureTheory

noncomputable section

/-! ### Differentiation under the integral sign on a compact interval -/

lemma hasDerivAt_param_intervalIntegral {F F' : ℂ → ℝ → ℂ} (a b : ℝ)
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ s t, HasDerivAt (fun z => F z t) (F' s t) s) (s₀ : ℂ) :
    HasDerivAt (fun s => ∫ t in a..b, F s t) (∫ t in a..b, F' s₀ t) s₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  have hFs : ∀ s : ℂ, Continuous (F s) := fun s => hF.comp (Continuous.prodMk_right s)
  have hF's : ∀ s : ℂ, Continuous (F' s) := fun s => hF'.comp (Continuous.prodMk_right s)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (F := F) (F' := F') (x₀ := s₀) (s := Metric.closedBall s₀ 1)
    (bound := fun _ => C)
    (Metric.closedBall_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hFs s).aestronglyMeasurable)
    ((hFs s₀).intervalIntegrable a b)
    (hF's s₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht s hs => hC (s, t) ⟨hs, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ s _ => hd s t)
  exact h.2

/-! ### The complex Gaussian integrand -/

/-- The complex integrand. -/
def cg (s : ℂ) (y y' : ℝ) : ℂ := Complex.exp (-(s + (y : ℂ) - (y' : ℂ)) ^ 2)

/-- Its derivative in `s`. -/
def cg' (s : ℂ) (y y' : ℝ) : ℂ :=
  -(2 * (s + (y : ℂ) - (y' : ℂ))) * Complex.exp (-(s + (y : ℂ) - (y' : ℂ)) ^ 2)

lemma continuous_cg {X : Type*} [TopologicalSpace X] {fs : X → ℂ} {fy fy' : X → ℝ}
    (hs : Continuous fs) (hy : Continuous fy) (hy' : Continuous fy') :
    Continuous fun x : X => cg (fs x) (fy x) (fy' x) := by
  unfold cg
  fun_prop

lemma continuous_cg' {X : Type*} [TopologicalSpace X] {fs : X → ℂ} {fy fy' : X → ℝ}
    (hs : Continuous fs) (hy : Continuous fy) (hy' : Continuous fy') :
    Continuous fun x : X => cg' (fs x) (fy x) (fy' x) := by
  unfold cg'
  fun_prop

lemma hasDerivAt_cg (s : ℂ) (y y' : ℝ) :
    HasDerivAt (fun z : ℂ => cg z y y') (cg' s y y') s := by
  unfold cg cg'
  have h1 : HasDerivAt (fun z : ℂ => z + (y : ℂ) - (y' : ℂ)) 1 s :=
    ((hasDerivAt_id s).add_const _).sub_const _
  have h2 := ((h1.fun_pow 2).fun_neg).cexp
  refine h2.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

theorem phiM_differentiable' (M : ℝ) : Differentiable ℂ (phiM M) := by
  have hinner : ∀ (y : ℝ) (s : ℂ),
      HasDerivAt (fun z : ℂ => ∫ y' in (0 : ℝ)..M, cg z y y')
        (∫ y' in (0 : ℝ)..M, cg' s y y') s := by
    intro y s
    refine hasDerivAt_param_intervalIntegral (F := fun z y' => cg z y y')
      (F' := fun z y' => cg' z y y') 0 M ?_ ?_ (fun s y' => hasDerivAt_cg s y y') s
    · show Continuous fun p : ℂ × ℝ => cg p.1 y p.2
      exact continuous_cg (by fun_prop) (by fun_prop) (by fun_prop)
    · show Continuous fun p : ℂ × ℝ => cg' p.1 y p.2
      exact continuous_cg' (by fun_prop) (by fun_prop) (by fun_prop)
  have houter : ∀ s : ℂ,
      HasDerivAt (fun z : ℂ => ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, cg z y y')
        (∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, cg' s y y') s := by
    intro s
    refine hasDerivAt_param_intervalIntegral (F := fun z y => ∫ y' in (0 : ℝ)..M, cg z y y')
      (F' := fun z y => ∫ y' in (0 : ℝ)..M, cg' z y y') 0 M ?_ ?_ (fun s y => hinner y s) s
    · show Continuous fun p : ℂ × ℝ => ∫ y' in (0 : ℝ)..M, cg p.1 p.2 y'
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      show Continuous fun q : (ℂ × ℝ) × ℝ => cg q.1.1 q.1.2 q.2
      exact continuous_cg (by fun_prop) (by fun_prop) (by fun_prop)
    · show Continuous fun p : ℂ × ℝ => ∫ y' in (0 : ℝ)..M, cg' p.1 p.2 y'
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      show Continuous fun q : (ℂ × ℝ) × ℝ => cg' q.1.1 q.1.2 q.2
      exact continuous_cg' (by fun_prop) (by fun_prop) (by fun_prop)
  intro s
  have h := ((houter s).const_mul (1 / ((Real.sqrt Real.pi : ℂ) * (M : ℂ)))).differentiableAt
  exact h

theorem phiM_ofReal' (M s : ℝ) : phiM M (s : ℂ) = (phiR M s : ℂ) := by
  unfold phiM phiR
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 1
  · push_cast
    ring
  · congr 1
    funext y
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    funext y'
    push_cast
    ring_nf

/-! ### The real Gaussian integrand -/

lemma continuous_innerR (M : ℝ) {X : Type*} [TopologicalSpace X] {fs fy : X → ℝ}
    (hs : Continuous fs) (hy : Continuous fy) :
    Continuous fun x : X => ∫ y' in (0 : ℝ)..M, Real.exp (-(fs x + fy x - y') ^ 2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  show Continuous fun q : X × ℝ => Real.exp (-(fs q.1 + fy q.1 - q.2) ^ 2)
  fun_prop

lemma continuous_outerR (M : ℝ) :
    Continuous fun s : ℝ =>
      ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  show Continuous fun p : ℝ × ℝ => ∫ y' in (0 : ℝ)..M, Real.exp (-(p.1 + p.2 - y') ^ 2)
  exact continuous_innerR M (by fun_prop) (by fun_prop)

theorem phiR_continuous' (M : ℝ) : Continuous (phiR M) := by
  unfold phiR
  exact continuous_const.mul (continuous_outerR M)

lemma innerR_nonneg {M : ℝ} (hM : 0 ≤ M) (c : ℝ) :
    0 ≤ ∫ y' in (0 : ℝ)..M, Real.exp (-(c - y') ^ 2) :=
  intervalIntegral.integral_nonneg hM fun _ _ => (Real.exp_pos _).le

theorem phiR_nonneg' {M : ℝ} (hM : 0 < M) (s : ℝ) : 0 ≤ phiR M s := by
  unfold phiR
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hM.le fun y _ => innerR_nonneg hM.le (s + y)

lemma integrable_gauss_shift (c : ℝ) : Integrable fun y' : ℝ => Real.exp (-(c - y') ^ 2) := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_left c
  simpa using h

lemma integral_gauss_shift (c : ℝ) :
    ∫ y' : ℝ, Real.exp (-(c - y') ^ 2) = Real.sqrt Real.pi := by
  have h1 := integral_sub_left_eq_self (fun u : ℝ => Real.exp (-1 * u ^ 2)) volume c
  have h2 := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h1 h2
  rw [h1, h2]

lemma innerR_le_sqrt_pi {M : ℝ} (hM : 0 ≤ M) (c : ℝ) :
    ∫ y' in (0 : ℝ)..M, Real.exp (-(c - y') ^ 2) ≤ Real.sqrt Real.pi := by
  rw [intervalIntegral.integral_of_le hM, ← integral_gauss_shift c]
  exact setIntegral_le_integral (integrable_gauss_shift c)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem phiR_le_one' {M : ℝ} (hM : 0 < M) (s : ℝ) : phiR M s ≤ 1 := by
  unfold phiR
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) ≤
      ∫ _ in (0 : ℝ)..M, Real.sqrt Real.pi := by
    apply intervalIntegral.integral_mono_on hM.le
    · exact (continuous_innerR M (fs := fun _ : ℝ => s) (fy := fun y : ℝ => y)
        continuous_const continuous_id).intervalIntegrable 0 M
    · exact intervalIntegrable_const
    · intro y _
      exact innerR_le_sqrt_pi hM.le (s + y)
  have h2 : ∫ _ in (0 : ℝ)..M, Real.sqrt Real.pi = M * Real.sqrt Real.pi := by
    rw [intervalIntegral.integral_const]
    simp
  rw [h2] at h1
  calc (1 / (Real.sqrt Real.pi * M)) *
        ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2)
      ≤ (1 / (Real.sqrt Real.pi * M)) * (M * Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

lemma sq_ge_of_far {M s y y' : ℝ} (hs : 2 * M ≤ |s|) (hy : y ∈ Set.Icc (0 : ℝ) M)
    (hy' : y' ∈ Set.Icc (0 : ℝ) M) : s ^ 2 / 4 ≤ (s + y - y') ^ 2 := by
  obtain ⟨hy0, hyM⟩ := hy
  obtain ⟨hy'0, hy'M⟩ := hy'
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    have h1 : 0 ≤ s / 2 + (y - y') := by linarith
    have h2 : 0 ≤ 3 * s / 2 + (y - y') := by linarith
    nlinarith [mul_nonneg h1 h2]
  · rw [abs_of_nonpos h] at hs
    have h1 : 0 ≤ -(s / 2 + (y - y')) := by linarith
    have h2 : 0 ≤ -(3 * s / 2 + (y - y')) := by linarith
    nlinarith [mul_nonneg h1 h2]

theorem phiR_tail' {M s : ℝ} (hM : 0 < M) (hs : 2 * M ≤ |s|) :
    phiR M s ≤ M * Real.exp (-s ^ 2 / 4) := by
  unfold phiR
  have hsp : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have hinner : ∀ y ∈ Set.Icc (0 : ℝ) M,
      ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) ≤ M * Real.exp (-s ^ 2 / 4) := by
    intro y hy
    have h1 : ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) ≤
        ∫ _ in (0 : ℝ)..M, Real.exp (-s ^ 2 / 4) := by
      apply intervalIntegral.integral_mono_on hM.le
      · exact (by fun_prop : Continuous fun y' : ℝ =>
          Real.exp (-(s + y - y') ^ 2)).intervalIntegrable 0 M
      · exact intervalIntegrable_const
      · intro y' hy'
        apply Real.exp_le_exp.mpr
        have := sq_ge_of_far hs hy hy'
        linarith
    have h2 : ∫ _ in (0 : ℝ)..M, Real.exp (-s ^ 2 / 4) = M * Real.exp (-s ^ 2 / 4) := by
      rw [intervalIntegral.integral_const]
      simp
    rw [h2] at h1
    exact h1
  have houter : ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) ≤
      M * (M * Real.exp (-s ^ 2 / 4)) := by
    have h1 : ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) ≤
        ∫ _ in (0 : ℝ)..M, M * Real.exp (-s ^ 2 / 4) := by
      apply intervalIntegral.integral_mono_on hM.le
      · exact (continuous_innerR M (fs := fun _ : ℝ => s) (fy := fun y : ℝ => y)
          continuous_const continuous_id).intervalIntegrable 0 M
      · exact intervalIntegrable_const
      · exact hinner
    have h2 : ∫ _ in (0 : ℝ)..M, M * Real.exp (-s ^ 2 / 4) = M * (M * Real.exp (-s ^ 2 / 4)) := by
      rw [intervalIntegral.integral_const]
      simp
    rw [h2] at h1
    exact h1
  have hE : 0 < Real.exp (-s ^ 2 / 4) := Real.exp_pos _
  calc (1 / (Real.sqrt Real.pi * M)) *
        ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2)
      ≤ (1 / (Real.sqrt Real.pi * M)) * (M * (M * Real.exp (-s ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = (M * Real.exp (-s ^ 2 / 4)) / Real.sqrt Real.pi := by field_simp
    _ ≤ M * Real.exp (-s ^ 2 / 4) := div_le_self (by positivity) hsp

/-! ### The norm bound on horizontal lines -/

lemma norm_cgauss (s b y y' : ℝ) :
    ‖Complex.exp (-((s : ℂ) + (b : ℂ) * I + (y : ℂ) - (y' : ℂ)) ^ 2)‖ =
      Real.exp (b ^ 2) * Real.exp (-(s + y - y') ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [sq, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, Complex.I_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, Complex.I_im]
  ring

theorem phiM_norm_le' {M : ℝ} (hM : 0 < M) (s b : ℝ) :
    ‖phiM M ((s : ℂ) + (b : ℂ) * I)‖ ≤ Real.exp (b ^ 2) * phiR M s := by
  unfold phiM phiR
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpre : ‖(1 / ((Real.sqrt Real.pi : ℂ) * (M : ℂ)))‖ = 1 / (Real.sqrt Real.pi * M) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hsp.le, Real.norm_of_nonneg hM.le]
  have hinner : ∀ y : ℝ,
      ‖∫ y' in (0 : ℝ)..M, Complex.exp (-((s : ℂ) + (b : ℂ) * I + (y : ℂ) - (y' : ℂ)) ^ 2)‖ ≤
        Real.exp (b ^ 2) * ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) := by
    intro y
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le hM.le
    · exact Filter.Eventually.of_forall fun y' _ => (norm_cgauss s b y y').le
    · exact (by fun_prop : Continuous fun y' : ℝ =>
        Real.exp (b ^ 2) * Real.exp (-(s + y - y') ^ 2)).intervalIntegrable 0 M
  have houter :
      ‖∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M,
          Complex.exp (-((s : ℂ) + (b : ℂ) * I + (y : ℂ) - (y' : ℂ)) ^ 2)‖ ≤
        Real.exp (b ^ 2) *
          ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le hM.le
    · exact Filter.Eventually.of_forall fun y _ => hinner y
    · exact (continuous_const.mul (continuous_innerR M (fs := fun _ : ℝ => s)
        (fy := fun y : ℝ => y) continuous_const continuous_id)).intervalIntegrable 0 M
  rw [norm_mul, hpre]
  calc (1 / (Real.sqrt Real.pi * M)) *
        ‖∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M,
          Complex.exp (-((s : ℂ) + (b : ℂ) * I + (y : ℂ) - (y' : ℂ)) ^ 2)‖
      ≤ (1 / (Real.sqrt Real.pi * M)) * (Real.exp (b ^ 2) *
          ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = Real.exp (b ^ 2) * ((1 / (Real.sqrt Real.pi * M)) *
          ∫ y in (0 : ℝ)..M, ∫ y' in (0 : ℝ)..M, Real.exp (-(s + y - y') ^ 2)) := by ring

end

end KernelAux

end GouLegendre
