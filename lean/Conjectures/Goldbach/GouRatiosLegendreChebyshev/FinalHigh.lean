import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalDefs
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.ZetaBounds

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

namespace FH

/-- The point `d + i t` on the vertical line. -/
def zc (d t : ℝ) : ℂ := (d : ℂ) + (t : ℂ) * I

lemma zc_continuous (d : ℝ) : Continuous (zc d) := by
  unfold zc
  fun_prop

lemma zc_re (d t : ℝ) : (zc d t).re = d := by simp [zc]

lemma zc_im (d t : ℝ) : (zc d t).im = t := by simp [zc]

lemma zc_ne_zero {d : ℝ} (hd : 0 < d) (t : ℝ) : zc d t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [zc_re, Complex.zero_re] at h'
  linarith

lemma zc_add_one_ne_zero {d : ℝ} (hd : 0 < d) (t : ℝ) : zc d t + 1 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [Complex.add_re, zc_re, Complex.one_re, Complex.zero_re] at h'
  linarith

lemma le_norm_zc (d t : ℝ) : t ≤ ‖zc d t‖ := by
  have h := Complex.abs_im_le_norm (zc d t)
  rw [zc_im] at h
  exact (le_abs_self t).trans h

/-- The kernel in exponential coordinates: `exp ((d+1) v)` times the integrand of `Bfun`. -/
def K (d v t : ℝ) : ℂ :=
  ((Real.exp ((d + 1) * v) : ℝ) : ℂ) *
    (Zl ((d : ℂ) + (t : ℂ) * I) * Complex.exp (I * (t : ℂ) * (v : ℂ)))

lemma K_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    Continuous (fun p : ℝ × ℝ => K d p.1 p.2) := by
  have hZ : Continuous fun p : ℝ × ℝ => Zl ((d : ℂ) + (p.2 : ℂ) * I) :=
    (Zl_line_continuous hRH hd hd1).comp continuous_snd
  have h1 : Continuous fun p : ℝ × ℝ => ((Real.exp ((d + 1) * p.1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ => Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ)) := by
    fun_prop
  exact h1.mul (hZ.mul h2)

lemma K_continuous_swap (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    Continuous (Function.uncurry fun (t v : ℝ) => K d v t) := by
  have h : Continuous fun p : ℝ × ℝ => K d p.2 p.1 := by
    have hZ : Continuous fun p : ℝ × ℝ => Zl ((d : ℂ) + (p.1 : ℂ) * I) :=
      (Zl_line_continuous hRH hd hd1).comp continuous_fst
    have h1 : Continuous fun p : ℝ × ℝ => ((Real.exp ((d + 1) * p.2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ => Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ)) := by
      fun_prop
    exact h1.mul (hZ.mul h2)
  rw [Function.uncurry_def]
  exact h

lemma K_eq (d v t : ℝ) :
    K d v t = Zl (zc d t) * Complex.exp ((zc d t + 1) * (v : ℂ)) := by
  unfold K zc
  rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The inner integral of the kernel over the logarithmic window. -/
def E (d L₁ L₂ t : ℝ) : ℂ := ∫ v in L₁..L₂, K d v t

lemma E_eq {d : ℝ} (hd : 0 < d) (L₁ L₂ t : ℝ) :
    E d L₁ L₂ t = Zl (zc d t) *
      ((Complex.exp ((zc d t + 1) * (L₂ : ℂ)) - Complex.exp ((zc d t + 1) * (L₁ : ℂ))) /
        (zc d t + 1)) := by
  unfold E
  simp_rw [K_eq]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (zc_add_one_ne_zero hd t)]

lemma cpow_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le, mul_comm]

lemma explicit_eq {d x : ℝ} (hx : 0 < x) (t : ℝ) :
    explicitIntegrand d x t =
      Zl (zc d t) * Complex.exp ((zc d t + 1) * (Real.log x : ℂ)) /
        (zc d t * (zc d t + 1)) := by
  unfold explicitIntegrand zc
  rw [cpow_eq_exp hx]

lemma d1E_eq {d b Θ : ℝ} (hd : 0 < d) (hb : 0 < b) (hΘ : 0 < Θ) (t : ℝ) :
    d1E d b Θ t = (zc d t)⁻¹ * E d (Real.log b) (Real.log (b + Θ)) t := by
  have hz := zc_ne_zero hd t
  have hz1 := zc_add_one_ne_zero hd t
  rw [E_eq hd, d1E, explicit_eq (by linarith : 0 < b + Θ), explicit_eq hb]
  field_simp

lemma E_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (L₁ L₂ : ℝ) : Continuous (E d L₁ L₂) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (t v : ℝ) => K d v t) (K_continuous_swap hRH hd hd1) L₁ L₂

lemma integral_E_eq (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (L₁ L₂ H₁ t : ℝ) :
    ∫ x in H₁..t, E d L₁ L₂ x =
      ∫ v in L₁..L₂, ((Real.exp ((d + 1) * v) : ℝ) : ℂ) * Bfun d H₁ t v := by
  unfold E
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · refine intervalIntegral.integral_congr fun v _ => ?_
    show ∫ x in H₁..t, K d v x = _ * Bfun d H₁ t v
    unfold K Bfun
    rw [intervalIntegral.integral_const_mul]
  · have h := K_continuous_swap hRH hd hd1
    exact (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

lemma Bfun_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (H₁ t : ℝ) : Continuous fun v : ℝ => Bfun d H₁ t v := by
  have hZ : Continuous fun p : ℝ × ℝ => Zl ((d : ℂ) + (p.2 : ℂ) * I) :=
    (Zl_line_continuous hRH hd hd1).comp continuous_snd
  have h2 : Continuous fun p : ℝ × ℝ => Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ)) := by
    fun_prop
  have h : Continuous (Function.uncurry fun (v x : ℝ) =>
      Zl ((d : ℂ) + (x : ℂ) * I) * Complex.exp (I * (x : ℂ) * (v : ℂ))) := hZ.mul h2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h H₁ t

lemma quad_alg {A B W : ℝ} (hW : 0 < W) (key : ∀ m : ℝ, 0 ≤ B - 2 * m * A + m ^ 2 * W) :
    A ^ 2 ≤ W * B := by
  have h := key (A / W)
  have e : B - 2 * (A / W) * A + (A / W) ^ 2 * W = B - A ^ 2 / W := by
    field_simp
    ring
  rw [e] at h
  have h2 : A ^ 2 / W ≤ B := by linarith
  rw [div_le_iff₀ hW] at h2
  linarith

/-- Cauchy–Schwarz with the weight `exp`. -/
lemma weighted_cs {f : ℝ → ℝ} (hf : Continuous f) {L₁ L₂ : ℝ} (hL : L₁ < L₂) :
    (∫ v in L₁..L₂, Real.exp v * f v) ^ 2 ≤
      (Real.exp L₂ - Real.exp L₁) * ∫ v in L₁..L₂, Real.exp v * f v ^ 2 := by
  have hW : 0 < Real.exp L₂ - Real.exp L₁ := sub_pos.mpr (Real.exp_lt_exp.mpr hL)
  refine quad_alg hW fun m => ?_
  have h1 : ∫ v in L₁..L₂, Real.exp v * (f v - m) ^ 2 =
      (∫ v in L₁..L₂, Real.exp v * f v ^ 2) - 2 * m * (∫ v in L₁..L₂, Real.exp v * f v) +
        m ^ 2 * (Real.exp L₂ - Real.exp L₁) := by
    have i1 : IntervalIntegrable (fun v => Real.exp v * f v ^ 2) volume L₁ L₂ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun v => 2 * m * (Real.exp v * f v)) volume L₁ L₂ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun v => m ^ 2 * Real.exp v) volume L₁ L₂ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have e : ∀ v, Real.exp v * (f v - m) ^ 2 =
        Real.exp v * f v ^ 2 - 2 * m * (Real.exp v * f v) + m ^ 2 * Real.exp v := by
      intro v
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_exp]
  rw [← h1]
  exact intervalIntegral.integral_nonneg hL.le fun v _ => by positivity

lemma weight_bound {d b Θ Q : ℝ} (hd : 0 < d) (hb : 0 < b) (hΘ : 0 < Θ) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ v, 0 ≤ g v)
    (hQ : ∫ v in (Real.log b)..(Real.log (b + Θ)), g v ^ 2 ≤ Q) :
    ∫ v in (Real.log b)..(Real.log (b + Θ)), Real.exp ((d + 1) * v) * g v ≤
      (b + Θ) ^ d * Real.sqrt (Θ * ((b + Θ) * Q)) := by
  have hbΘ : 0 < b + Θ := by linarith
  have hL : Real.log b < Real.log (b + Θ) := Real.log_lt_log hb (by linarith)
  have hW : Real.exp (Real.log (b + Θ)) - Real.exp (Real.log b) = Θ := by
    rw [Real.exp_log hbΘ, Real.exp_log hb]
    ring
  have h1 : ∫ v in (Real.log b)..(Real.log (b + Θ)), Real.exp ((d + 1) * v) * g v ≤
      ∫ v in (Real.log b)..(Real.log (b + Θ)), (b + Θ) ^ d * (Real.exp v * g v) := by
    refine intervalIntegral.integral_mono_on hL.le ?_ ?_ fun v hv => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have e1 : Real.exp ((d + 1) * v) = Real.exp (d * v) * Real.exp v := by
        rw [← Real.exp_add]
        ring_nf
      have e2 : Real.exp (d * v) ≤ (b + Θ) ^ d := by
        rw [Real.rpow_def_of_pos hbΘ]
        apply Real.exp_le_exp.mpr
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hv.2 hd.le
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_right e2 (mul_nonneg (Real.exp_pos v).le (hg0 v))
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := weighted_cs hg hL
  rw [hW] at h2
  have h3 : ∫ v in (Real.log b)..(Real.log (b + Θ)), Real.exp v * g v ^ 2 ≤ (b + Θ) * Q := by
    have h4 : ∫ v in (Real.log b)..(Real.log (b + Θ)), Real.exp v * g v ^ 2 ≤
        ∫ v in (Real.log b)..(Real.log (b + Θ)), (b + Θ) * g v ^ 2 := by
      refine intervalIntegral.integral_mono_on hL.le ?_ ?_ fun v hv => ?_
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · have e3 : Real.exp v ≤ b + Θ := by
          calc Real.exp v ≤ Real.exp (Real.log (b + Θ)) := Real.exp_le_exp.mpr hv.2
            _ = b + Θ := Real.exp_log hbΘ
        exact mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left hQ hbΘ.le)
  have h5 : (∫ v in (Real.log b)..(Real.log (b + Θ)), Real.exp v * g v) ^ 2 ≤
      Θ * ((b + Θ) * Q) := h2.trans (mul_le_mul_of_nonneg_left h3 hΘ.le)
  have h6 : ∫ v in (Real.log b)..(Real.log (b + Θ)), Real.exp v * g v ≤
      Real.sqrt (Θ * ((b + Θ) * Q)) := (le_abs_self _).trans (Real.abs_le_sqrt h5)
  exact h1.trans (mul_le_mul_of_nonneg_left h6 (by positivity))

lemma Phi_bound (hRH : RiemannHypothesis) {d b Θ H₁ t Q : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hb : 0 < b) (hΘ : 0 < Θ)
    (hQ : ∫ v in (Real.log b)..(Real.log (b + Θ)), ‖Bfun d H₁ t v‖ ^ 2 ≤ Q) :
    ‖∫ x in H₁..t, E d (Real.log b) (Real.log (b + Θ)) x‖ ≤
      (b + Θ) ^ d * Real.sqrt (Θ * ((b + Θ) * Q)) := by
  have hL : Real.log b ≤ Real.log (b + Θ) := Real.log_le_log hb (by linarith)
  rw [integral_E_eq hRH hd hd1]
  refine (intervalIntegral.norm_integral_le_integral_norm hL).trans ?_
  have hB := Bfun_continuous hRH hd hd1 H₁ t
  have e : ∀ v : ℝ, ‖((Real.exp ((d + 1) * v) : ℝ) : ℂ) * Bfun d H₁ t v‖ =
      Real.exp ((d + 1) * v) * ‖Bfun d H₁ t v‖ := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp_rw [e]
  exact weight_bound (by linarith) hb hΘ hB.norm (fun v => norm_nonneg _) hQ

lemma hasDerivAt_inv_zc {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (zc d t)⁻¹) (-I / (zc d t) ^ 2) t := by
  have h : HasDerivAt (fun t : ℝ => zc d t) I t := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa [zc] using (h0.mul_const I).const_add (d : ℂ)
  exact h.inv (zc_ne_zero hd t)

lemma integral_div_sq {M H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (h12 : H₁ ≤ H₂) :
    IntervalIntegrable (fun t : ℝ => M / t ^ 2) volume H₁ H₂ ∧
      ∫ t in H₁..H₂, M / t ^ 2 = M / H₁ - M / H₂ := by
  have hpos : ∀ t ∈ Set.uIcc H₁ H₂, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le h12] at ht
    linarith [ht.1]
  have hint : IntervalIntegrable (fun t : ℝ => M / t ^ 2) volume H₁ H₂ := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
      fun t ht => pow_ne_zero 2 (hpos t ht).ne'
  refine ⟨hint, ?_⟩
  have hderiv : ∀ t ∈ Set.uIcc H₁ H₂, HasDerivAt (fun t : ℝ => -M / t) (M / t ^ 2) t := by
    intro t ht
    have h := (hasDerivAt_inv (hpos t ht).ne').const_mul (-M)
    convert h using 1
    · funext y
      rw [div_eq_mul_inv]
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Abel summation against `1/(d+it)`, with a uniform bound on the primitive. -/
lemma ibp_bound {d H₁ H₂ M : ℝ} (hd : 0 < d) (hH₁ : 1 ≤ H₁) (h12 : H₁ ≤ H₂)
    {F : ℝ → ℂ} (hF : Continuous F)
    (hb : ∀ t ∈ Set.Icc H₁ H₂, ‖∫ x in H₁..t, F x‖ ≤ M) :
    ‖∫ t in H₁..H₂, (zc d t)⁻¹ * F t‖ ≤ M / H₁ := by
  have hH₁pos : 0 < H₁ := by linarith
  have hH₂pos : 0 < H₂ := by linarith
  have hu'c : Continuous fun t : ℝ => -I / (zc d t) ^ 2 :=
    Continuous.div (f := fun _ : ℝ => -I) (g := fun t : ℝ => zc d t ^ 2) continuous_const
      ((zc_continuous d).pow 2) (fun t => pow_ne_zero 2 (zc_ne_zero hd t))
  have hibp : ∫ t in H₁..H₂, (zc d t)⁻¹ * F t =
      (zc d H₂)⁻¹ * (∫ x in H₁..H₂, F x) - (zc d H₁)⁻¹ * (∫ x in H₁..H₁, F x) -
        ∫ t in H₁..H₂, (-I / (zc d t) ^ 2) * ∫ x in H₁..t, F x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (zc d t)⁻¹) (v := fun t : ℝ => ∫ x in H₁..t, F x)
      (u' := fun t : ℝ => -I / (zc d t) ^ 2) (v' := F)
      (fun t _ => hasDerivAt_inv_zc hd t)
      (fun t _ => (hF.integral_hasStrictDerivAt H₁ t).hasDerivAt)
      (hu'c.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
  rw [hibp, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hT1 : ‖(zc d H₂)⁻¹ * ∫ x in H₁..H₂, F x‖ ≤ M / H₂ := by
    rw [norm_mul, norm_inv, div_eq_inv_mul]
    have h1 := hb H₂ ⟨h12, le_refl _⟩
    have hz : H₂ ≤ ‖zc d H₂‖ := le_norm_zc d H₂
    gcongr
  have hT2 : ‖∫ t in H₁..H₂, (-I / (zc d t) ^ 2) * ∫ x in H₁..t, F x‖ ≤ M / H₁ - M / H₂ := by
    obtain ⟨hint, hval⟩ := integral_div_sq (M := M) hH₁pos h12
    rw [← hval]
    refine intervalIntegral.norm_integral_le_of_norm_le h12
      (Filter.Eventually.of_forall fun t ht => ?_) hint
    have htpos : 0 < t := by linarith [ht.1]
    have h1 := hb t ⟨ht.1.le, ht.2⟩
    have hz : t ≤ ‖zc d t‖ := le_norm_zc d t
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, norm_pow]
    calc 1 / ‖zc d t‖ ^ 2 * ‖∫ x in H₁..t, F x‖ ≤ 1 / t ^ 2 * M := by gcongr
      _ = M / t ^ 2 := by ring
  calc ‖(zc d H₂)⁻¹ * (∫ x in H₁..H₂, F x) -
        ∫ t in H₁..H₂, (-I / (zc d t) ^ 2) * ∫ x in H₁..t, F x‖
      ≤ ‖(zc d H₂)⁻¹ * ∫ x in H₁..H₂, F x‖ +
        ‖∫ t in H₁..H₂, (-I / (zc d t) ^ 2) * ∫ x in H₁..t, F x‖ := norm_sub_le _ _
    _ ≤ M / H₂ + (M / H₁ - M / H₂) := add_le_add hT1 hT2
    _ = M / H₁ := by ring

end FH

/-- High form of a block: one endpoint ramp, Abel summation in `t` against `1/(d+it)`,
controlled by the mean squares of the sub-block transforms over the ramp window. -/
theorem high_block (hRH : RiemannHypothesis) {d b Θ H₁ H₂ Q : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hb : 0 < b) (hΘ : 0 < Θ) (hH₁ : 1 ≤ H₁) (h12 : H₁ ≤ H₂)
    (hQ : ∀ t ∈ Set.Icc H₁ H₂,
      ∫ v in (Real.log b)..(Real.log (b + Θ)), ‖Bfun d H₁ t v‖ ^ 2 ≤ Q) :
    ‖∫ t in H₁..H₂, d1E d b Θ t‖ ≤ (b + Θ) ^ d * Real.sqrt (Θ * ((b + Θ) * Q)) / H₁ := by
  have hd0 : 0 < d := by linarith
  have e : ∀ t : ℝ, d1E d b Θ t =
      (FH.zc d t)⁻¹ * FH.E d (Real.log b) (Real.log (b + Θ)) t :=
    fun t => FH.d1E_eq hd0 hb hΘ t
  simp_rw [e]
  exact FH.ibp_bound hd0 hH₁ h12 (FH.E_continuous hRH hd hd1 _ _)
    fun t ht => FH.Phi_bound hRH hd hd1 hb hΘ (hQ t ht)

end

end GouLegendre
