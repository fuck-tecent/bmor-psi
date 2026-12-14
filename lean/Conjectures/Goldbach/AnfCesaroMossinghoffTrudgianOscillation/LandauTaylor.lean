import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.LandauMellin

/-!
Landau's positivity argument for the Mellin integral. At a real center, evaluating
the Taylor series to the left makes every term of the integrand nonnegative.
Tonelli's theorem then gives absolute convergence at the new point.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace CesOsc.Landau

private theorem integrable_of_pos_series {μ : Measure ℝ} {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hG : ∀ n, Integrable (G n) μ) (hpos : ∀ᵐ t ∂μ, ∀ n, 0 ≤ G n t)
    (hs : Summable (fun n ↦ ∫ t, G n t ∂μ)) (hg : AEStronglyMeasurable g μ)
    (he : ∀ᵐ t ∂μ, HasSum (fun n ↦ G n t) (g t)) : Integrable g μ := by
  have hp (n : ℕ) : 0 ≤ᵐ[μ] G n := hpos.mono fun _ ht ↦ ht n
  have hn : ∀ n, 0 ≤ ∫ t, G n t ∂μ := fun n ↦ integral_nonneg_of_ae (hp n)
  refine ⟨hg,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  calc
    _ = ∫⁻ t, ∑' n, ENNReal.ofReal (G n t) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos, he] with t ht h
      rw [← h.tsum_eq, Real.norm_of_nonneg (tsum_nonneg ht),
        ENNReal.ofReal_tsum_of_nonneg ht h.summable]
    _ = ∑' n, ∫⁻ t, ENNReal.ofReal (G n t) ∂μ :=
      lintegral_tsum (fun n ↦ (hG n).aemeasurable.ennreal_ofReal)
    _ = ENNReal.ofReal (∑' n, ∫ t, G n t ∂μ) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
      exact tsum_congr fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hG n) (hp n)).symm
    _ < ∞ := ENNReal.ofReal_lt_top

def realKer (f : ℝ → ℝ) (x t : ℝ) := t ^ (x - 1) * f t

theorem ker_real (f : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ker f (x : ℂ) t = (realKer f x t : ℂ) := by
  rw [ker, realKer, Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_sub,
    Complex.ofReal_one]

theorem good_real_iff (f : ℝ → ℝ) (x : ℝ) :
    good01 f (x : ℂ) ↔ IntegrableOn (realKer f x) (Ioc 0 1) := by
  constructor
  · intro h
    refine (Integrable.re h).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (ker f x t).re = realKer f x t
    rw [ker_real _ _ ht.1, Complex.ofReal_re]
  · intro h
    refine (Integrable.ofReal (𝕜 := ℂ) h).congr ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ (ker_real f x ht.1).symm

private def term (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) (t : ℝ) :=
  ((y - x) * Real.log t) ^ n / n.factorial * realKer f x t

private theorem term_nonneg {f : ℝ → ℝ} (hp : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ f t)
    {x y : ℝ} (hy : y ≤ x) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ term f x y n t :=
  mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy)
    (Real.log_nonpos ht.1.le ht.2)) n) (Nat.cast_nonneg _))
    (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le (hp t ht))

private theorem term_sum (f : ℝ → ℝ) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ term f x y n t) (realKer f y t) := by
  have h : HasSum (fun n : ℕ ↦ ((y - x) * Real.log t) ^ n / n.factorial)
      (Real.exp ((y - x) * Real.log t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he : Real.exp ((y - x) * Real.log t) * realKer f x t = realKer f y t := by
    rw [mul_comm (y - x), ← Real.rpow_def_of_pos ht, realKer, realKer,
      ← mul_assoc, ← Real.rpow_add ht, show y - x + (x - 1) = y - 1 by ring]
  rw [← he]
  exact h.mul_right _

private theorem term_as_moment (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (term f x y n t : ℂ) =
      ((n.factorial : ℂ)⁻¹ * ((y : ℂ) - (x : ℂ)) ^ n) * ker (moment f n) (x : ℂ) t := by
  rw [ker_real _ _ ht]
  unfold term realKer moment
  push_cast
  rw [mul_pow]
  ring

private theorem term_integrable {f : ℝ → ℝ} {x : ℝ} (y : ℝ) (n : ℕ)
    (h : good01 (moment f n) (x : ℂ)) : IntegrableOn (term f x y n) (Ioc 0 1) := by
  let c : ℂ := (n.factorial : ℂ)⁻¹ * ((y : ℂ) - (x : ℂ)) ^ n
  refine ((Integrable.const_mul h c).re).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change (c * ker (moment f n) x t).re = term f x y n t
  rw [show c * ker (moment f n) x t = (term f x y n t : ℂ) from
    (term_as_moment f x y n ht.1).symm, Complex.ofReal_re]

private theorem term_integral (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) :
    Complex.ofReal (∫ t in Ioc (0 : ℝ) 1, term f x y n t) =
      (n.factorial : ℂ)⁻¹ • ((y : ℂ) - (x : ℂ)) ^ n • mell01 (moment f n) x := by
  rw [← integral_complex_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, mell01,
    ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
    term_as_moment f x y n ht.1)

theorem good_left_of_analytic {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hp : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ f t) {a : ℝ}
    (hg : ∀ z : ℂ, a < z.re → good01 f z) {x y r : ℝ} (hx : a < x) (hy : y ≤ x)
    {F : ℂ → ℂ} (heq : F =ᶠ[𝓝 (x : ℂ)] mell01 f)
    (hd : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (hball : (y : ℂ) ∈ Metric.ball (x : ℂ) r) :
    good01 f (y : ℂ) := by
  have hs : Summable (fun n ↦ ∫ t in Ioc (0 : ℝ) 1, term f x y n t) := by
    refine (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hd hball)).summable.congr ?_
    intro n
    rw [heq.iteratedDeriv_eq n, iterated_mell01 hf hg n hx, ← term_integral]
    exact Complex.ofReal_re _
  rw [good_real_iff]
  refine integrable_of_pos_series
    (fun n ↦ term_integrable y n (good_moment hf hg n x hx))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ term_nonneg hp hy ht)
    hs ?_ ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ term_sum f x y ht.1)
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
  exact (ContinuousOn.rpow_const (p := y - 1) (s := Ioc (0 : ℝ) 1) continuousOn_id (fun _ ht ↦ Or.inl ht.1.ne')).mul
    (hf.mono (fun _ ht ↦ ht.1))

end CesOsc.Landau
