import Mathlib
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

noncomputable section
open MeasureTheory Set Filter Topology
namespace ThetaReflection

def tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
def delta (z : ℂ) := ∑' n : ℕ, (tau (n+1) : ℂ) *
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
def summand (z : ℂ) (u : ℝ) (w : ℤ × ℤ) :=
  if w = (0,0) then (0 : ℝ) else
    Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))
def theta (z : ℂ) (u : ℝ) := ∑' w, summand z u w
def J (z s : ℂ) (u : ℝ) := (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s))
def E (z s : ℂ) := (1 + s * (s-1) * (∫ u : ℝ in Ioi 1, J z s u)) / 2
def dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}
def kernel (s z : ℂ) := ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s
def R (s : ℂ) := (2 : ℂ)^13 * (∫ z in dom, kernel s z)
def growth (c : ℝ) (s : ℂ) := Real.exp (c * (1 + ‖s‖)^2)

lemma dom_meas : MeasurableSet dom := by
  unfold dom
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) Complex.measurable_im).inter
    ((measurableSet_le Complex.measurable_re.abs (measurable_const (a := (1/2 : ℝ)))).inter
      (measurableSet_le (measurable_const (a := (1 : ℝ))) measurable_id.norm))

lemma height {z : ℂ} (hz : z ∈ dom) : 1 / 2 ≤ z.im := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hz.1] at h
  linarith [hz.2.1, hz.2.2]

lemma integrate_entire {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℂ → α → ℂ) (g : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : Integrable g μ) (hm : ∀ s, Measurable (F s))
    (hd : ∀ᵐ a ∂μ, Differentiable ℂ (fun s => F s a))
    (hb : ∀ᵐ a ∂μ, ∀ s, ‖F s a‖ ≤ growth c s * g a) :
    (∀ s, Integrable (F s) μ) ∧ Differentiable ℂ (fun s => ∫ a, F s a ∂μ) ∧
      ∀ s, ‖∫ a, F s a ∂μ‖ ≤ growth c s * ∫ a, g a ∂μ := by
  have hi (s : ℂ) : Integrable (F s) μ :=
    (hg.const_mul (growth c s)).mono' (hm s).aestronglyMeasurable (hb.mono fun _ ha => ha s)
  refine ⟨hi, ?_, fun s => ?_⟩
  · intro s
    let D (z : ℂ) (a : α) := deriv (fun w => F w a) z
    have md : AEStronglyMeasurable (D s) μ := by
      refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
        (f := fun t a => t⁻¹ • (F (s+t) a - F s a)) ?_ ?_
      · intro t
        exact ((measurable_const (a := t⁻¹)).smul ((hm (s+t)).sub (hm s))).aestronglyMeasurable
      · exact hd.mono fun a ha => (ha s).hasDerivAt.tendsto_slope_zero
    let B := Real.exp (c * (1 + (‖s‖ + 2))^2)
    have hD : ∀ᵐ a ∂μ, ∀ z ∈ Metric.ball s 1, ‖D z a‖ ≤ B * g a := by
      filter_upwards [hb, hd] with a ha da
      intro z hz
      have ga : 0 ≤ g a := nonneg_of_mul_nonneg_right
        ((norm_nonneg _).trans (ha s)) (Real.exp_pos _)
      have hball : ∀ w ∈ Metric.sphere z 1, ‖F w a‖ ≤ B * g a := by
        intro w hw
        have nw : ‖w‖ ≤ ‖s‖ + 2 := by
          linarith [norm_sub_norm_le w s, dist_eq_norm w s, dist_triangle w z s, Metric.mem_ball.mp hz,
            Metric.mem_sphere.mp hw]
        apply (ha w).trans
        unfold growth B
        gcongr
      simpa only [D, div_one] using
        (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (f := fun w => F w a)
          one_pos da.diffContOnCl hball)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
      (hi s) md hD (hg.const_mul B)
      (hd.mono fun a ha z _ => (ha z).hasDerivAt)).2.differentiableAt
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hg.const_mul _) (hb.mono fun _ ha => ha s)

lemma delta_meas : Measurable delta := by
  unfold delta
  apply Measurable.tsum
  intro n
  fun_prop

lemma theta_meas : Measurable (fun p : ℂ × ℝ => theta p.1 p.2) := by
  unfold theta
  apply Measurable.tsum
  intro w
  unfold summand
  by_cases h : w = (0,0)
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    fun_prop

lemma joint (s : ℂ) : Measurable (fun p : ℂ × ℝ => J p.1 s p.2) := by
  unfold J
  apply (Complex.measurable_ofReal.comp theta_meas).mul
  fun_prop

lemma kernel_meas (s : ℂ) : Measurable (kernel s) := by
  have h : Measurable (fun z => ∫ u : ℝ in Ioi 1, J z s u) :=
    ((joint s).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (1 : ℝ)))).measurable
  unfold kernel E
  have := delta_meas
  fun_prop

lemma cusp : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ dom, ‖delta z‖ ≤ C * Real.exp (-3 * z.im) := by
  let q := Complex.exp (-1)
  have hq : ‖q‖ < 1 := by simp [q, Complex.norm_exp]
  let a (n : ℕ) := ‖(tau (n+1) : ℂ) * q^(n+1)‖
  have ha : Summable a := by
    have h := (summable_nat_add_iff 1).mpr
      (GoldbachShortDisplacements.frozenPentagonalHasSum q hq).summable.norm
    simpa only [a, tau, Polynomial.coeff_X_mul, Nat.add_sub_cancel] using h
  refine ⟨∑' n, a n, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro z hz
  let f (n : ℕ) := (tau (n+1) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
  have hb (n : ℕ) : ‖f n‖ ≤ a n * Real.exp (-3*z.im) := by
    unfold f a q
    rw [norm_mul, norm_mul, ← Complex.exp_nat_mul, Complex.norm_exp, Complex.norm_exp,
      mul_assoc (‖(tau (n+1) : ℂ)‖), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    simp [Complex.mul_re, Complex.mul_im]
    have h1 : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z.im from hz.1.le)
    have h3 := mul_le_mul_of_nonneg_left
      (show 1 ≤ 2 * Real.pi * z.im by linarith [height hz]) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith [height hz]
  have hs := ha.mul_right (Real.exp (-3*z.im))
  have hf := hs.of_nonneg_of_le (fun n => norm_nonneg (f n)) hb
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum hb hs).trans_eq (tsum_mul_right))

def radius (w : ℤ × ℤ) := ‖![w.1, w.2]‖
def weight (w : ℤ × ℤ) := (radius w ^ 4)⁻¹

lemma weight_sum : Summable weight := by
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
    (EisensteinSeries.summable_one_div_norm_rpow (k := (4 : ℕ)) (by norm_num))
  simpa only [Function.comp_def, finTwoArrowEquiv_symm_apply, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, weight, radius] using! h

lemma radius_eq (w : ℤ × ℤ) : radius w = max |(w.1 : ℝ)| |(w.2 : ℝ)| := by
  simp [radius, EisensteinSeries.norm_eq_max_natAbs]

lemma radius_ge {w : ℤ × ℤ} (hw : w ≠ (0,0)) : 1 ≤ radius w := by
  rw [radius_eq]
  by_cases h : w.1 = 0
  · have hn : w.2 ≠ 0 := fun he => hw (Prod.ext h he)
    exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs hn)
  · exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs h)

lemma quad {z : ℂ} (hz : z ∈ dom) (w : ℤ × ℤ) :
    (radius w)^2 ≤ 2 * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 := by
  let m : ℝ := w.1
  let n : ℝ := w.2
  have hr : radius w ^ 2 ≤ m^2 + n^2 := by
    rw [radius_eq]
    rcases max_choice |m| |n| with h | h <;>
      rw [show max |(w.1 : ℝ)| |(w.2 : ℝ)| = _ from h, sq_abs] <;>
      dsimp [m,n] <;> nlinarith [sq_nonneg (w.1 : ℝ), sq_nonneg (w.2 : ℝ)]
  have h1 : 1 ≤ z.re*z.re + z.im*z.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [hz.2.2]
  have h2 : 0 ≤ m^2 + n^2 + 4*m*n*z.re := by
    rcases le_total 0 (m*n) with h | h
    · nlinarith [sq_nonneg (m-n), mul_le_mul_of_nonneg_left (abs_le.mp hz.2.1).1 h]
    · nlinarith [sq_nonneg (m+n), mul_le_mul_of_nonpos_left (abs_le.mp hz.2.1).2 h]
  apply hr.trans
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
  change m^2 + n^2 ≤ 2 * ((m*z.re+n)*(m*z.re+n) + m*z.im*(m*z.im))
  nlinarith only [h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg m)]

lemma gaussian {y u r : ℝ} (hy : 0 < y) (hu : 0 < u) (hr : 1 ≤ r) :
    Real.exp (-(u*r^2/y)) ≤ 2 * y^2 * (u^2)⁻¹ * (r^4)⁻¹ := by
  have hr' : 0 < r := by linarith
  have h := Real.pow_div_factorial_le_exp (u*r^2/y) (by positivity) 2
  rw [Real.exp_neg]
  calc
    _ ≤ ((u*r^2/y)^2 / (↑(Nat.factorial 2) : ℝ))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr h
    _ = _ := by norm_num [Nat.factorial]; field_simp

lemma term_bound {z : ℂ} (hz : z ∈ dom) {u : ℝ} (hu : 0 < u) (w : ℤ × ℤ) :
    ‖summand z u w‖ ≤ Real.exp (-(u/z.im)/2) * (2*z.im^2*(u^2)⁻¹) * weight w := by
  have hy := hz.1
  unfold summand weight
  split
  · rw [norm_zero]
    have : 0 ≤ radius w := norm_nonneg _
    positivity
  next hw =>
    have hr := radius_ge hw
    have h : (radius w)^2 + 1/2 ≤ Real.pi * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 := by
      nlinarith [quad hz w, mul_le_mul_of_nonneg_right Real.pi_gt_three.le
        (sq_nonneg ‖(w.1 : ℂ)*z + (w.2 : ℂ)‖)]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc (Real.exp _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gaussian hy hu hr) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h hu.le]

def mass := ∑' w, weight w

lemma mass_pos : 0 ≤ mass := by
  apply tsum_nonneg
  intro w
  unfold weight
  positivity

lemma theta_bound {z : ℂ} (hz : z ∈ dom) {u : ℝ} (hu : 0 < u) :
    ‖theta z u‖ ≤ Real.exp (-(u/z.im)/2) * (2*z.im^2*(u^2)⁻¹) * mass := by
  have hs := weight_sum.mul_left (Real.exp (-(u/z.im)/2) * (2*z.im^2*(u^2)⁻¹))
  have hf := hs.of_nonneg_of_le (fun w => norm_nonneg _) (term_bound hz hu)
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_le_tsum (term_bound hz hu) hs).trans_eq (tsum_mul_left))

lemma log_estimate {t X : ℝ} (ht : 0 < t) (hX : 0 ≤ X) :
    Real.log t * X ≤ t / 2 + 2 * X^2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h
  nlinarith [Real.sq_sqrt ht.le, sq_nonneg (Real.sqrt t - 2*X),
    mul_le_mul_of_nonneg_right h hX]

lemma cpow_bound {u y : ℝ} (hu : 1 < u) (hy : 0 < y) (s a : ℂ) (ha : a.re ≤ 1 + ‖s‖) :
    ‖(u : ℂ)^a‖ ≤ Real.exp (u/y/2) * Real.exp y * growth 4 s := by
  have h0 : 0 < u := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Real.rpow_def_of_pos h0, growth,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hx : 0 ≤ 1 + ‖s‖ := by positivity
  have h := log_estimate (div_pos h0 hy) hx
  rw [Real.log_div h0.ne' hy.ne'] at h
  linarith [log_estimate hy hx, mul_le_mul_of_nonneg_left ha (Real.log_nonneg hu.le)]

def coef (z : ℂ) := 4 * mass * z.im^2 * Real.exp z.im
lemma coef_pos (z : ℂ) : 0 ≤ coef z := by
  unfold coef
  have := mass_pos
  positivity

lemma J_bound {z : ℂ} (hz : z ∈ dom) {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖J z s u‖ ≤ growth 4 s * (coef z * (u^2)⁻¹) := by
  have h0 : 0 < u := by linarith
  have h1 := cpow_bound hu hz.1 s (s-1) (by simp; linarith [Complex.re_le_norm s])
  have h2 := cpow_bound hu hz.1 s (-s) (by linarith [Complex.re_le_norm (-s), norm_neg s])
  unfold J
  rw [norm_mul, Complex.norm_real]
  refine (mul_le_mul (theta_bound hz h0)
    ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
    ((norm_nonneg _).trans (theta_bound hz h0))).trans ?_
  rw [neg_div, Real.exp_neg]
  unfold coef
  have he : Real.exp (u/z.im/2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  exact le_of_eq (by ring)

lemma inv_square : IntegrableOn (fun u : ℝ => (u^2)⁻¹) (Ioi 1) ∧
    (∫ u : ℝ in Ioi 1, (u^2)⁻¹) = 1 := by
  have h : (fun u : ℝ => u ^ (-(2 : ℝ))) =ᵐ[volume.restrict (Ioi 1)]
      (fun u => (u^2)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp : 0 ≤ u := le_trans zero_le_one (le_of_lt hu)
    rw [Real.rpow_neg hp, Real.rpow_two]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).congr h
  · rw [← integral_congr_ae h, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num

lemma inner {z : ℂ} (hz : z ∈ dom) :
    Differentiable ℂ (fun s => ∫ u : ℝ in Ioi 1, J z s u) ∧
    ∀ s, ‖∫ u : ℝ in Ioi 1, J z s u‖ ≤ growth 4 s * coef z := by
  have hj (s : ℂ) : Measurable (J z s) := by
    have hm : Measurable (fun u : ℝ => (z,u)) := measurable_prodMk_left
    have h := (joint s).comp hm
    simp only [Function.comp_def] at h
    exact h
  have hd : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)), Differentiable ℂ (fun s => J z s u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := lt_trans zero_lt_one hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    unfold J
    apply Differentiable.const_mul
    exact
      (((differentiable_id.sub (differentiable_const (1 : ℂ))).const_cpow (.inl hu0)).add
        (differentiable_id.neg.const_cpow (.inl hu0)))
  have H := integrate_entire (J z) (fun u : ℝ => coef z * (u^2)⁻¹) 4
    (by norm_num) (inv_square.1.const_mul (coef z)) hj hd
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => J_bound hz hu)
  refine ⟨H.2.1, fun s => ?_⟩
  simpa only [integral_const_mul, inv_square.2, mul_one] using H.2.2 s

lemma growth_pos (c : ℝ) (s : ℂ) : 0 ≤ growth c s := (Real.exp_pos _).le

lemma E_bound {z : ℂ} (hz : z ∈ dom) (s : ℂ) :
    ‖E z s‖ ≤ growth 5 s * (1 + coef z) := by
  have hs : ‖s * (s - 1)‖ ≤ growth 1 s := by
    rw [norm_mul]
    have h : ‖s-1‖ ≤ 1 + ‖s‖ := by
      simpa [add_comm] using norm_sub_le s (1 : ℂ)
    calc
      _ ≤ (1 + ‖s‖)^2 := by
        rw [sq]
        gcongr
        linarith
      _ ≤ growth 1 s := by
        unfold growth
        rw [one_mul]
        linarith [Real.add_one_le_exp ((1 + ‖s‖)^2)]
  have h5 : growth 1 s * growth 4 s = growth 5 s := by
    unfold growth
    rw [← Real.exp_add]
    ring_nf
  have hge : 1 ≤ growth 5 s := Real.one_le_exp_iff.mpr (by positivity)
  unfold E
  rw [norm_div, Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, mul_add (growth 5 s), mul_one, ← h5, mul_assoc]
  exact add_le_add (h5.symm ▸ hge) (mul_le_mul hs ((inner hz).2 s)
    (norm_nonneg _) (growth_pos _ _))

lemma kernel_diff {z : ℂ} (hz : z ∈ dom) : Differentiable ℂ (fun s => kernel s z) := by
  have h := (inner hz).1
  unfold kernel E
  fun_prop

def tail (z : ℂ) := (1 + ‖z‖) ^ (-(4 : ℝ))

lemma tail_int : IntegrableOn tail dom := by
  apply Integrable.integrableOn
  exact integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])

lemma moment {z : ℂ} (hz : z ∈ dom) (n : ℕ) :
    z.im^n * Real.exp (-5*z.im) ≤ (↑(n+4).factorial : ℝ) * tail z := by
  have hy := hz.1
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hy] at h
  have hz' : 1 + ‖z‖ ≤ 5*z.im := by linarith [height hz, hz.2.1]
  unfold tail
  rw [neg_mul, Real.exp_neg, Real.rpow_neg (by positivity),
    show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (5*z.im)^(n+4) := by
      rw [pow_add]
      gcongr
      linarith
    _ ≤ _ := by
      rw [mul_comm (↑(n+4).factorial : ℝ)]
      exact (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp _ (by positivity) _)

def coeff (C : ℝ) :=
  C^2 * ((↑(10+4 : ℕ).factorial : ℝ) + 4*mass*↑(12+4 : ℕ).factorial)

lemma envelope {z : ℂ} (hz : z ∈ dom) (C : ℝ) (_hc : 0 ≤ C)
    (hd : ‖delta z‖ ≤ C * Real.exp (-3*z.im)) :
    (z.im^10 * ‖delta z‖^2) * (1 + coef z) ≤ coeff C * tail z := by
  have hy := hz.1
  have hm := mass_pos
  have hc' := coef_pos z
  have he : Real.exp (-3*z.im)^2 * Real.exp z.im = Real.exp (-5*z.im) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hl : Real.exp (-3*z.im)^2 ≤ Real.exp (-5*z.im) := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    _ ≤ (z.im^10 * (C * Real.exp (-3*z.im))^2) * (1 + coef z) := by gcongr
    _ = C^2 * (z.im^10 * Real.exp (-3*z.im)^2 +
          4*mass*(z.im^12*(Real.exp (-3*z.im)^2 * Real.exp z.im))) := by
      unfold coef
      ring
    _ ≤ C^2 * (↑(10+4 : ℕ).factorial * tail z +
          4*mass*(↑(12+4 : ℕ).factorial * tail z)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ z.im^10)).trans (moment hz 10))
        (mul_le_mul_of_nonneg_left (moment hz 12) (by positivity))) (sq_nonneg C)
    _ = _ := by unfold coeff; ring

lemma kernel_bound {z : ℂ} (hz : z ∈ dom) (C : ℝ) (hc : 0 ≤ C)
    (hd : ‖delta z‖ ≤ C * Real.exp (-3*z.im)) (s : ℂ) :
    ‖kernel s z‖ ≤ growth 5 s * (coeff C * tail z) := by
  have hy := hz.1
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (z.im^10 * ‖delta z‖^2) * (growth 5 s * (1 + coef z)) :=
      mul_le_mul_of_nonneg_left (E_bound hz s) (by positivity)
    _ = growth 5 s * ((z.im^10 * ‖delta z‖^2) * (1 + coef z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (envelope hz C hc hd) (growth_pos _ _)

lemma reflection (s : ℂ) : R (1-s) = R s := by
  have h (z : ℂ) : J z (1-s) = J z s := by
    funext u
    unfold J
    rw [show 1-s-1 = -s by ring, show -(1-s) = s-1 by ring, add_comm]
  have hE (z : ℂ) : E z (1-s) = E z s := by
    unfold E
    rw [h, show (1-s)*(1-s-1) = s*(s-1) by ring]
  unfold R kernel
  simp_rw [hE]

lemma finish :
    (∀ s : ℂ, IntegrableOn (kernel s) dom) ∧
    Differentiable ℂ R ∧ (∀ s : ℂ, R (1-s) = R s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖R s‖ ≤ Real.exp (B * (1 + ‖s‖)^2)) := by
  obtain ⟨C,hc,hd⟩ := cusp
  have H := integrate_entire kernel (fun z => coeff C * tail z) 5 (by norm_num)
    (tail_int.const_mul (coeff C)) kernel_meas
    ((ae_restrict_mem dom_meas).mono fun z hz => kernel_diff hz)
    ((ae_restrict_mem dom_meas).mono fun z hz => kernel_bound hz C hc (hd z hz))
  let A := ‖(2 : ℂ)^13‖ * ∫ z in dom, coeff C * tail z
  refine ⟨H.1, H.2.1.const_mul ((2 : ℂ)^13), reflection, 5 + |A|, by positivity, ?_⟩
  intro s
  rw [R, norm_mul]
  calc
    _ ≤ ‖(2 : ℂ)^13‖ * (growth 5 s * ∫ z in dom, coeff C * tail z) :=
      mul_le_mul_of_nonneg_left (H.2.2 s) (norm_nonneg _)
    _ = growth 5 s * A := by unfold A; ring
    _ ≤ growth 5 s * Real.exp (|A| * (1 + ‖s‖)^2) := by
      apply mul_le_mul_of_nonneg_left _ (growth_pos _ _)
      have h : 1 ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
      linarith [le_abs_self A, mul_le_mul_of_nonneg_left h (abs_nonneg A),
        Real.add_one_le_exp (|A| * (1 + ‖s‖)^2)]
    _ = _ := by rw [growth, ← Real.exp_add, add_mul]

end ThetaReflection
end

theorem Conjectures.Goldbach.Shimura1975ThetaIntegralReflection : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let delta := fun z : ℂ => ∑' n : ℕ, (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
    let theta := fun (z : ℂ) (u : ℝ) => ∑' w : ℤ × ℤ,
      if w = (0,0) then (0 : ℝ) else
        Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))
    let E := fun (z s : ℂ) => (1 + s * (s-1) *
      (∫ u : ℝ in Set.Ioi 1, (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s)))) / 2
    let dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}
    let kernel := fun (s z : ℂ) => ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s
    let R := fun s : ℂ => (2 : ℂ)^13 * (∫ z in dom, kernel s z)
    (∀ s : ℂ, MeasureTheory.IntegrableOn (kernel s) dom) ∧
    Differentiable ℂ R ∧ (∀ s : ℂ, R (1-s) = R s) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ‖R s‖ ≤ Real.exp (B * (1 + ‖s‖)^2))) := by
  exact ThetaReflection.finish
