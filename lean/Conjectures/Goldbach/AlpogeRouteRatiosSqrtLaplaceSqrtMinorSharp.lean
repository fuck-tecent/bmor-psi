import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceCauchyDifference
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceExpMinorSharp

open MeasureTheory Set Real Metric GoldbachDensity GoldbachDensityCircle AddCircle

-- The integral representation and its domination are adapted from the published
-- AlpogeRouteRatiosSqrtLaplaceSqrtMinorArc proof at 7c4584c12197bb088088c5bfd0ebfb52f4459574.
namespace Kepler.LaplaceMinorSharp

private noncomputable def damped (X : ℝ) (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n * exp (-(n : ℝ)/X)

private theorem damped_nonneg (X : ℝ) (n : ℕ) : 0 ≤ damped X n := by
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (exp_pos _).le

private theorem damped_summable {X : ℝ} (hX : 1 ≤ X) : Summable (damped X) := by
  change Summable (fun n => damped X n)
  simpa only [damped_norm, damped] using mangoldtWeight_summable hX

private theorem damped_le_of_scale {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (n : ℕ) :
    damped X n ≤ damped Y n := by
  unfold damped
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  apply exp_le_exp.mpr
  simp only [neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX hXY

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2*π*x : ℝ) : ℂ)*Complex.I)
private noncomputable def mode (X t : ℝ) (n : ℕ) : ℂ := (damped X n : ℂ)*phase (t*n)
private noncomputable def expSeries (X t : ℝ) : ℂ := ∑' n, mode X t n
private noncomputable def rootSeries (X t : ℝ) : ℂ :=
  ∑' n : ℕ, (sqrt ((n:ℝ)/X) : ℂ)*mode X t n

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem norm_mode (X t : ℝ) (n : ℕ) : ‖mode X t n‖ = damped X n := by
  rw [mode, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (damped_nonneg _ _)]

private theorem mode_summable {X Z t : ℝ} (hX : 0 < X) (hXZ : X ≤ Z) (hZ : 1 ≤ Z) :
    Summable (mode X t) :=
  (damped_summable hZ).of_norm_bounded fun n => by
    rw [norm_mode]
    exact damped_le_of_scale hX hXZ n

private theorem mode_sub {X t v : ℝ} (hX : 0 < X) (hv : 0 ≤ v) (n : ℕ) :
    mode X t n - mode (X/(1+v)) t n =
      mode X t n * ((1-exp (-((n:ℝ)/X)*v) : ℝ) : ℂ) := by
  have he : -(n : ℝ)/(X/(1+v)) = -(n : ℝ)/X + -((n:ℝ)/X)*v := by
    have hv1 : 1 + v ≠ 0 := by linarith
    field_simp [ne_of_gt hX, hv1]
    ring
  simp only [mode, damped, he, exp_add]
  push_cast
  ring

private theorem mul_damped_le (X : ℝ) (n : ℕ) :
    ((n:ℝ)/X)*damped X n ≤ 2*damped (2*X) n := by
  let u := (n : ℝ)/X
  have hu : u ≤ 2*exp (u/2) := by linarith [add_one_le_exp (u/2)]
  have h := mul_le_mul_of_nonneg_right hu (exp_pos (-u)).le
  have he : exp (u/2)*exp (-u) = exp (-(n : ℝ)/(2*X)) := by
    rw [← exp_add]
    congr 1
    dsimp [u]
    ring
  rw [mul_assoc, he] at h
  calc
    _ = ArithmeticFunction.vonMangoldt n*(u*exp (-u)) := by dsimp [damped,u]; rw [neg_div]; ring
    _ ≤ ArithmeticFunction.vonMangoldt n*(2*exp (-(n:ℝ)/(2*X))) := mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by unfold damped; ring

private theorem sqrt_mul_damped_le {X : ℝ} (hX : 0 < X) (n : ℕ) :
    sqrt ((n:ℝ)/X)*damped X n ≤ 3*damped (2*X) n := by
  have hu : 0 ≤ (n:ℝ)/X := by positivity
  have hs : sqrt ((n:ℝ)/X) ≤ 1+(n:ℝ)/X := by
    nlinarith [sq_sqrt hu, sq_nonneg (sqrt ((n:ℝ)/X) - 1)]
  calc
    _ ≤ (1+(n:ℝ)/X)*damped X n := mul_le_mul_of_nonneg_right hs (damped_nonneg _ _)
    _ ≤ _ := by
      rw [add_mul, one_mul]
      linarith [damped_le_of_scale hX (by linarith : X ≤ 2*X) n, mul_damped_le X n]

private noncomputable def integrand (X t : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  mode X t n * (((1-exp (-((n:ℝ)/X)*v))*v^(-3/2 : ℝ) : ℝ) : ℂ)

private theorem integral_representation {X t : ℝ} (hX : 1 ≤ X) :
    (∫ v in Ioi (0:ℝ), ((v^(-3/2 : ℝ) : ℝ) : ℂ) *
      (expSeries X t - expSeries (X/(1+v)) t)) =
      ((2*sqrt π : ℝ) : ℂ)*rootSeries X t := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hX' : 0 < X := by linarith
  have hk (n : ℕ) := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel
    ((n:ℝ)/X) (by positivity)
  have hI (n : ℕ) : Integrable (integrand X t n) μ :=
    (hk n).1.ofReal.const_mul _
  have hEval (n : ℕ) : (∫ v, integrand X t n v ∂μ) =
      ((2*sqrt π : ℝ) : ℂ)*((sqrt ((n:ℝ)/X) : ℂ)*mode X t n) := by
    simp only [integrand, MeasureTheory.integral_const_mul, integral_complex_ofReal, μ]
    rw [(hk n).2]
    push_cast
    ring
  have hNorm (n : ℕ) : (∫ v, ‖integrand X t n v‖ ∂μ) =
      (2*sqrt π)*(sqrt ((n:ℝ)/X)*damped X n) := by
    have e : (fun v => ‖integrand X t n v‖) =ᵐ[μ] fun v =>
        damped X n * ((1-exp (-((n:ℝ)/X)*v))*v^(-3/2 : ℝ)) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with v hv
      have hv' : 0 < v := hv
      have hh : 0 ≤ 1-exp (-((n:ℝ)/X)*v) :=
        sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) hv'.le))
      rw [integrand, norm_mul, norm_mode, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hh (rpow_nonneg hv'.le _))]
    rw [integral_congr_ae e, MeasureTheory.integral_const_mul]
    change damped X n * (∫ v in Ioi (0:ℝ), (1-exp (-((n:ℝ)/X)*v))*v^(-3/2 : ℝ)) = _
    rw [(hk n).2]
    ring
  have hSum : Summable (fun n => ∫ v, ‖integrand X t n v‖ ∂μ) := by
    simp_rw [hNorm]
    apply Summable.mul_left
    exact ((damped_summable (by linarith : 1 ≤ 2*X)).mul_left 3).of_nonneg_of_le
      (fun n => mul_nonneg (sqrt_nonneg _) (damped_nonneg _ _)) (sqrt_mul_damped_le hX')
  have hEQ : ∀ᵐ v ∂μ, (∑' n, integrand X t n v) =
      ((v^(-3/2 : ℝ) : ℝ) : ℂ) * (expSeries X t - expSeries (X/(1+v)) t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have hscale : X/(1+v) ≤ X := div_le_self hX'.le (by linarith)
    unfold expSeries
    rw [← (mode_summable hX' le_rfl hX).tsum_sub (mode_summable (by positivity) hscale hX),
      ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [mode_sub hX' hv'.le]
    unfold integrand
    push_cast
    ring
  change (∫ v, ((v^(-3/2 : ℝ) : ℝ) : ℂ) *
    (expSeries X t - expSeries (X/(1+v)) t) ∂μ) = _
  rw [← integral_congr_ae hEQ, ← integral_tsum_of_summable_integral_norm hI hSum]
  simp_rw [hEval]
  rw [tsum_mul_left]
  rfl


private theorem splitIntegral {g : ℝ → ℂ} (hg : Measurable g) {δ A B : ℝ}
    (hδ : 0 < δ) (hsmall : ∀ v ∈ Ioc 0 δ, ‖g v‖ ≤ A*v)
    (hlarge : ∀ v ∈ Ioi δ, ‖g v‖ ≤ B) :
    ‖∫ v in Ioi (0 : ℝ), ((v^(-3/2 : ℝ) : ℝ) : ℂ)*g v‖ ≤
      2*A*sqrt δ + 2*B/(sqrt δ) := by
  let f : ℝ → ℂ := fun v => ((v^(-3/2 : ℝ) : ℝ) : ℂ)*g v
  have hmeas : Measurable f := by dsimp only [f]; fun_prop
  have h1 : IntegrableOn (fun v : ℝ => A*v^(-(1/2) : ℝ)) (Ioc 0 δ) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=δ)
      (by norm_num : (-1:ℝ) < -(1/2))).1.const_mul _)
  have h2 : IntegrableOn (fun v : ℝ => B*v^(-3/2 : ℝ)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2 : ℝ) < -1) hδ).const_mul _
  have hb1 : ∀ᵐ v ∂volume.restrict (Ioc 0 δ), ‖f v‖ ≤ A*v^(-(1/2) : ℝ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 δ) measurableSet_Ioc] with v hv
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg hv.1.le _)]
    calc
      _ ≤ v^(-3/2 : ℝ)*(A*v) := mul_le_mul_of_nonneg_left (hsmall v hv) (rpow_nonneg hv.1.le _)
      _ = A*v^(-(1/2) : ℝ) := by
        rw [show (-(1/2) : ℝ) = -3/2 + 1 by norm_num, rpow_add hv.1, rpow_one]
        ring
  have hb2 : ∀ᵐ v ∂volume.restrict (Ioi δ), ‖f v‖ ≤ B*v^(-3/2 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi δ) measurableSet_Ioi] with v hv
    have hv0 := hδ.trans hv
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg hv0.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hlarge v hv) (rpow_nonneg hv0.le _)
  have hI1 : IntegrableOn f (Ioc 0 δ) := h1.mono' hmeas.aestronglyMeasurable hb1
  have hI2 : IntegrableOn f (Ioi δ) := h2.mono' hmeas.aestronglyMeasurable hb2
  have hdis : Disjoint (Ioc 0 δ) (Ioi δ) := by
    rw [Set.disjoint_left]
    intro v hv hw
    exact (not_lt_of_ge hv.2) hw
  have hun : Ioc 0 δ ∪ Ioi δ = Ioi 0 := by
    ext v
    constructor
    · rintro (hv|hv)
      · exact hv.1
      · exact hδ.trans hv
    · intro hv
      by_cases h : v ≤ δ
      · exact Or.inl ⟨hv,h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hi1 : (∫ v in Ioc 0 δ, A*v^(-(1/2) : ℝ)) = 2*A*sqrt δ := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hδ.le,
      integral_rpow (Or.inl (by norm_num)), show (-(1/2) : ℝ)+1=1/2 by norm_num,
      zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), ← sqrt_eq_rpow]
    ring
  have hi2 : (∫ v in Ioi δ, B*v^(-3/2 : ℝ)) = 2*B/(sqrt δ) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ,
      show (-3/2 : ℝ)+1= -(1/2) by norm_num, rpow_neg hδ.le,
      ← sqrt_eq_rpow]
    ring
  change ‖∫ v in Ioi (0 : ℝ), f v‖ ≤ _
  rw [← hun, setIntegral_union hdis measurableSet_Ioi hI1 hI2]
  exact (norm_add_le _ _).trans (add_le_add
    ((MeasureTheory.norm_integral_le_of_norm_le h1 hb1).trans_eq hi1)
    ((MeasureTheory.norm_integral_le_of_norm_le h2 hb2).trans_eq hi2))


private theorem gap_measurable (X t : ℝ) :
    Measurable (fun v : ℝ => expSeries X t - expSeries (X/(1+v)) t) := by
  apply measurable_const.sub
  unfold expSeries
  apply Measurable.tsum
  intro n
  unfold mode damped
  fun_prop

private noncomputable def shiftTerm (X t : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) *
    Complex.exp (((-(n : ℝ)/X : ℝ) : ℂ)*(1+z)) * phase (t*n)

private noncomputable def shifted (X t : ℝ) (z : ℂ) : ℂ := ∑' n, shiftTerm X t n z

private theorem shift_norm (X t : ℝ) (n : ℕ) (z : ℂ) :
    ‖shiftTerm X t n z‖ =
      ArithmeticFunction.vonMangoldt n * exp ((-(n:ℝ)/X)*(1+z.re)) := by
  simp [shiftTerm, norm_phase, Complex.norm_exp, Complex.mul_re,
    Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem shifted_differentiable {X t : ℝ} (hX : 1 ≤ X) :
    DifferentiableOn ℂ (shifted X t) (ball (0 : ℂ) (3/4)) := by
  unfold shifted
  refine Complex.differentiableOn_tsum_of_summable_norm
      (damped_summable (by linarith : 1 ≤ 4*X)) ?_ isOpen_ball ?_
  · intro n
    unfold shiftTerm
    fun_prop
  · intro n z hz
    have hzn : ‖z‖ < 3/4 := by simpa [mem_ball, dist_zero_right] using hz
    have hre : 1/4 ≤ 1+z.re := by
      linarith [Complex.abs_re_le_norm z, neg_abs_le z.re]
    have hu : -(n:ℝ)/X ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    rw [shift_norm, damped]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    apply exp_le_exp.mpr
    calc
      _ ≤ (-(n:ℝ)/X)*(1/4) := mul_le_mul_of_nonpos_left hre hu
      _ = _ := by ring

private theorem shifted_eq {X t : ℝ} (hX : 0 < X) {z : ℂ} (hz : 0 < 1+z.re) :
    shifted X t z = expSeries (X/(1+z.re)) (t-z.im/(2*π*X)) := by
  apply tsum_congr
  intro n
  have hangle : Complex.exp (((( -(n:ℝ)/X*z.im : ℝ)) : ℂ)*Complex.I) * phase (t*n) =
      phase ((t-z.im/(2*π*X))*n) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    field_simp [hX',hpi]
    ring
  have hfactor : (((-(n : ℝ)/X : ℝ) : ℂ)*(1+z)) =
      ((-(n:ℝ)/(X/(1+z.re)) : ℝ) : ℂ) +
        (((-(n:ℝ)/X*z.im : ℝ)) : ℂ)*Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    have hz' : (1 : ℂ) + z.re ≠ 0 := by exact_mod_cast hz.ne'
    field_simp [hX',hz']
    ring
  rw [shiftTerm, hfactor, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, mul_assoc, hangle]
  unfold mode damped
  push_cast
  ring

private theorem shifted_minor {X t : ℝ} {Q : ℕ} {z : ℂ} (hX : 0 < X)
    (hQ : 0 < Q) (hz : z ∈ closedBall (0 : ℂ) (1/2))
    (h : ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
      2*(Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|) :
    ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
      (Q : ℝ)/X < |(t-z.im/(2*π*X))-(a : ℝ)/(q : ℝ)| := by
  intro q a hq hqQ ha
  have hq1 : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hz' : ‖z‖ ≤ 1/2 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hd : |z.im/(2*π*X)| ≤ (Q : ℝ)/X := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*π*X), ← div_div]
    apply div_le_div_of_nonneg_right _ hX.le
    apply (div_le_iff₀ (by positivity : 0 < 2*π)).2
    have hzIm := (Complex.abs_im_le_norm z).trans hz'
    nlinarith only [hzIm, hq1, pi_gt_three, mul_nonneg (show 0 ≤ (Q : ℝ)-1 by linarith) pi_pos.le]
  have ht : |t-(a : ℝ)/(q : ℝ)| ≤
      |(t-z.im/(2*π*X))-(a : ℝ)/(q : ℝ)| + |z.im/(2*π*X)| := by
    convert abs_add_le ((t-z.im/(2*π*X))-(a : ℝ)/(q : ℝ)) (z.im/(2*π*X)) using 2
    ring
  have h0 := h q a hq hqQ ha
  rw [mul_div_assoc] at h0
  linarith only [h0, ht, hd]

private theorem sharp_bound {X t B : ℝ} {Q : ℕ} (hX : 1 ≤ X) (hQ : 0 < Q)
    (hm : ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
      2*(Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|)
    (he : ∀ (Y u : ℝ), 0 < Y → Y ≤ 2*X →
      (∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
        (Q : ℝ)/X < |u-(a : ℝ)/(q : ℝ)|) → ‖expSeries Y u‖ ≤ B) :
    ‖rootSeries X t‖ ≤ 12*B := by
  have hX' : 0 < X := by linarith
  have hplain : ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
      (Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)| := by
    intro q a hq hqQ ha
    have hp : (0:ℝ) ≤ Q := by positivity
    exact (by rw [mul_div_assoc]; linarith [(div_nonneg hp hX'.le)] :
      (Q : ℝ)/X ≤ 2*(Q : ℝ)/X).trans_lt (hm q a hq hqQ ha)
  have hbase : ‖expSeries X t‖ ≤ B := he X t hX' (by linarith) hplain
  have hc : ∀ z ∈ closedBall (0 : ℂ) (1/2), ‖shifted X t z‖ ≤ B := by
    intro z hz
    have hz' : ‖z‖ ≤ 1/2 := by simpa [mem_closedBall, dist_zero_right] using hz
    have hre : 1/2 ≤ 1+z.re := by
      linarith [Complex.abs_re_le_norm z, neg_abs_le z.re]
    have hpos : 0 < 1+z.re := by linarith
    rw [shifted_eq hX' hpos]
    refine he _ _ (div_pos hX' hpos) ?_ (shifted_minor hX' hQ hz hm)
    apply (div_le_iff₀ hpos).2
    nlinarith only [mul_nonneg hX'.le (show 0 ≤ 1+z.re-1/2 by linarith)]
  have shreal (v : ℝ) (hv : 0 ≤ v) :
      shifted X t (v : ℂ) = expSeries (X/(1+v)) t := by
    have hp : 0 < 1+(v : ℂ).re := by simp; linarith
    simpa using shifted_eq (t:=t) hX' hp
  have hs (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) (1/4)) :
      ‖expSeries X t-expSeries (X/(1+v)) t‖ ≤ (4*B)*v := by
    have hvB : (v : ℂ) ∈ closedBall (0 : ℂ) (1/4) := by
      simpa [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1.le] using hv.2
    have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceCauchyDifference
      (shifted X t) B (shifted_differentiable hX) hc (v:ℂ) hvB
    have hz0 : shifted X t 0 = expSeries X t := by simpa using shreal 0 (by norm_num)
    rw [shreal v hv.1.le, hz0, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hv.1.le] at h
    exact h
  have hl (v : ℝ) (hv : v ∈ Ioi (1/4:ℝ)) :
      ‖expSeries X t-expSeries (X/(1+v)) t‖ ≤ 2*B := by
    have hv0 : 0 < v := (by norm_num : (0:ℝ) < 1/4).trans hv
    have hY : 0 < X/(1+v) := by positivity
    have hYX : X/(1+v) ≤ 2*X := (div_le_self hX'.le (by linarith)).trans (by linarith)
    linarith only [norm_sub_le (expSeries X t) (expSeries (X/(1+v)) t),
      hbase, he _ _ hY hYX hplain]
  have hi := splitIntegral (gap_measurable X t) (by norm_num : (0:ℝ) < 1/4) hs hl
  have hsq : sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num, sqrt_sq_eq_abs]
    norm_num
  rw [integral_representation hX, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*sqrt π), hsq] at hi
  have hp : 1 ≤ 2*sqrt π := by
    have := one_le_sqrt.mpr (by linarith [pi_gt_three] : 1 ≤ π)
    linarith
  exact (le_mul_of_one_le_left (norm_nonneg _) hp).trans (hi.trans_eq (by ring))

end Kepler.LaplaceMinorSharp

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorSharp : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Λ := ArithmeticFunction.vonMangoldt
    let D := fun (Y t : ℝ) =>
      ∑' n : ℕ, (Λ n : ℂ)*(Real.exp (-(n : ℝ)/Y) : ℂ)*e (t*(n : ℝ))
    let W := fun (X t : ℝ) =>
      ∑' n : ℕ, (Real.sqrt ((n : ℝ)/X)*Λ n*Real.exp (-(n : ℝ)/X) : ℝ)*e (t*(n : ℝ))
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (Q : ℕ) (t : ℝ),
        1 ≤ X → 0 < Q →
        (∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
          2*(Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|) →
        ‖W X t‖ ≤ C*(X^(3/4+ε)+X/(Q : ℝ)^(1-ε))) := by
  classical
  intro e Λ D W hRH ε hε hε'
  obtain ⟨C,hC,he⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceExpMinorSharp hRH ε hε hε'
  refine ⟨12*C, by positivity, ?_⟩
  intro X Q t hX hQ hm
  have hD (Y u : ℝ) : Kepler.LaplaceMinorSharp.expSeries Y u = D Y u := by
    apply tsum_congr
    intro n
    simp only [Kepler.LaplaceMinorSharp.mode, Kepler.LaplaceMinorSharp.damped,
      Kepler.LaplaceMinorSharp.phase, Λ, e, Complex.ofReal_mul]
  have hW : Kepler.LaplaceMinorSharp.rootSeries X t = W X t := by
    apply tsum_congr
    intro n
    simp only [Kepler.LaplaceMinorSharp.mode, Kepler.LaplaceMinorSharp.damped,
      Kepler.LaplaceMinorSharp.phase, Λ, e, Complex.ofReal_mul]
    ring
  rw [← hW]
  calc
    _ ≤ 12*(C*(X^(3/4+ε)+X/(Q : ℝ)^(1-ε))) := by
      apply Kepler.LaplaceMinorSharp.sharp_bound hX hQ hm
      intro Y u hY hYX hu
      rw [hD]
      exact he X Y Q u hX hY hYX hQ hu
    _ = _ := by ring
