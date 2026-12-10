import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonalBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope

open scoped Classical Topology
open Complex Filter Finset MeasureTheory Set

namespace OneSidedOscSmallDirect

noncomputable def lineFn (η y : ℝ) : ℂ :=
  ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I

private theorem lineFn_re (η y : ℝ) : (lineFn η y).re = 1 / 2 + η := by
  simp [lineFn, Complex.mul_re]

private theorem lineFn_im (η y : ℝ) : (lineFn η y).im = y := by
  simp [lineFn, Complex.mul_im]

private theorem lineFn_continuous (η : ℝ) : Continuous (lineFn η) := by
  unfold lineFn
  fun_prop

noncomputable def sincFn (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

private theorem sincFn_eq_sinc (u : ℝ) : sincFn u = Real.sinc (Real.pi * (u - 1)) := by
  unfold sincFn
  by_cases hu : u = 1
  · simp [hu]
  · rw [ite_eq_right hu, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu))]

noncomputable def wFn (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (sincFn u) ^ 2

private theorem wFn_eq_select (u : ℝ) : wFn u = GouExactSelector.select u := by
  unfold wFn GouExactSelector.select
  rw [sincFn_eq_sinc]

private theorem wFn_nonneg (u : ℝ) : 0 ≤ wFn u := by
  unfold wFn
  positivity

private theorem wFn_continuous : Continuous wFn := by
  have heq : wFn = fun u => Real.exp (20 * (1 - u)) * (Real.sinc (Real.pi * (u - 1))) ^ 2 := by
    funext u
    exact wFn_eq_select u
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
    ((Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const))).pow 2)

noncomputable def WFn (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / Complex.Gamma (s + t + 1) *
    mellin (fun u => (wFn u : ℂ)) (s + t + 1)

private noncomputable def ΔFn (q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0

noncomputable def PFn (q : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0

/-! ### Part 1: Exponential-polynomial decay and integrability on `ℝ` -/

private theorem integrable_exp_neg_quarter_abs :
    Integrable (fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hIoi : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * |y|)) (Ioi 0) :=
    hpos.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hIio : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * |y|)) (Iio 0) := by
    have hcomp : IntegrableOn ((fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * y)) ∘ Neg.neg)
        (Neg.neg ⁻¹' Ioi (0 : ℝ)) :=
      ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext y; simp
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun y hy => by
      simp only [Function.comp_apply, abs_of_neg (Set.mem_Iio.mp hy)]) measurableSet_Iio
  have huniv : (Iio (0 : ℝ) ∪ {0}) ∪ Ioi (0 : ℝ) = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_trichotomy y 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union (integrableOn_singleton (hx := by simp))).union hIoi

private theorem poly_three_exp_le (y : ℝ) :
    (1 + |y|) ^ 3 * Real.exp (-|y|) ≤ 64 * Real.exp (-(1 / 4 : ℝ) * |y|) := by
  have h1 : 1 + |y| ≤ 4 * Real.exp (|y| / 4) := by
    have := Real.add_one_le_exp (|y| / 4)
    linarith
  have h3 : (1 + |y|) ^ 3 ≤ 64 * Real.exp (3 * |y| / 4) := by
    calc
      (1 + |y|) ^ 3 ≤ (4 * Real.exp (|y| / 4)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      _ = 64 * (Real.exp (|y| / 4)) ^ (3 : ℕ) := by ring
      _ = 64 * Real.exp (3 * |y| / 4) := by
          rw [← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  calc
    (1 + |y|) ^ 3 * Real.exp (-|y|)
      ≤ (64 * Real.exp (3 * |y| / 4)) * Real.exp (-|y|) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 64 * Real.exp (-(1 / 4 : ℝ) * |y|) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private theorem gamma_continuous_of_re_pos {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hre : ∀ x, 0 < (f x).re) :
    Continuous (fun x => Complex.Gamma (f x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hG : DifferentiableAt ℂ Complex.Gamma (f x) := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    linarith [hre x, Nat.cast_nonneg (α := ℝ) n]
  exact hG.continuousAt.comp hf.continuousAt

/-! ### Part 2: Vertical decay of `Gamma` and `mellin w` -/

private noncomputable def gFactor (x y : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + y ^ 2)

private theorem gFactor_mono {x u : ℝ} (hx : 0 < x) (hxu : x ≤ u) (y : ℝ) :
    gFactor x y ≤ gFactor u y := by
  have hu := hx.trans_le hxu
  have hnx : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hx, sq_nonneg y]
  have hnu : 0 < u ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hu, sq_nonneg y]
  unfold gFactor
  apply (div_le_div_iff₀ (Real.sqrt_pos_of_pos hnx) (Real.sqrt_pos_of_pos hnu)).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt hnx.le, Real.sq_sqrt hnu.le]
  have hs := pow_le_pow_left₀ hx.le hxu 2
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

private theorem norm_gammaSeq_eq (x y : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    ‖Complex.GammaSeq ((x : ℂ) + (y : ℂ) * Complex.I) n‖ =
      ‖Complex.GammaSeq (x : ℂ) n‖ * ∏ j ∈ Finset.range (n + 1), gFactor (x + j) y := by
  have hreal (j : ℕ) : ‖(x : ℂ) + (j : ℂ)‖ = x + j := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hcplx (j : ℕ) : ‖(x : ℂ) + (y : ℂ) * Complex.I + (j : ℂ)‖ =
      Real.sqrt ((x + j) ^ 2 + y ^ 2) := by
    simp [Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hcast : ‖(n : ℂ) ^ ((x : ℂ) + (y : ℂ) * Complex.I)‖ = ‖(n : ℂ) ^ (x : ℂ)‖ := by
    simp [Complex.norm_natCast_cpow_of_pos hn, Complex.add_re, Complex.mul_re]
  have hh : (∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) ≠ 0 :=
    (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hh' : (∏ j ∈ Finset.range (n + 1), Real.sqrt ((x + j) ^ 2 + y ^ 2)) ≠ 0 := by
    refine (Finset.prod_pos fun j _ => Real.sqrt_pos_of_pos ?_).ne'
    have hj : 0 < x + (j : ℝ) := by positivity
    nlinarith [sq_pos_of_pos hj, sq_nonneg y]
  simp only [Complex.GammaSeq, norm_div, norm_mul, norm_prod, hreal, hcplx, hcast, gFactor]
  rw [Finset.prod_div_distrib]
  field_simp [hh, hh']

private theorem gamma_strip_bound {z : ℂ} (hz : 1 ≤ z.re) (hz' : z.re ≤ 2) :
    ‖Complex.Gamma z‖ ≤ 4 * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi * |z.im|) / 2) := by
  have hx : 0 < z.re := by linarith
  have hlim : ‖Complex.Gamma ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ ≤
      Real.Gamma z.re * ‖Complex.Gamma (2 + (z.im : ℂ) * Complex.I)‖ := by
    have ht (s : ℂ) := (Complex.GammaSeq_tendsto_Gamma s).norm
    have h := le_of_tendsto_of_tendsto
      ((ht ((z.re : ℂ) + (z.im : ℂ) * Complex.I)).mul (ht 2))
      ((ht (2 + (z.im : ℂ) * Complex.I)).mul (ht (z.re : ℂ)))
      (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        change ‖Complex.GammaSeq ((z.re : ℂ) + (z.im : ℂ) * Complex.I) n‖ * ‖Complex.GammaSeq 2 n‖ ≤
          ‖Complex.GammaSeq (2 + (z.im : ℂ) * Complex.I) n‖ * ‖Complex.GammaSeq (z.re : ℂ) n‖
        rw [norm_gammaSeq_eq z.re z.im hx n hn,
          show ‖Complex.GammaSeq (2 + (z.im : ℂ) * Complex.I) n‖ =
            ‖Complex.GammaSeq 2 n‖ * ∏ j ∈ Finset.range (n + 1), gFactor (2 + j) z.im from
              by simpa using norm_gammaSeq_eq 2 z.im (by norm_num) n hn]
        have hp :
            (∏ j ∈ Finset.range (n + 1), gFactor (z.re + j) z.im) ≤
              ∏ j ∈ Finset.range (n + 1), gFactor (2 + j) z.im :=
          Finset.prod_le_prod₀ (fun j _ => div_nonneg (by positivity) (Real.sqrt_nonneg _))
            (fun j _ => gFactor_mono (by positivity) (by linarith) _)
        have hm := mul_le_mul_of_nonneg_left hp
          (mul_nonneg (norm_nonneg (Complex.GammaSeq (z.re : ℂ) n))
            (norm_nonneg (Complex.GammaSeq 2 n)))
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hm)
    have htwo : Complex.Gamma 2 = 1 := by simp
    rw [htwo, norm_one, mul_one, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hx)] at h
    exact h.trans_eq (mul_comm _ _)
  have hg : Real.Gamma z.re ≤ 1 := by
    have hb := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hz') (sub_nonneg.mpr hz)
      (show (2 - z.re) + (z.re - 1) = 1 by ring)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hb
    rw [show (2 - z.re) * 1 + (z.re - 1) * 2 = z.re by ring] at hb
    linarith
  rw [Complex.re_add_im] at hlim
  let b : ℂ := 1 + (z.im : ℂ) * Complex.I
  have hb0 : b ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [b] at this
  have hshift : 2 + (z.im : ℂ) * Complex.I = b + 1 := by dsimp [b]; ring
  have hnb : ‖b‖ = Real.sqrt (1 + |z.im| ^ 2) := by
    simp [b, Complex.norm_eq_sqrt_sq_add_sq, sq_abs]
  rw [hshift, Complex.Gamma_add_one b hb0, norm_mul, hnb] at hlim
  have hsqrt1 : Real.sqrt (1 + |z.im| ^ 2) ≤ 1 + |z.im| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg z.im]
  have hsqrt2 : Real.sqrt (1 + 2 * Real.pi * |z.im|) ≤ 4 * (1 + |z.im|) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg z.im)]
  have hline := DoubleMellinBoundary.line_bound z.im
  calc
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re * (Real.sqrt (1 + |z.im| ^ 2) * ‖Complex.Gamma b‖) := hlim
    _ ≤ 1 * (Real.sqrt (1 + |z.im| ^ 2) * ‖Complex.Gamma b‖) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ ≤ 1 * ((1 + |z.im|) * (4 * (1 + |z.im|) * Real.exp (-(Real.pi * |z.im|) / 2))) := by
      have hgb : ‖Complex.Gamma b‖ ≤ 4 * (1 + |z.im|) * Real.exp (-(Real.pi * |z.im|) / 2) :=
        hline.trans (mul_le_mul_of_nonneg_right hsqrt2 (Real.exp_pos _).le)
      gcongr
    _ = 4 * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi * |z.im|) / 2) := by ring

private theorem verticalIntegrable_Gamma {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) :
    Complex.VerticalIntegrable Complex.Gamma a := by
  unfold Complex.VerticalIntegrable
  have hcont : Continuous (fun y : ℝ => Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)) :=
    gamma_continuous_of_re_pos (by fun_prop) (fun y => by simp; linarith)
  refine (integrable_exp_neg_quarter_abs.const_mul 256).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hg := gamma_strip_bound (z := (a : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
    Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add] at hg
  have hexp : Real.exp (-(Real.pi * |y|) / 2) ≤ Real.exp (-|y|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_three, abs_nonneg y]
  have hsq : (1 + |y|) ^ 2 ≤ (1 + |y|) ^ 3 := by
    nlinarith [abs_nonneg y, sq_nonneg (1 + |y|)]
  calc
    ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ 4 * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := hg
    _ ≤ 4 * (1 + |y|) ^ 3 * Real.exp (-|y|) := by gcongr
    _ = 4 * ((1 + |y|) ^ 3 * Real.exp (-|y|)) := by ring
    _ ≤ 4 * (64 * Real.exp (-(1 / 4 : ℝ) * |y|)) :=
      mul_le_mul_of_nonneg_left (poly_three_exp_le y) (by norm_num)
    _ = 256 * Real.exp (-(1 / 4 : ℝ) * |y|) := by ring

private theorem mellin_wFn_measurable_vertical {σ : ℝ} :
    Measurable (fun r : ℝ => mellin (fun u => (wFn u : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I)) := by
  let K : ℝ × ℝ → ℂ := fun z =>
    Complex.exp (((Real.log z.2 : ℝ) : ℂ) * (((σ : ℂ) + (z.1 : ℂ) * Complex.I) - 1)) * (wFn z.2 : ℂ)
  have hK : StronglyMeasurable K := by
    have h1 : Measurable (fun z : ℝ × ℝ => ((Real.log z.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp measurable_snd)
    have h2 : Measurable (fun z : ℝ × ℝ => ((σ : ℂ) + (z.1 : ℂ) * Complex.I) - 1) :=
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).comp continuous_fst).measurable
    have h3 : Measurable (fun z : ℝ × ℝ => (wFn z.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp wFn_continuous).measurable.comp measurable_snd
    exact ((Complex.continuous_exp.measurable.comp (h1.mul h2)).mul h3).stronglyMeasurable
  have heq :
      (fun r : ℝ => mellin (fun u => (wFn u : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I)) =
      fun r : ℝ => ∫ x in Ioi (0 : ℝ), K (r, x) := by
    funext r
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    simp only [K, smul_eq_mul]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
  rw [heq]
  exact (hK.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

private theorem mellinConvergent_wFn {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun u => (wFn u : ℂ)) (σ : ℂ) := by
  unfold MellinConvergent
  have hdom : IntegrableOn (fun u : ℝ => Real.exp 20 * (Real.exp (-u) * u ^ (σ - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent hσ).const_mul (Real.exp 20)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (u : ℂ) ^ ((σ : ℂ) - 1) • (wFn u : ℂ)) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ((σ : ℂ) - 1) • (wFn u : ℂ)) (Ioi 0) := by
      refine (ContinuousOn.cpow ?_ continuousOn_const ?_).smul
        (Complex.continuous_ofReal.comp wFn_continuous).continuousOn
      · exact Complex.continuous_ofReal.continuousOn
      · intro u hu
        exact Or.inl (by simp [show (0 : ℝ) < u from hu])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) < u := hu
  rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wFn_nonneg u)]
  have hre : ((σ : ℂ) - 1).re = σ - 1 := by simp
  rw [hre, wFn_eq_select]
  unfold GouExactSelector.select
  have hsinc : Real.sinc (Real.pi * (u - 1)) ^ 2 ≤ 1 := by
    have hs := abs_le.mp (Real.abs_sinc_le_one (Real.pi * (u - 1)))
    nlinarith
  have hexp : Real.exp (20 * (1 - u)) ≤ Real.exp 20 * Real.exp (-u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    u ^ (σ - 1) * (Real.exp (20 * (1 - u)) * Real.sinc (Real.pi * (u - 1)) ^ 2)
      ≤ u ^ (σ - 1) * (Real.exp (20 * (1 - u)) * 1) := by gcongr
    _ ≤ u ^ (σ - 1) * (Real.exp 20 * Real.exp (-u)) := by rw [mul_one]; gcongr
    _ = Real.exp 20 * (Real.exp (-u) * u ^ (σ - 1)) := by ring

private theorem verticalIntegrable_mellin_wFn {σ : ℝ} (hσ : 2 ≤ σ) (hσ' : σ ≤ 3) :
    Complex.VerticalIntegrable (mellin (fun u => (wFn u : ℂ))) σ := by
  unfold Complex.VerticalIntegrable
  refine (integrable_exp_neg_quarter_abs.const_mul (512 * Real.exp 20)).mono'
    mellin_wFn_measurable_vertical.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  let v : ℂ := (σ : ℂ) + (r : ℂ) * Complex.I
  have hv_re : v.re = σ := by simp [v]
  have hv_im : v.im = r := by simp [v]
  have hv_pos : 0 < v.re := by linarith
  have hw_eq : (fun u : ℝ => (wFn u : ℂ)) = fun u : ℝ => (GouExactSelector.select u : ℂ) := by
    funext u; rw [wFn_eq_select]
  change ‖mellin (fun u => (wFn u : ℂ)) v‖ ≤ _
  rw [hw_eq, DoubleMellinMix.selector_split v hv_pos, norm_mul]
  let z : ℂ := ((σ - 1 : ℝ) : ℂ) + (r : ℂ) * Complex.I
  have hz_re : z.re = σ - 1 := by simp [z]
  have hz_im : z.im = r := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; rw [hz_re, Complex.zero_re] at this; linarith
  have hv_eq : v = z + 1 := by dsimp [v, z]; push_cast; ring
  have hG_step : ‖Complex.Gamma v‖ = ‖z‖ * ‖Complex.Gamma z‖ := by
    rw [hv_eq, Complex.Gamma_add_one z hz_ne, norm_mul]
  have hz_norm : ‖z‖ ≤ 2 * (1 + |r|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [hz_re, hz_im, abs_of_nonneg (by linarith)] at h1
    linarith [abs_nonneg r]
  have hGz := gamma_strip_bound (z := z) (by linarith) (by linarith)
  rw [hz_im] at hGz
  have hmix := DoubleMellinMix.mixing_bound v hv_pos.le
  rw [hv_re, hv_im] at hmix
  have h20 : (20 : ℝ) ^ (-σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hexp : Real.exp (-(Real.pi * |r|) / 2) * Real.exp (Real.arctan (Real.pi / 10) * |r|) ≤
      Real.exp (-|r|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha : Real.arctan (Real.pi / 10) ≤ Real.pi / 10 := Real.arctan_le_self (by positivity)
    nlinarith [Real.pi_gt_three, abs_nonneg r]
  calc
    ‖Complex.Gamma v‖ * ‖DoubleMellinMix.mixing v‖
      = (‖z‖ * ‖Complex.Gamma z‖) * ‖DoubleMellinMix.mixing v‖ := by rw [hG_step]
    _ ≤ (2 * (1 + |r|) * (4 * (1 + |r|) ^ 2 * Real.exp (-(Real.pi * |r|) / 2))) *
        (Real.exp 20 * 1 * Real.exp (Real.arctan (Real.pi / 10) * |r|)) := by
      have hmix' : ‖DoubleMellinMix.mixing v‖ ≤
          Real.exp 20 * 1 * Real.exp (Real.arctan (Real.pi / 10) * |r|) :=
        hmix.trans (by gcongr)
      gcongr
    _ = 8 * Real.exp 20 * ((1 + |r|) ^ 3 *
        (Real.exp (-(Real.pi * |r|) / 2) * Real.exp (Real.arctan (Real.pi / 10) * |r|))) := by ring
    _ ≤ 8 * Real.exp 20 * ((1 + |r|) ^ 3 * Real.exp (-|r|)) := by gcongr
    _ ≤ 8 * Real.exp 20 * (64 * Real.exp (-(1 / 4 : ℝ) * |r|)) :=
      mul_le_mul_of_nonneg_left (poly_three_exp_le r) (by positivity)
    _ = 512 * Real.exp 20 * Real.exp (-(1 / 4 : ℝ) * |r|) := by ring

/-! ### Part 3: Gamma vertical convolution and double Mellin inversion -/

private theorem mellin_exp_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs]
  unfold mellin Complex.GammaIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul, mul_comm]

private theorem gamma_vertical_convolution {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) (r : ℝ) :
    (∫ u : ℝ, Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) *
      Complex.Gamma ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * (2 : ℂ) ^ (-((2 * a : ℝ) + (r : ℂ) * Complex.I)) *
        Complex.Gamma ((2 * a : ℝ) + (r : ℂ) * Complex.I) := by
  have ha0 : 0 < a := by linarith
  let G : ℝ → ℝ → ℂ := fun u t =>
    Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) *
      (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I - 1))
  have hstep1 :
      (∫ u : ℝ, Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) *
        Complex.Gamma ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I)) =
      ∫ u : ℝ, ∫ t in Ioi (0 : ℝ), G u t := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hre : 0 < ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I).re := by simp; linarith
    rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral, ← integral_const_mul]
  have hG_int : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry G)
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h1 : Continuous (fun z : ℝ × ℝ => Complex.Gamma ((a : ℂ) + (z.1 : ℂ) * Complex.I)) :=
        gamma_continuous_of_re_pos (by fun_prop) (fun z => by simp; linarith)
      have h2 : Continuous (fun z : ℝ × ℝ => ((Real.exp (-z.2) : ℝ) : ℂ)) := by fun_prop
      have h3 : Measurable (fun z : ℝ × ℝ =>
          Complex.exp (((Real.log z.2 : ℝ) : ℂ) * ((a : ℂ) + ((r - z.1 : ℝ) : ℂ) * Complex.I - 1))) := by
        have hl : Measurable (fun z : ℝ × ℝ => ((Real.log z.2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp measurable_snd)
        have he : Measurable (fun z : ℝ × ℝ => (a : ℂ) + ((r - z.1 : ℝ) : ℂ) * Complex.I - 1) :=
          (by fun_prop : Continuous fun z : ℝ × ℝ => (a : ℂ) + ((r - z.1 : ℝ) : ℂ) * Complex.I - 1).measurable
        exact Complex.continuous_exp.measurable.comp (hl.mul he)
      have hK_meas : AEStronglyMeasurable
          (fun z : ℝ × ℝ => Complex.Gamma ((a : ℂ) + (z.1 : ℂ) * Complex.I) *
            (((Real.exp (-z.2) : ℝ) : ℂ) *
              Complex.exp (((Real.log z.2 : ℝ) : ℂ) * ((a : ℂ) + ((r - z.1 : ℝ) : ℂ) * Complex.I - 1))))
          (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
        ((h1.measurable.mul (h2.measurable.mul h3)).stronglyMeasurable).aestronglyMeasurable
      refine hK_meas.congr ?_
      have hae : ∀ᵐ z : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))), (0 : ℝ) < z.2 := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
        exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
      filter_upwards [hae] with z hz
      simp only [Function.uncurry, G]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
        ← Complex.ofReal_log hz.le]
    have hdom : Integrable
        (fun z : ℝ × ℝ => ‖Complex.Gamma ((a : ℂ) + (z.1 : ℂ) * Complex.I)‖ *
          (Real.exp (-z.2) * z.2 ^ (a - 1)))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (verticalIntegrable_Gamma ha ha').norm.mul_prod (Real.GammaIntegral_convergent ha0)
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ z : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))), (0 : ℝ) < z.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
    filter_upwards [hae] with z hz
    simp only [Function.uncurry, G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hz]
    have hre : ((a : ℂ) + ((r - z.1 : ℝ) : ℂ) * Complex.I - 1).re = a - 1 := by simp
    rw [hre]
  rw [hstep1, integral_integral_swap hG_int]
  have hinner :
      (∫ t in Ioi (0 : ℝ), ∫ u : ℝ, G u t) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-(2 * t)) : ℝ) : ℂ) *
          (t : ℂ) ^ (((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hsplit (u : ℝ) :
        G u t = (((Real.exp (-t) : ℝ) : ℂ) *
          (t : ℂ) ^ (((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I - 1)) *
          ((t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I)) *
            Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)) := by
      dsimp [G]
      have hcpow :
          (t : ℂ) ^ (((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I - 1) *
            (t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I)) =
          (t : ℂ) ^ ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I - 1) := by
        rw [← Complex.cpow_add _ _ htc]
        congr 1
        push_cast
        ring
      calc
        Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) *
            (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I - 1))
          = ((Real.exp (-t) : ℝ) : ℂ) *
              ((t : ℂ) ^ ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I - 1)) *
              Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) := by ring
        _ = ((Real.exp (-t) : ℝ) : ℂ) *
              ((t : ℂ) ^ (((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I - 1) *
                (t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I))) *
              Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) := by rw [hcpow]
        _ = _ := by ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hinv :
        (∫ u : ℝ, (t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I)) *
          Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)) =
        ((2 * Real.pi : ℝ) : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) := by
      have hconv : MellinConvergent (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ)) (a : ℂ) := by
        unfold MellinConvergent
        simpa only [smul_eq_mul, mul_comm] using
          Complex.GammaIntegral_convergent (s := (a : ℂ)) (by simp [ha0])
      have hvint : Complex.VerticalIntegrable
          (mellin (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ))) a := by
        unfold Complex.VerticalIntegrable
        refine (verticalIntegrable_Gamma ha ha').congr (Eventually.of_forall fun u => ?_)
        exact (mellin_exp_eq_Gamma (by simp [ha0])).symm
      have hcont : ContinuousAt (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ)) t := by fun_prop
      have hmeq := mellinInv_mellin_eq a (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ)) ht0 hconv hvint hcont
      unfold mellinInv at hmeq
      have hfun : (fun u : ℝ => (t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I)) •
          mellin (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ)) ((a : ℂ) + (u : ℂ) * Complex.I)) =
          fun u : ℝ => (t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I)) *
            Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) := by
        funext u
        rw [smul_eq_mul, mellin_exp_eq_Gamma (by simp [ha0])]
      rw [hfun] at hmeq
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hsmul : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ u : ℝ, (t : ℂ) ^ (-((a : ℂ) + (u : ℂ) * Complex.I)) *
            Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)) = ((Real.exp (-t) : ℝ) : ℂ) := by
        simpa only [Complex.real_smul] using hmeq
      have hmul := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hsmul
      rw [← mul_assoc] at hmul
      have hcancel : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        norm_cast
        field_simp [Real.pi_ne_zero]
      rw [hcancel, one_mul] at hmul
      exact hmul
    rw [hinv]
    have hexp2 : ((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) =
        ((Real.exp (-(2 * t)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    calc
      ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I - 1) *
          (((2 * Real.pi : ℝ) : ℂ) * ((Real.exp (-t) : ℝ) : ℂ))
        = ((2 * Real.pi : ℝ) : ℂ) *
            ((((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) *
              (t : ℂ) ^ (((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I - 1)) := by ring
      _ = _ := by rw [hexp2]
  rw [hinner]
  let z : ℂ := ((2 * a : ℝ) : ℂ) + (r : ℂ) * Complex.I
  have hz_re : 0 < z.re := by simp [z]; linarith
  have hscale :
      (2 : ℝ) • ∫ t in Ioi (0 : ℝ), ((Real.exp (-(2 * t)) : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) ^ (z - 1) =
      Complex.Gamma z := by
    rw [Complex.Gamma_eq_integral hz_re, Complex.GammaIntegral]
    simpa only [mul_zero] using
      integral_comp_mul_left_Ioi' (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (z - 1)) 0
        (by norm_num : (0 : ℝ) < 2)
  have hsplit2 :
      (∫ t in Ioi (0 : ℝ), ((Real.exp (-(2 * t)) : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) ^ (z - 1)) =
      (2 : ℂ) ^ (z - 1) *
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-(2 * t)) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
    push_cast
    ring
  rw [hsplit2, Complex.real_smul] at hscale
  have hpow2 : ((2 : ℝ) : ℂ) * (2 : ℂ) ^ (z - 1) = (2 : ℂ) ^ z := by
    have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) ^ (1 : ℂ) := by norm_num
    rw [h2, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    ring
  rw [← mul_assoc, hpow2] at hscale
  have hpow_ne : (2 : ℂ) ^ z ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, _⟩
    norm_num at h
  have hint_eq :
      (∫ t in Ioi (0 : ℝ), ((Real.exp (-(2 * t)) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)) =
      (2 : ℂ) ^ (-z) * Complex.Gamma z := by
    rw [Complex.cpow_neg, ← hscale, inv_mul_cancel_left₀ hpow_ne]
  change ((2 * Real.pi : ℝ) : ℂ) *
      (∫ t in Ioi (0 : ℝ), ((Real.exp (-(2 * t)) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)) =
    ((2 * Real.pi : ℝ) : ℂ) * (2 : ℂ) ^ (-z) * Complex.Gamma z
  rw [hint_eq, mul_assoc]

private theorem WFn_measurable {η : ℝ} (hη : 0 < η) :
    Measurable (fun p : ℝ × ℝ => WFn (lineFn η p.1) (lineFn η p.2)) := by
  have hp1 : Continuous (fun p : ℝ × ℝ => lineFn η p.1) := (lineFn_continuous η).comp continuous_fst
  have hp2 : Continuous (fun p : ℝ × ℝ => lineFn η p.2) := (lineFn_continuous η).comp continuous_snd
  have hg1 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineFn η p.1 + 1 / 2)) :=
    gamma_continuous_of_re_pos (hp1.add continuous_const) (fun p => by simp [lineFn_re]; linarith)
  have hg2 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineFn η p.2 + 1 / 2)) :=
    gamma_continuous_of_re_pos (hp2.add continuous_const) (fun p => by simp [lineFn_re]; linarith)
  have hg3 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineFn η p.1 + lineFn η p.2 + 1)) :=
    gamma_continuous_of_re_pos ((hp1.add hp2).add continuous_const)
      (fun p => by simp [lineFn_re]; linarith)
  have hmellin : Measurable (fun p : ℝ × ℝ => mellin (fun u => (wFn u : ℂ)) (lineFn η p.1 + lineFn η p.2 + 1)) := by
    have heq : (fun p : ℝ × ℝ => mellin (fun u => (wFn u : ℂ)) (lineFn η p.1 + lineFn η p.2 + 1)) =
        (fun r : ℝ => mellin (fun u => (wFn u : ℂ)) (((2 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) ∘
          (fun p : ℝ × ℝ => p.1 + p.2) := by
      funext p
      dsimp [Function.comp_apply, lineFn]
      congr 1
      push_cast
      ring
    rw [heq]
    exact mellin_wFn_measurable_vertical.comp (measurable_fst.add measurable_snd)
  unfold WFn
  exact ((hg1.mul hg2).measurable.div hg3.measurable).mul hmellin

private theorem WFn_integrable {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 16) :
    Integrable (fun p : ℝ × ℝ => WFn (lineFn η p.1) (lineFn η p.2)) := by
  let C : ℝ := 16 * Real.exp 20 * 64 * 64
  have hdom : Integrable
      (fun p : ℝ × ℝ => C * (Real.exp (-(1 / 4 : ℝ) * |p.1|) * Real.exp (-(1 / 4 : ℝ) * |p.2|))) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_quarter_abs.mul_prod integrable_exp_neg_quarter_abs).const_mul C
  refine hdom.mono' (WFn_measurable hη).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have henv := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
    (lineFn η p.1) (lineFn η p.2)
    (by rw [lineFn_re]; linarith) (by rw [lineFn_re]; linarith)
    (by rw [lineFn_re]; linarith) (by rw [lineFn_re]; linarith)
  dsimp only at henv
  change ‖WFn (lineFn η p.1) (lineFn η p.2)‖ ≤ _ at henv
  rw [lineFn_im, lineFn_im] at henv
  have hre : (lineFn η p.1 + lineFn η p.2).re + 1 = 2 + 2 * η := by
    simp [lineFn_re]; ring
  have him : (lineFn η p.1 + lineFn η p.2).im = p.1 + p.2 := by
    simp [lineFn_im]
  rw [hre, him] at henv
  have h20 : (20 : ℝ) ^ (-(2 + 2 * η)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hsqrt (u : ℝ) : Real.sqrt (1 + |u| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |u|) ≤ 4 * (1 + |u|) ^ 3 := by
    have h1 : Real.sqrt (1 + |u| ^ 2) ≤ 1 + |u| :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg u]⟩
    have h2 : Real.sqrt (1 + 2 * Real.pi * |u|) ≤ 4 * (1 + |u|) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg u)]⟩
    have h3 : (1 + |u|) * (4 * (1 + |u|)) ≤ 4 * (1 + |u|) ^ 3 := by
      nlinarith [abs_nonneg u, sq_nonneg (1 + |u|)]
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans h3
  have hexp :
      Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) + Real.arctan (Real.pi / 10) * |p.1 + p.2|) ≤
      Real.exp (-|p.1|) * Real.exp (-|p.2|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha0 : 0 ≤ Real.arctan (Real.pi / 10) := Real.arctan_nonneg.mpr (by positivity)
    have ha1 : Real.arctan (Real.pi / 10) ≤ Real.pi / 10 := Real.arctan_le_self (by positivity)
    have htri : |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le p.1 p.2
    nlinarith [Real.pi_gt_three, abs_nonneg p.1, abs_nonneg p.2,
      mul_le_mul_of_nonneg_left htri ha0]
  calc
    ‖WFn (lineFn η p.1) (lineFn η p.2)‖
      ≤ Real.exp 20 * 1 * (4 * (1 + |p.1|) ^ 3) * (4 * (1 + |p.2|) ^ 3) *
        (Real.exp (-|p.1|) * Real.exp (-|p.2|)) := by
      refine henv.trans ?_
      have hs1 := hsqrt p.1
      have hs2 := hsqrt p.2
      gcongr
    _ = 16 * Real.exp 20 *
        (((1 + |p.1|) ^ 3 * Real.exp (-|p.1|)) * ((1 + |p.2|) ^ 3 * Real.exp (-|p.2|))) := by ring
    _ ≤ 16 * Real.exp 20 *
        ((64 * Real.exp (-(1 / 4 : ℝ) * |p.1|)) * (64 * Real.exp (-(1 / 4 : ℝ) * |p.2|))) := by
      have hp1 := poly_three_exp_le p.1
      have hp2 := poly_three_exp_le p.2
      gcongr
    _ = C * (Real.exp (-(1 / 4 : ℝ) * |p.1|) * Real.exp (-(1 / 4 : ℝ) * |p.2|)) := by
      dsimp [C]; ring

set_option maxHeartbeats 600000 in
private theorem double_mellin_inversion {η x : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 16) (hx : 0 < x) :
    (∫ p : ℝ × ℝ, (x : ℂ) ^ (-(lineFn η p.1 + lineFn η p.2)) * WFn (lineFn η p.1) (lineFn η p.2)) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (x : ℂ) * (wFn (2 * x) : ℂ) := by
  let H : ℝ × ℝ → ℂ := fun p =>
    (x : ℂ) ^ (-(lineFn η p.1 + lineFn η p.2)) * WFn (lineFn η p.1) (lineFn η p.2)
  have hH_meas : Measurable H := by
    have hpow : Measurable (fun p : ℝ × ℝ => (x : ℂ) ^ (-(lineFn η p.1 + lineFn η p.2))) := by
      have hcont : Continuous (fun p : ℝ × ℝ => (x : ℂ) ^ (-(lineFn η p.1 + lineFn η p.2))) :=
        continuous_const.cpow (((lineFn_continuous η).comp continuous_fst).add
          ((lineFn_continuous η).comp continuous_snd)).neg (fun _ => Or.inl (by simp [hx]))
      exact hcont.measurable
    exact hpow.mul (WFn_measurable hη)
  have hH_int : Integrable H := by
    refine ((WFn_integrable hη hη₁).norm.const_mul (x ^ (-(1 + 2 * η)))).mono'
      hH_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    dsimp [H]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : (-(lineFn η p.1 + lineFn η p.2)).re = -(1 + 2 * η) := by
      simp [lineFn_re]; ring
    rw [hre]
  have hH_prod : Integrable H (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  let H' : ℝ × ℝ → ℂ := fun p => H (p.1, p.2 - p.1)
  have hH'_int : Integrable H' (volume.prod volume) := by
    have hmeas' : AEStronglyMeasurable H' (volume.prod volume) :=
      (hH_meas.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).aestronglyMeasurable
    rw [integrable_prod_iff hmeas']
    have hinfo := (integrable_prod_iff hH_prod.aestronglyMeasurable).mp hH_prod
    refine ⟨?_, ?_⟩
    · filter_upwards [hinfo.1] with u hu
      exact hu.comp_sub_right u
    · refine hinfo.2.congr (Eventually.of_forall fun u => ?_)
      exact (integral_sub_right_eq_self (fun v => ‖H (u, v)‖) u).symm
  have hshear : (∫ p : ℝ × ℝ, H p) = ∫ r : ℝ, ∫ u : ℝ, H (u, r - u) := by
    calc
      (∫ p : ℝ × ℝ, H p) = ∫ u : ℝ, ∫ v : ℝ, H (u, v) := by
        rw [Measure.volume_eq_prod]
        exact integral_prod _ hH_prod
      _ = ∫ u : ℝ, ∫ r : ℝ, H (u, r - u) :=
        integral_congr_ae (Eventually.of_forall fun u =>
          (integral_sub_right_eq_self (fun v => H (u, v)) u).symm)
      _ = ∫ r : ℝ, ∫ u : ℝ, H (u, r - u) := integral_integral_swap hH'_int
  rw [hshear]
  let a : ℝ := 1 + η
  let σ : ℝ := 2 + 2 * η
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have ha2 : a ≤ 2 := by dsimp [a]; linarith
  have hinner (r : ℝ) :
      (∫ u : ℝ, H (u, r - u)) =
      ((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) *
        (((2 * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) *
          mellin (fun u => (wFn u : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I)) := by
    have hsum_eq (u : ℝ) :
        lineFn η u + lineFn η (r - u) = ((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I := by
      dsimp [lineFn]; push_cast; ring
    have hsum1_eq (u : ℝ) :
        lineFn η u + lineFn η (r - u) + 1 = (σ : ℂ) + (r : ℂ) * Complex.I := by
      rw [hsum_eq]; dsimp [σ]; push_cast; ring
    have hu_eq (u : ℝ) : lineFn η u + 1 / 2 = (a : ℂ) + (u : ℂ) * Complex.I := by
      dsimp [lineFn, a]; push_cast; ring
    have hv_eq (u : ℝ) : lineFn η (r - u) + 1 / 2 = (a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I := by
      dsimp [lineFn, a]; push_cast; ring
    have hfact (u : ℝ) :
        H (u, r - u) =
        ((x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) /
          Complex.Gamma ((σ : ℂ) + (r : ℂ) * Complex.I) *
          mellin (fun y => (wFn y : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I)) *
          (Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I) *
            Complex.Gamma ((a : ℂ) + ((r - u : ℝ) : ℂ) * Complex.I)) := by
      dsimp [H, WFn]
      rw [hsum1_eq, hsum_eq, hu_eq, hv_eq]
      ring
    simp_rw [hfact]
    rw [integral_const_mul, gamma_vertical_convolution ha1 ha2 r]
    have h2a : (2 * a : ℝ) = σ := by dsimp [a, σ]; ring
    rw [h2a]
    have hGne : Complex.Gamma ((σ : ℂ) + (r : ℂ) * Complex.I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [σ]; linarith)
    have hcpow2x :
        (x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) *
          (2 : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) =
        (x : ℂ) * ((2 * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hxstep : (x : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) =
          (x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
        calc
          (x : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I))
            = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) := by
                rw [Complex.cpow_one]
          _ = (x : ℂ) ^ ((1 : ℂ) + -((σ : ℂ) + (r : ℂ) * Complex.I)) :=
                (Complex.cpow_add _ _ hxne).symm
          _ = (x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
                congr 1
                dsimp [σ]
                push_cast
                ring
      calc
        (x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) *
            (2 : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I))
          = ((x : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I))) *
              (2 : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) := by rw [hxstep]
        _ = (x : ℂ) * (((2 : ℝ) : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) *
              (x : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I))) := by norm_cast; ring
    calc
      (x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) /
          Complex.Gamma ((σ : ℂ) + (r : ℂ) * Complex.I) *
          mellin (fun y => (wFn y : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I) *
          (((2 * Real.pi : ℝ) : ℂ) * (2 : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) *
            Complex.Gamma ((σ : ℂ) + (r : ℂ) * Complex.I))
        = ((2 * Real.pi : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(((1 + 2 * η : ℝ) : ℂ) + (r : ℂ) * Complex.I)) *
              (2 : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I))) *
            mellin (fun y => (wFn y : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I) := by
          field_simp [hGne]
      _ = ((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) *
            (((2 * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) *
              mellin (fun y => (wFn y : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I)) := by
          rw [hcpow2x]
          ring
  simp_rw [hinner]
  rw [integral_const_mul]
  have hinv_w :
      (∫ r : ℝ, ((2 * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (r : ℂ) * Complex.I)) *
        mellin (fun y => (wFn y : ℂ)) ((σ : ℂ) + (r : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * (wFn (2 * x) : ℂ) := by
    have hconv := mellinConvergent_wFn (σ := σ) (by dsimp [σ]; linarith)
    have hvint := verticalIntegrable_mellin_wFn (σ := σ) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
    have hcont : ContinuousAt (fun y : ℝ => (wFn y : ℂ)) (2 * x) :=
      (Complex.continuous_ofReal.comp wFn_continuous).continuousAt
    have hmeq := mellinInv_mellin_eq σ (fun y : ℝ => (wFn y : ℂ)) (by positivity : 0 < 2 * x)
      hconv hvint hcont
    unfold mellinInv at hmeq
    simp only [smul_eq_mul, Complex.real_smul] at hmeq
    have hmul := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hmeq
    rw [← mul_assoc] at hmul
    have hcancel : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      norm_cast
      field_simp [Real.pi_ne_zero]
    rw [hcancel, one_mul] at hmul
    exact hmul
  rw [hinv_w]
  push_cast
  ring

/-! ### Part 4: Absolute summability of the `Λ²` Dirichlet series -/

private theorem vonMangoldt_sq_rpow_bound {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)) ≤
      (4 / η ^ 2) * (n : ℝ) ^ (-(1 + η)) := by
  by_cases hn : n = 0
  · subst hn
    simp [ArithmeticFunction.map_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hlog : Real.log (n : ℝ) ≤ (2 / η) * (n : ℝ) ^ (η / 2) := by
      have h1 : Real.log ((n : ℝ) ^ (η / 2)) = (η / 2) * Real.log (n : ℝ) := Real.log_rpow hn0 (η / 2)
      have h2 : Real.log ((n : ℝ) ^ (η / 2)) ≤ (n : ℝ) ^ (η / 2) := Real.log_le_self (by positivity)
      have h3 : (η / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / η by positivity)
      have h5 : (2 / η) * ((η / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [hη.ne']
      linarith
    have hΛ : (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ (4 / η ^ 2) * (n : ℝ) ^ η := by
      have h1 : ArithmeticFunction.vonMangoldt n ≤ (2 / η) * (n : ℝ) ^ (η / 2) :=
        ArithmeticFunction.vonMangoldt_le_log.trans hlog
      calc
        (ArithmeticFunction.vonMangoldt n) ^ 2
          ≤ ((2 / η) * (n : ℝ) ^ (η / 2)) ^ 2 :=
            pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h1 2
        _ = (4 / η ^ 2) * ((n : ℝ) ^ (η / 2)) ^ (2 : ℕ) := by ring
        _ = (4 / η ^ 2) * (n : ℝ) ^ η := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (η / 2)) 2, ← Real.rpow_mul hn0.le]
            congr 2
            push_cast
            ring
    calc
      (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η))
        ≤ ((4 / η ^ 2) * (n : ℝ) ^ η) * (n : ℝ) ^ (-(1 + 2 * η)) :=
          mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = (4 / η ^ 2) * ((n : ℝ) ^ η * (n : ℝ) ^ (-(1 + 2 * η))) := by ring
      _ = (4 / η ^ 2) * (n : ℝ) ^ (-(1 + η)) := by
          rw [← Real.rpow_add hn0]
          congr 2
          ring

private theorem summable_vonMangoldt_sq_dirichlet {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η))) := by
  have hmaj : Summable (fun n : ℕ => (4 / η ^ 2) * (n : ℝ) ^ (-(1 + η))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left (4 / η ^ 2)
  exact hmaj.of_nonneg_of_le (fun n => by positivity) (vonMangoldt_sq_rpow_bound hη)


private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

noncomputable def DeltaFn (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0

private lemma norm_DeltaFn_le_two (q : ℕ) : ‖DeltaFn q‖ ≤ 2 := by
  unfold DeltaFn
  calc ‖(ArithmeticFunction.moebius q : ℂ) +
        if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0‖
      ≤ ‖(ArithmeticFunction.moebius q : ℂ)‖ +
        ‖if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        have h1 := norm_moebius_le_one q
        have h2 : ‖if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0‖ ≤ 1 := by
          split_ifs
          · exact norm_moebius_le_one (q / 2)
          · simp
        linarith
    _ = 2 := by norm_num

theorem direct_budget (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
    let direct := fun p : ℝ × ℝ =>
      let s := lineFn (δ / 2) p.1
      let t := lineFn (δ / 2) p.2
      (N : ℂ) ^ (s + t) * WFn s t * (∑ q ∈ Q, DeltaFn q * PFn q (s + t))
    MeasureTheory.Integrable direct ∧
    ‖(∫ p : ℝ × ℝ, direct p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 4096 := by
  dsimp only
  set η : ℝ := δ / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  have hη₁ : η ≤ 1 / 16 := by dsimp only [η]; linarith
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφR : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  let fN : ℕ → ℝ := fun n => ((n : ℝ) / N) * wFn (2 * (n : ℝ) / N) * (ArithmeticFunction.vonMangoldt n) ^ 2
  let Q : Finset ℕ := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
  have hbud_raw := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonalBudget N hN
  dsimp only at hbud_raw
  have hfN_eq : fN = (fun n : ℕ => ((n : ℝ) / N) *
      (Real.exp (20 * (1 - 2 * (n : ℝ) / N)) *
        (if 2 * (n : ℝ) / N = 1 then 1 else Real.sin (Real.pi * (2 * (n : ℝ) / N - 1)) /
          (Real.pi * (2 * (n : ℝ) / N - 1))) ^ 2) *
      (ArithmeticFunction.vonMangoldt n) ^ 2) := by
    funext n
    dsimp only [fN, wFn, sincFn]
  have hbud : Summable fN ∧ (∑' n : ℕ, fN n) / ((N : ℝ) * (N.totient : ℝ)) ≤ 1 / 2 ^ 18 := by
    rw [hfN_eq]; exact hbud_raw
  have hsum_dir := summable_vonMangoldt_sq_dirichlet hη
  have hW_int := WFn_integrable hη hη₁
  have hsingle : ∀ q : ℕ,
      let gq := fun p : ℝ × ℝ =>
        (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          PFn q (lineFn η p.1 + lineFn η p.2)
      Integrable gq ∧
      ‖(∫ p : ℝ × ℝ, gq p) / (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 2 ^ 18 := by
    intro q
    dsimp only
    let F : ℕ → ℝ × ℝ → ℂ := fun n p =>
      if n.Coprime q then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 *
          (if n = 0 then 0 else
            (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-(lineFn η p.1 + lineFn η p.2)) *
              WFn (lineFn η p.1) (lineFn η p.2))
      else 0
    have hpointwise (p : ℝ × ℝ) :
        (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          PFn q (lineFn η p.1 + lineFn η p.2) = ∑' n : ℕ, F n p := by
      set z : ℂ := lineFn η p.1 + lineFn η p.2
      unfold PFn
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      dsimp [F]
      by_cases hc : n.Coprime q
      · simp only [ite_eq_left hc]
        by_cases hn : n = 0
        · subst hn; simp [ArithmeticFunction.map_zero]
        · simp only [ite_eq_right hn]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          have hdiv_pow : (N : ℂ) ^ z / (n : ℂ) ^ z = (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-z) := by
            have hmul : ((n : ℝ) : ℂ) = ((N : ℝ) : ℂ) * (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]; congr 1; field_simp [hNR.ne']
            have hNne : (N : ℂ) ^ z ≠ 0 := by
              rw [Ne, Complex.cpow_eq_zero_iff]
              rintro ⟨h0, _⟩
              exact hNR.ne' (Complex.ofReal_eq_zero.mp (by simpa using h0))
            have hcpow : (n : ℂ) ^ z = (N : ℂ) ^ z * (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z := by
              conv_lhs => rw [← Complex.ofReal_natCast, hmul]
              rw [Complex.mul_cpow_ofReal_nonneg hNR.le (by positivity), Complex.ofReal_natCast]
            rw [hcpow, Complex.cpow_neg]; field_simp [hNne]
          calc (N : ℂ) ^ z * WFn (lineFn η p.1) (lineFn η p.2) *
                (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z)
              = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 *
                (((N : ℂ) ^ z / (n : ℂ) ^ z) * WFn (lineFn η p.1) (lineFn η p.2)) := by ring
            _ = _ := by rw [hdiv_pow]
      · simp [hc]
    have hF_meas (n : ℕ) : Measurable (F n) := by
      dsimp [F]
      by_cases hc : n.Coprime q
      · simp only [ite_eq_left hc]
        by_cases hn : n = 0
        · simp only [ite_eq_left hn]; exact measurable_const
        · simp only [ite_eq_right hn]
          have hx0 : (0 : ℝ) < (n : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hNR
          have hpow : Continuous (fun p : ℝ × ℝ =>
              (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-(lineFn η p.1 + lineFn η p.2))) :=
            continuous_const.cpow (((lineFn_continuous η).comp continuous_fst).add
              ((lineFn_continuous η).comp continuous_snd)).neg
              (fun _ => Or.inl (by simp [hx0]))
          exact measurable_const.mul (hpow.measurable.mul (WFn_measurable hη))
      · simp only [ite_eq_right hc]; exact measurable_const
    have hF_norm (n : ℕ) (p : ℝ × ℝ) :
        ‖F n p‖ ≤ ((N : ℝ) ^ (1 + 2 * η) *
          ((ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)))) *
          ‖WFn (lineFn η p.1) (lineFn η p.2)‖ := by
      dsimp [F]
      by_cases hc : n.Coprime q
      · simp only [ite_eq_left hc]
        by_cases hn : n = 0
        · simp only [ite_eq_left hn, mul_zero, norm_zero]; positivity
        · simp only [ite_eq_right hn]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          have hx0 : (0 : ℝ) < (n : ℝ) / (N : ℝ) := div_pos hn0 hNR
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hre : (-(lineFn η p.1 + lineFn η p.2)).re = -(1 + 2 * η) := by
            simp [lineFn_re]; ring
          rw [hre, Real.div_rpow hn0.le hNR.le, Real.rpow_neg hNR.le, div_inv_eq_mul]
          exact le_of_eq (by ring)
      · simp only [ite_eq_right hc, norm_zero]; positivity
    have hF_int (n : ℕ) : Integrable (F n) :=
      (hW_int.norm.const_mul _).mono' (hF_meas n).aestronglyMeasurable (Eventually.of_forall (hF_norm n))
    have hF_sum_norm : Summable (fun n : ℕ => ∫ p : ℝ × ℝ, ‖F n p‖) := by
      have hmaj := (hsum_dir.mul_left ((N : ℝ) ^ (1 + 2 * η))).mul_right
        (∫ p : ℝ × ℝ, ‖WFn (lineFn η p.1) (lineFn η p.2)‖)
      refine hmaj.of_nonneg_of_le (fun n => integral_nonneg fun p => norm_nonneg _) (fun n => ?_)
      rw [← integral_const_mul]
      exact integral_mono (hF_int n).norm (hW_int.norm.const_mul _) (hF_norm n)
    have hint_tsum : Integrable (fun p : ℝ × ℝ => ∑' n : ℕ, F n p) := by
      have hmeas : Measurable (fun p : ℝ × ℝ => ∑' n : ℕ, F n p) := by
        refine measurable_of_tendsto_metrizable
          (f := fun M p => ∑ n ∈ Finset.range M, F n p)
          (fun M => Finset.measurable_sum _ fun n _ => hF_meas n)
          (tendsto_pi_nhds.mpr fun p => ?_)
        have hsp : Summable (fun n : ℕ => F n p) :=
          Summable.of_norm (((hsum_dir.mul_left ((N : ℝ) ^ (1 + 2 * η))).mul_right _).of_nonneg_of_le
            (fun n => norm_nonneg _) (fun n => hF_norm n p))
        exact hsp.hasSum.tendsto_sum_nat
      let S : ℝ := ∑' n : ℕ, (N : ℝ) ^ (1 + 2 * η) *
        ((ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) ^ (-(1 + 2 * η)))
      refine (hW_int.norm.const_mul S).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      have hsp : Summable (fun n : ℕ => ‖F n p‖) :=
        ((hsum_dir.mul_left ((N : ℝ) ^ (1 + 2 * η))).mul_right _).of_nonneg_of_le
          (fun n => norm_nonneg _) (fun n => hF_norm n p)
      have h1 := norm_tsum_le_tsum_norm hsp
      have h2 := hsp.tsum_le_tsum (fun n => hF_norm n p) ((hsum_dir.mul_left _).mul_right _)
      rw [tsum_mul_right] at h2
      exact h1.trans h2
    have hF_eval (n : ℕ) :
        (∫ p : ℝ × ℝ, F n p) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((if n.Coprime q then fN n else 0 : ℝ) : ℂ) := by
      dsimp [F]
      by_cases hc : n.Coprime q
      · simp only [ite_eq_left hc]
        by_cases hn : n = 0
        · subst hn; simp [fN, ArithmeticFunction.map_zero]
        · simp only [ite_eq_right hn]
          have hx0 : (0 : ℝ) < (n : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hNR
          rw [integral_const_mul, double_mellin_inversion hη hη₁ hx0]
          dsimp [fN]
          have h2x : 2 * ((n : ℝ) / (N : ℝ)) = 2 * (n : ℝ) / (N : ℝ) := by ring
          rw [h2x]; push_cast; ring
      · simp [hc]
    have hEq : (fun p : ℝ × ℝ => (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) *
        WFn (lineFn η p.1) (lineFn η p.2) * PFn q (lineFn η p.1 + lineFn η p.2)) =
        (fun p : ℝ × ℝ => ∑' n : ℕ, F n p) := funext hpointwise
    rw [hEq]
    refine ⟨hint_tsum, ?_⟩
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
    simp_rw [hF_eval]
    rw [tsum_mul_left, ← Complex.ofReal_tsum]
    have hden : (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (((N : ℝ) * (N.totient : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have h2pi2 : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hden, mul_div_mul_left _ _ h2pi2, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    have hfN_nn : ∀ n : ℕ, 0 ≤ fN n := fun n =>
      mul_nonneg (mul_nonneg (by positivity) (wFn_nonneg _)) (sq_nonneg _)
    have hterm_nn : ∀ n : ℕ, 0 ≤ if n.Coprime q then fN n else 0 := fun n => by
      split_ifs; exact hfN_nn n; exact le_rfl
    have hterm_le : ∀ n : ℕ, (if n.Coprime q then fN n else 0) ≤ fN n := fun n => by
      split_ifs; exact le_rfl; exact hfN_nn n
    have hsum_q : Summable (fun n : ℕ => if n.Coprime q then fN n else 0) :=
      hbud.1.of_nonneg_of_le hterm_nn hterm_le
    have htsum_nn : 0 ≤ ∑' n : ℕ, if n.Coprime q then fN n else 0 := tsum_nonneg hterm_nn
    rw [abs_of_nonneg (div_nonneg htsum_nn (by positivity))]
    exact (div_le_div_of_nonneg_right (hsum_q.tsum_le_tsum hterm_le hbud.1) (by positivity)).trans hbud.2
  have hdecomp :
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          (∑ q ∈ Q, DeltaFn q * PFn q (lineFn η p.1 + lineFn η p.2))) =
      fun p : ℝ × ℝ => ∑ q ∈ Q, DeltaFn q *
        ((N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          PFn q (lineFn η p.1 + lineFn η p.2)) := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hdecomp]
  have hsum_int_and_eq : ∀ s : Finset ℕ,
      Integrable (fun p : ℝ × ℝ => ∑ q ∈ s, DeltaFn q *
        ((N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          PFn q (lineFn η p.1 + lineFn η p.2))) ∧
      (∫ p : ℝ × ℝ, ∑ q ∈ s, DeltaFn q *
        ((N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          PFn q (lineFn η p.1 + lineFn η p.2))) =
      ∑ q ∈ s, DeltaFn q * (∫ p : ℝ × ℝ,
        (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
          PFn q (lineFn η p.1 + lineFn η p.2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hfun : (fun p : ℝ × ℝ => ∑ q ∈ insert a t, DeltaFn q *
          ((N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
            PFn q (lineFn η p.1 + lineFn η p.2))) =
          (fun p : ℝ × ℝ => DeltaFn a *
            ((N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
              PFn a (lineFn η p.1 + lineFn η p.2)) +
            ∑ q ∈ t, DeltaFn q *
              ((N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
                PFn q (lineFn η p.1 + lineFn η p.2))) := by
        funext p; exact Finset.sum_insert ha
      rw [hfun]
      have ha_int := (hsingle a).1.const_mul (DeltaFn a)
      refine ⟨ha_int.add ih.1, ?_⟩
      rw [integral_add ha_int ih.1, integral_const_mul, ih.2, Finset.sum_insert ha]
  refine ⟨(hsum_int_and_eq Q).1, ?_⟩
  rw [(hsum_int_and_eq Q).2]
  rw [Finset.sum_div]
  have hQ_sub : Q ⊆ Finset.Icc 3 24 := fun q hq => Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
  have hQ_card : (Q.card : ℝ) ≤ 22 := by
    have h := Finset.card_le_card hQ_sub
    have h22 : (Finset.Icc 3 24).card = 22 := by decide
    exact_mod_cast (h.trans_eq h22)
  calc ‖∑ q ∈ Q, DeltaFn q * (∫ p : ℝ × ℝ,
          (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
            PFn q (lineFn η p.1 + lineFn η p.2)) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖
      ≤ ∑ q ∈ Q, ‖DeltaFn q * (∫ p : ℝ × ℝ,
          (N : ℂ) ^ (lineFn η p.1 + lineFn η p.2) * WFn (lineFn η p.1) (lineFn η p.2) *
            PFn q (lineFn η p.1 + lineFn η p.2)) /
          (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Q, (2 * (1 / 2 ^ 18 : ℝ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [mul_div_assoc, norm_mul]
        exact mul_le_mul (norm_DeltaFn_le_two q) (hsingle q).2 (norm_nonneg _) (by norm_num)
    _ = (Q.card : ℝ) * (2 * (1 / 2 ^ 18 : ℝ)) := by simp
    _ ≤ 22 * (2 * (1 / 2 ^ 18 : ℝ)) := mul_le_mul_of_nonneg_right hQ_card (by norm_num)
    _ ≤ 1 / 4096 := by norm_num

end OneSidedOscSmallDirect
