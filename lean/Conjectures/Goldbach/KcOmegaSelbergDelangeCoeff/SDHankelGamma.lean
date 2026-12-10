import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDZetaPow

/-!
# Hankel's Integral Representation for `1 / Complex.Gamma ξ`

Defines the unit-radius Hankel contour integral `hankelRecipGamma ξ` and proves:
1. `hankelRecipGamma` is entire (`Differentiable ℂ hankelRecipGamma`).
2. `fun ξ => (Complex.Gamma ξ)⁻¹` is entire.
3. For all `ξ : ℂ`, `hankelRecipGamma ξ = (Complex.Gamma ξ)⁻¹`.
4. Tail estimate on `∫ u in Ioi L, u^{-ξ} * e^{-u}` for large `L ≥ 1`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-- Cut integral `∫_{u > r} u^{-ξ} e^{-u} du` multiplied by `(e^{i π ξ} - e^{-i π ξ})`. -/
def hankelCut (r : ℝ) (ξ : ℂ) : ℂ :=
  (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
    ∫ u in Set.Ioi r, Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))

/-- Circular arc integral around `w = r e^{i θ}`, `θ ∈ [-π, π]`. -/
def hankelArc (r : ℝ) (ξ : ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi,
    Complex.exp (-ξ * ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) *
      Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

/-- Standard unit-radius Hankel contour integral `(1 / (2 π i)) * ∫_{H_1} w^{-ξ} e^w dw`. -/
def hankelRecipGamma (ξ : ℂ) : ℂ :=
  (hankelCut 1 ξ + hankelArc 1 ξ) / (2 * (Real.pi : ℂ) * Complex.I)

/-- Elementary polynomial-vs-exponential bound: `u ^ A * exp (-u / 2) ≤ C_A` for `u ≥ 0`, `A ≥ 0`. -/
lemma rpow_mul_exp_neg_half_le (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → u ^ A * Real.exp (-u / 2) ≤ C := by
  let N : ℕ := Nat.ceil A
  have hAN : A ≤ (N : ℝ) := Nat.le_ceil A
  refine ⟨max 1 ((2 : ℝ) ^ N * (Nat.factorial N : ℝ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu => ?_⟩
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ A ≤ 1 := by
      rcases eq_or_lt_of_le hu with rfl | hpos
      · by_cases hA0 : A = 0
        · subst hA0; simp
        · rw [Real.zero_rpow hA0]; norm_num
      · exact Real.rpow_le_one hu hu1 hA
    have h2 : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc u ^ A * Real.exp (-u / 2) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
      _ ≤ _ := le_max_left _ _
  · push_neg at hu1
    have hpow_le : u ^ A ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hAN
    rw [Real.rpow_natCast] at hpow_le
    have hexp_ge : (u / 2) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (u / 2) :=
      Real.pow_div_factorial_le_exp (u / 2) (by linarith) N
    have hprod : u ^ N * Real.exp (-u / 2) ≤ (2 : ℝ) ^ N * (Nat.factorial N : ℝ) := by
      have hne : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hmul : Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hmul, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N * (Nat.factorial N : ℝ))
      have h2 : (2 : ℝ) ^ N * (Nat.factorial N : ℝ) * ((u / 2) ^ N / (Nat.factorial N : ℝ)) = u ^ N := by
        rw [div_pow]
        have hf : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
        field_simp [hf]
      linarith
    calc u ^ A * Real.exp (-u / 2) ≤ u ^ N * Real.exp (-u / 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ N * (Nat.factorial N : ℝ) := hprod
      _ ≤ _ := le_max_right _ _

/-- Exponential tail bound for `∫_{u > L} u^{-ξ.re} e^{-u} du` when `L ≥ 1` and `|ξ.re| ≤ M`. -/
theorem hankel_tail_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ (ξ : ℂ), ‖ξ‖ ≤ M →
      IntegrableOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) (Set.Ioi L) ∧
      ‖∫ u in Set.Ioi L, Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))‖ ≤
        C * Real.exp (-L / 2) := by
  obtain ⟨C₀, hC₀, hpoly⟩ := rpow_mul_exp_neg_half_le M hM
  refine ⟨max 1 (2 * C₀), le_max_left _ _, fun L hL ξ hξ => ?_⟩
  have hdom_int : IntegrableOn (fun u : ℝ => C₀ * Real.exp (-u / 2)) (Set.Ioi L) := by
    have h1 : IntegrableOn (fun u : ℝ => C₀ * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi L) :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) L).const_mul C₀
    have heq : (fun u : ℝ => C₀ * Real.exp (-(1 / 2 : ℝ) * u)) = fun u : ℝ => C₀ * Real.exp (-u / 2) := by
      funext u; rw [show -(1 / 2 : ℝ) * u = -u / 2 by ring]
    rwa [heq] at h1
  have hpt : ∀ u ∈ Set.Ioi L,
      ‖Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))‖ ≤ C₀ * Real.exp (-u / 2) := by
    intro u hu
    have hu1 : 1 ≤ u := hL.trans (Set.mem_Ioi.mp hu).le
    have hu_pos : 0 < u := by linarith
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have h1 : Real.exp (-ξ.re * Real.log u) = u ^ (-ξ.re) := by
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    have h2 : u ^ (-ξ.re) ≤ u ^ M := by
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      have := Complex.abs_re_le_norm ξ
      linarith [(abs_le.mp (this.trans hξ)).1]
    have h3 : Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h3]
    calc u ^ (-ξ.re) * (Real.exp (-u / 2) * Real.exp (-u / 2))
        = (u ^ (-ξ.re) * Real.exp (-u / 2)) * Real.exp (-u / 2) := by ring
      _ ≤ (u ^ M * Real.exp (-u / 2)) * Real.exp (-u / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ C₀ * Real.exp (-u / 2) :=
          mul_le_mul_of_nonneg_right (hpoly u hu_pos.le) (Real.exp_pos _).le
  have hcont : ContinuousOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)))
      (Set.Ioi L) := by
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.neg.cexp.continuousOn)
    refine ContinuousOn.cexp (continuousOn_const.mul ?_)
    exact Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun u hu => by
      have : 1 < u := hL.trans_lt (Set.mem_Ioi.mp hu); exact ne_of_gt (by linarith))
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)))
      (Set.Ioi L) := by
    refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt u hu
  refine ⟨hint, ?_⟩
  have heval : (∫ u in Set.Ioi L, Real.exp (-u / 2)) = 2 * Real.exp (-L / 2) := by
    have h1 := integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) L
    have h2 : (fun u : ℝ => Real.exp (-u / 2)) = fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u) := by
      ext u; congr 1; ring
    rw [h2, h1]
    have : -(1 / 2 : ℝ) * L = -L / 2 := by ring
    rw [this]; ring
  calc ‖∫ u in Set.Ioi L, Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))‖
      ≤ ∫ u in Set.Ioi L, ‖Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi L, C₀ * Real.exp (-u / 2) :=
        setIntegral_mono_on hint.norm hdom_int measurableSet_Ioi hpt
    _ = C₀ * (∫ u in Set.Ioi L, Real.exp (-u / 2)) := integral_const_mul _ _
    _ = (2 * C₀) * Real.exp (-L / 2) := by rw [heval]; ring
    _ ≤ max 1 (2 * C₀) * Real.exp (-L / 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Integrability of `u^{-ξ} e^{-u}` on `Ioi r` for any `r > 0` and any `ξ : ℂ`. -/
lemma integrableOn_hankel_Ioi {r : ℝ} (hr : 0 < r) (ξ : ℂ) :
    IntegrableOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) (Set.Ioi r) := by
  by_cases hr1 : 1 ≤ r
  · exact (hankel_tail_bound ‖ξ‖ (norm_nonneg ξ)).choose_spec.2 r hr1 ξ le_rfl |>.1
  · push_neg at hr1
    have hsplit : Set.Ioi r = Set.Ioc r 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi hr1.le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ((hankel_tail_bound ‖ξ‖ (norm_nonneg ξ)).choose_spec.2 1 le_rfl ξ le_rfl).1
    have hcont : ContinuousOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)))
        (Set.Icc r 1) := by
      refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.neg.cexp.continuousOn)
      refine ContinuousOn.cexp (continuousOn_const.mul ?_)
      exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le hr hu.1))
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private def hankelArcIntegrand (ξ : ℂ) (x θ : ℝ) : ℂ :=
  Complex.exp (-ξ * ((Real.log x : ℂ) + (θ : ℂ) * Complex.I)) *
    Complex.exp ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    ((x : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

private def hankelArcPrim (ξ : ℂ) (x θ : ℝ) : ℂ :=
  Complex.exp (-ξ * ((Real.log x : ℂ) + (θ : ℂ) * Complex.I)) *
    Complex.exp ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    Complex.exp ((θ : ℂ) * Complex.I)

private def hankelArcDeriv (ξ : ℂ) (x θ : ℝ) : ℂ :=
  Complex.I * (1 - ξ + (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * hankelArcPrim ξ x θ

private lemma hasDerivAt_hankelArcIntegrand (ξ : ℂ) {x : ℝ} (hx_pos : 0 < x) (θ : ℝ) :
    HasDerivAt (fun y : ℝ => hankelArcIntegrand ξ y θ) (hankelArcDeriv ξ x θ) x := by
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x : ℂ)⁻¹) x := by
    have h1 := (Real.hasDerivAt_log hx_pos.ne').ofReal_comp
    simpa [ofReal_inv] using h1
  have h1 : HasDerivAt (fun y : ℝ => Complex.exp (-ξ * ((Real.log y : ℂ) + (θ : ℂ) * Complex.I)))
      (Complex.exp (-ξ * ((Real.log x : ℂ) + (θ : ℂ) * Complex.I)) * (-ξ * (x : ℂ)⁻¹)) x :=
    ((hlog.add_const _).const_mul (-ξ)).cexp
  have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Complex.exp ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) x := by
    have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) x := by
      simpa only [one_mul] using hof.mul_const _
    exact hlin.cexp
  have h3 : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) x := by
    simpa only [one_mul] using (hof.mul_const Complex.I).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
  have hmul := (h1.mul h2).mul h3
  refine hmul.congr_deriv ?_
  simp only [Pi.mul_apply, hankelArcDeriv, hankelArcPrim]
  field_simp [hx_ne]
  ring

private lemma continuousOn_hankelArcDeriv (ξ : ℂ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun p : ℝ × ℝ => hankelArcDeriv ξ p.1 p.2)
      (Metric.closedBall r (r / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (Real.log p.1 : ℂ))
      (Metric.closedBall r (r / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.comp continuous_fst.continuousOn fun p hp => ?_)
    have hdist : |p.1 - r| ≤ r / 2 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hp.1
    exact ne_of_gt (by linarith [(abs_le.mp hdist).1])
  have heθ : Continuous (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const).cexp
  have hxC : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => hankelArcPrim ξ p.1 p.2)
      (Metric.closedBall r (r / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    unfold hankelArcPrim
    refine ((((h1.add ((Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const).continuousOn)).const_mul (-ξ)).cexp).mul
      ((hxC.mul heθ).cexp.continuousOn)).mul heθ.continuousOn
  unfold hankelArcDeriv
  exact (continuousOn_const.mul ((continuousOn_const.add (hxC.mul heθ).continuousOn))).mul hF_cont

/-- Derivative of `r ↦ hankelCut r ξ + hankelArc r ξ` is identically `0` on `(0, ∞)`. -/
private lemma hasDerivAt_hankel_radius (ξ : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => hankelCut x ξ + hankelArc x ξ) 0 r := by
  let f : ℝ → ℂ := fun u => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))
  let g : ℝ → ℂ := fun u => Complex.exp (-ξ * (Real.log (max u (r / 2)) : ℂ)) * Complex.exp (-(u : ℂ))
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.neg.cexp)
    refine Continuous.cexp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp
      (Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun u =>
        ne_of_gt (lt_of_lt_of_le (by linarith : 0 < r / 2) (le_max_right u (r / 2))))
  have hfg : ∀ u : ℝ, r / 2 ≤ u → f u = g u := fun u hu => by
    dsimp only [f, g]; rw [max_eq_left hu]
  -- Step 1: Derivative of `x ↦ ∫ u in Ioi x, f u` is `-f r`
  have hcut_deriv : HasDerivAt (fun x : ℝ => ∫ u in Set.Ioi x, f u) (-f r) r := by
    have hmem : Set.Ioi (r / 2) ∈ 𝓝 r := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
    have heq : (fun x : ℝ => ∫ u in Set.Ioi x, f u) =ᶠ[𝓝 r]
        fun x : ℝ => (∫ u in Set.Ioi (r / 2), f u) - ∫ u in (r / 2)..x, g u := by
      filter_upwards [hmem] with x hx
      have hx_le : r / 2 ≤ x := (Set.mem_Ioi.mp hx).le
      have h1 : Set.Ioi (r / 2) = Set.Ioc (r / 2) x ∪ Set.Ioi x :=
        (Set.Ioc_union_Ioi_eq_Ioi hx_le).symm
      have hint_ioc : IntegrableOn f (Set.Ioc (r / 2) x) := by
        refine (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun u hu => ?_) measurableSet_Ioc
        exact (hfg u hu.1.le).symm
      have hint_ioi : IntegrableOn f (Set.Ioi x) := integrableOn_hankel_Ioi (by linarith) ξ
      have hunion : (∫ u in Set.Ioi (r / 2), f u) = (∫ u in Set.Ioc (r / 2) x, f u) + ∫ u in Set.Ioi x, f u := by
        rw [h1, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_ioc hint_ioi]
      have hint_eq : (∫ u in (r / 2)..x, g u) = ∫ u in Set.Ioc (r / 2) x, f u := by
        rw [intervalIntegral.integral_of_le hx_le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu => (hfg u hu.1.le).symm
      rw [hint_eq]
      linear_combination -hunion
    have hd1 : HasDerivAt (fun x : ℝ => ∫ u in (r / 2)..x, g u) (g r) r :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        (hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
        hg_cont.continuousAt
    rw [← hfg r (by linarith)] at hd1
    exact (hd1.const_sub _).congr_of_eventuallyEq heq
  have hcut_total : HasDerivAt (fun x : ℝ => hankelCut x ξ)
      ((Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) * (-f r)) r :=
    hcut_deriv.const_mul _
  -- Step 2: Derivative of `x ↦ hankelArc x ξ` via Leibniz rule + FTC in `θ`
  have hG'_cont_prod := continuousOn_hankelArcDeriv ξ hr
  obtain ⟨B, hB⟩ := ((isCompact_closedBall r (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hG'_cont_prod
  have hG_cont : ∀ x ∈ Metric.ball r (r / 2),
      ContinuousOn (fun θ : ℝ => hankelArcIntegrand ξ x θ) (Set.uIcc (-Real.pi) Real.pi) := by
    intro x _
    unfold hankelArcIntegrand
    exact (((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).cexp).mul
      ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).cexp)).mul
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp) |>.continuousOn
  have hG'_cont_r : ContinuousOn (fun θ : ℝ => hankelArcDeriv ξ r θ) (Set.uIcc (-Real.pi) Real.pi) := by
    have heθ : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.mul continuous_const).cexp
    have hF : Continuous (fun θ : ℝ => hankelArcPrim ξ r θ) := by
      unfold hankelArcPrim
      exact (((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).cexp).mul
        ((continuous_const.mul heθ).cexp)).mul heθ
    have hG' : Continuous (fun θ : ℝ => hankelArcDeriv ξ r θ) := by
      unfold hankelArcDeriv
      exact (continuous_const.mul (continuous_const.add (continuous_const.mul heθ))).mul hF
    exact hG'.continuousOn
  have harc_deriv : HasDerivAt (fun x : ℝ => hankelArc x ξ)
      (∫ θ in (-Real.pi)..Real.pi, hankelArcDeriv ξ r θ) r := by
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x θ => hankelArcIntegrand ξ x θ)
      (F' := fun x θ => hankelArcDeriv ξ x θ)
      (bound := fun _ => max B 0)
      (Metric.ball_mem_nhds r (by linarith : 0 < r / 2))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds r (by linarith)) fun x hx =>
        ((hG_cont x hx).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ((hG_cont r (Metric.mem_ball_self (by linarith))).intervalIntegrable)
      ((hG'_cont_r.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun θ hθ x hx => by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        exact (hB (x, θ) ⟨Metric.ball_subset_closedBall hx, hθ.1.le, hθ.2⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ _ x hx => by
        have hx_pos : 0 < x := by
          have h1 : |x - r| < r / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
          linarith [(abs_lt.mp h1).1]
        exact hasDerivAt_hankelArcIntegrand ξ hx_pos θ)
    exact h.2
  -- Step 3: Evaluate `∫ θ in (-π)..π, hankelArcDeriv ξ r θ = hankelArcPrim ξ r π - hankelArcPrim ξ r (-π)` via FTC!
  have hF_deriv_θ : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => hankelArcPrim ξ r t) (hankelArcDeriv ξ r θ) θ := by
    intro θ _
    unfold hankelArcPrim hankelArcDeriv
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa only [one_mul] using hof.mul_const Complex.I
    have heθ : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := hi.cexp
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (-ξ * ((Real.log r : ℂ) + (t : ℂ) * Complex.I)))
        (Complex.exp (-ξ * ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) * (-ξ * Complex.I)) θ :=
      ((hi.const_add _).const_mul (-ξ)).cexp
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) θ :=
      (heθ.const_mul (r : ℂ)).cexp
    exact ((h1.mul h2).mul heθ).congr_deriv (by simp only [Pi.mul_apply, hankelArcPrim]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv_θ hG'_cont_r.intervalIntegrable
  rw [hftc] at harc_deriv
  have hcomb := hcut_total.add harc_deriv
  refine hcomb.congr_deriv ?_
  -- Simplify `hankelArcPrim ξ r π - hankelArcPrim ξ r (-π)` and cancel with `hcut_total`
  have hexp_pi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hexp_npi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  dsimp only [hankelArcPrim, f]
  simp only [ofReal_neg]
  rw [hexp_pi, hexp_npi]
  simp only [mul_neg, mul_one, mul_add, Complex.exp_add]
  rw [show -ξ * (-(Real.pi : ℂ) * Complex.I) = ξ * ((Real.pi : ℂ) * Complex.I) by ring]
  ring

/-- Constancy in `r > 0`: `hankelCut r ξ + hankelArc r ξ` is independent of `r > 0`. -/
private lemma hankel_radius_const (ξ : ℂ) {r : ℝ} (hr : 0 < r) :
    hankelCut 1 ξ + hankelArc 1 ξ = hankelCut r ξ + hankelArc r ξ := by
  have hderiv : ∀ x ∈ Set.uIcc r 1, HasDerivAt (fun y : ℝ => hankelCut y ξ + hankelArc y ξ) 0 x := by
    intro x hx
    have hx_pos : 0 < x := by
      rcases le_total r 1 with hle | hle
      · rw [Set.uIcc_of_le hle] at hx; linarith [hx.1]
      · rw [Set.uIcc_of_ge hle] at hx; linarith [hx.1]
    exact hasDerivAt_hankel_radius ξ hx_pos
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_const (μ := volume))
  simp only [intervalIntegral.integral_zero] at h0
  exact sub_eq_zero.mp h0.symm

/-- `hankelRecipGamma` is entire on `ℂ`. -/
theorem differentiable_hankelRecipGamma : Differentiable ℂ hankelRecipGamma := by
  intro ξ₀
  -- Show `hankelCut 1` and `hankelArc 1` are differentiable at `ξ₀`
  let M : ℝ := ‖ξ₀‖ + 2
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  -- 1. `hankelCut 1` differentiable at `ξ₀` via dominated differentiation on `Ioi 1`
  obtain ⟨C₁, hC₁, hpoly1⟩ := rpow_mul_exp_neg_half_le (M + 1) (by linarith)
  have hcut_diff : DifferentiableAt ℂ (fun ξ : ℂ =>
      ∫ u in Set.Ioi (1 : ℝ), Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) ξ₀ := by
    let F : ℂ → ℝ → ℂ := fun ξ u => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))
    let F' : ℂ → ℝ → ℂ := fun ξ u => (-(Real.log u : ℂ)) * F ξ u
    let bound : ℝ → ℝ := fun u => C₁ * Real.exp (-u / 2)
    have hbound_int : IntegrableOn bound (Set.Ioi 1) := by
      have h1 : IntegrableOn (fun u : ℝ => C₁ * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
        (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 1).const_mul C₁
      have heq : (fun u : ℝ => C₁ * Real.exp (-(1 / 2 : ℝ) * u)) = bound := by
        funext u; dsimp only [bound]; rw [show -(1 / 2 : ℝ) * u = -u / 2 by ring]
      rwa [heq] at h1
    have hF_meas : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (F ξ) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      Filter.Eventually.of_forall fun ξ => (integrableOn_hankel_Ioi one_pos ξ).aestronglyMeasurable
    have hF_int : Integrable (F ξ₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_hankel_Ioi one_pos ξ₀
    have hF'_meas : AEStronglyMeasurable (F' ξ₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hlog_c : ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Ioi (1 : ℝ)) :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hu)))
      have hcont : ContinuousOn (F' ξ₀) (Set.Ioi (1 : ℝ)) := by
        dsimp only [F', F]
        exact hlog_c.neg.mul (((continuousOn_const.mul hlog_c).cexp).mul
          Complex.continuous_ofReal.neg.cexp.continuousOn)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hF'_bd : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ ξ ∈ Metric.ball ξ₀ 1, ‖F' ξ u‖ ≤ bound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu ξ hξ
      have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
      have hu_pos : 0 < u := by linarith
      have hξM : ‖ξ‖ ≤ M := by
        have h1 : ‖ξ - ξ₀‖ < 1 := mem_ball_iff_norm.mp hξ
        have h2 : ‖ξ‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := by simpa using norm_add_le (ξ - ξ₀) ξ₀
        dsimp only [M]; linarith
      dsimp only [F', F, bound]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu1),
        norm_mul, Complex.norm_exp, Complex.norm_exp]
      simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      have hpow1 : Real.exp (-ξ.re * Real.log u) = u ^ (-ξ.re) := by
        rw [Real.rpow_def_of_pos hu_pos, mul_comm]
      have hpow2 : u ^ (-ξ.re) ≤ u ^ M :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by
          have := Complex.abs_re_le_norm ξ; linarith [(abs_le.mp (this.trans hξM)).1])
      have hmul_pow : u * u ^ M = u ^ (M + 1) := by
        conv_rhs => rw [Real.rpow_add hu_pos, Real.rpow_one]
        ring
      have hexp2 : Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hpow1, hexp2]
      calc Real.log u * (u ^ (-ξ.re) * (Real.exp (-u / 2) * Real.exp (-u / 2)))
          ≤ u * (u ^ M * (Real.exp (-u / 2) * Real.exp (-u / 2))) := by
            refine mul_le_mul hlog_le ?_ (by positivity) hu_pos.le
            exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
        _ = (u ^ (M + 1) * Real.exp (-u / 2)) * Real.exp (-u / 2) := by rw [← hmul_pow]; ring
        _ ≤ C₁ * Real.exp (-u / 2) := mul_le_mul_of_nonneg_right (hpoly1 u hu_pos.le) (Real.exp_pos _).le
    have hF_deriv : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ ξ ∈ Metric.ball ξ₀ 1,
        HasDerivAt (fun z : ℂ => F z u) (F' ξ u) ξ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ ξ _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun z : ℂ => -z * (Real.log u : ℂ)) (-(Real.log u : ℂ)) ξ := by
        have h0 := ((hasDerivAt_id ξ).const_mul (-(Real.log u : ℂ)))
        rw [mul_one] at h0
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by dsimp only [id_eq]; ring)
      exact (h1.cexp.mul_const _).congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ξ₀ zero_lt_one)
      hF_meas hF_int hF'_meas hF'_bd hbound_int hF_deriv).2.differentiableAt
  -- 2. `hankelArc 1` differentiable at `ξ₀` via dominated differentiation on `[-π, π]`
  have harc_diff : DifferentiableAt ℂ (fun ξ : ℂ => hankelArc 1 ξ) ξ₀ := by
    let H : ℂ → ℝ → ℂ := fun ξ θ =>
      Complex.exp (-ξ * ((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)) *
        Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((1 : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
    let H' : ℂ → ℝ → ℂ := fun ξ θ => (-((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)) * H ξ θ
    let C₂ : ℝ := Real.pi * Real.exp (M * Real.pi + 1)
    have hH_cont : ∀ ξ : ℂ, ContinuousOn (fun θ : ℝ => H ξ θ) (Set.uIcc (-Real.pi) Real.pi) := by
      intro ξ; dsimp only [H]
      exact (((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).cexp).mul
        ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).cexp)).mul
        (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp) |>.continuousOn
    have hH'_cont : ContinuousOn (fun θ : ℝ => H' ξ₀ θ) (Set.uIcc (-Real.pi) Real.pi) := by
      dsimp only [H']
      exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.continuousOn.mul (hH_cont ξ₀)
    have hH'_bd : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ∀ ξ ∈ Metric.ball ξ₀ 1, ‖H' ξ θ‖ ≤ C₂ := by
      intro θ hθ ξ hξ
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have hξM : ‖ξ‖ ≤ M := by
        have h1 : ‖ξ - ξ₀‖ < 1 := mem_ball_iff_norm.mp hξ
        have h2 : ‖ξ‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := by simpa using norm_add_le (ξ - ξ₀) ξ₀
        dsimp only [M]; linarith
      dsimp only [H', H, C₂]
      simp only [Real.log_one, ofReal_zero, zero_add, one_mul, norm_mul, norm_neg, Complex.norm_I,
        Complex.norm_exp]
      have hre_eθ : ((θ : ℂ) * Complex.I).re = 0 := by simp
      have hnorm_eθ : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp, hre_eθ, Real.exp_zero]
      rw [hre_eθ, Real.exp_zero, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hre1 : (-ξ * ((θ : ℂ) * Complex.I)).re ≤ M * Real.pi := by
        calc (-ξ * ((θ : ℂ) * Complex.I)).re ≤ ‖-ξ * ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
          _ = ‖ξ‖ * |θ| := by rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          _ ≤ M * Real.pi := mul_le_mul hξM hθ_abs (abs_nonneg _) hM_nn
      have hre2 : (Complex.exp ((θ : ℂ) * Complex.I)).re ≤ 1 := by
        exact (Complex.re_le_norm _).trans (by rw [hnorm_eθ])
      calc |θ| * (Real.exp (-ξ * ((θ : ℂ) * Complex.I)).re * Real.exp (Complex.exp ((θ : ℂ) * Complex.I)).re)
          = |θ| * Real.exp ((-ξ * ((θ : ℂ) * Complex.I)).re + (Complex.exp ((θ : ℂ) * Complex.I)).re) := by
            rw [Real.exp_add]
        _ ≤ Real.pi * Real.exp (M * Real.pi + 1) :=
            mul_le_mul hθ_abs (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le Real.pi_pos.le
    have hH_deriv : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ∀ ξ ∈ Metric.ball ξ₀ 1,
        HasDerivAt (fun z : ℂ => H z θ) (H' ξ θ) ξ := by
      intro θ _ ξ _
      dsimp only [H, H']
      have h1 : HasDerivAt (fun z : ℂ => -z * ((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I))
          (-((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)) ξ := by
        have h0 := ((hasDerivAt_id ξ).const_mul (-((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)))
        rw [mul_one] at h0
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by dsimp only [id_eq]; ring)
      exact ((h1.cexp.mul_const _).mul_const _).congr_deriv (by ring)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds ξ₀ zero_lt_one)
      (Filter.Eventually.of_forall fun ξ =>
        ((hH_cont ξ).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ((hH_cont ξ₀).intervalIntegrable)
      ((hH'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall hH'_bd)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall hH_deriv)).2.differentiableAt
  -- Combine into `hankelRecipGamma`
  unfold hankelRecipGamma hankelCut
  have hpre : DifferentiableAt ℂ (fun ξ : ℂ =>
      Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) ξ₀ :=
    ((differentiableAt_id.mul_const _).cexp).sub ((differentiableAt_id.neg.mul_const _).cexp)
  exact ((hpre.mul hcut_diff).add harc_diff).div_const _

/-- `1 / Complex.Gamma` is entire on `ℂ`. -/
theorem differentiable_inv_Gamma : Differentiable ℂ (fun ξ : ℂ => (Complex.Gamma ξ)⁻¹) := by
  intro ξ
  by_cases hre : 0 < ξ.re
  · have hne_neg : ∀ m : ℕ, ξ ≠ -(m : ℂ) := by
      intro m h0
      have := congrArg Complex.re h0
      simp at this; linarith
    exact (Complex.differentiableAt_Gamma ξ hne_neg).inv (Complex.Gamma_ne_zero hne_neg)
  · have hlt1 : ξ.re < 1 := by linarith
    have hmem : {z : ℂ | z.re < 1} ∈ 𝓝 ξ :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hlt1
    have heq : (fun z : ℂ => (Complex.Gamma z)⁻¹) =ᶠ[𝓝 ξ]
        fun z : ℂ => (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) * Complex.Gamma (1 - z) := by
      filter_upwards [hmem] with z hz
      change z.re < 1 at hz
      have h1mz_pos : 0 < (1 - z).re := by simp; linarith
      have hG1mz_ne : Complex.Gamma (1 - z) ≠ 0 := by
        refine Complex.Gamma_ne_zero fun m h0 => ?_
        have := congrArg Complex.re h0
        simp at this; linarith
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
      · obtain ⟨m, rfl⟩ := hneg
        rw [Complex.Gamma_neg_nat_eq_zero m, inv_zero]
        have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
          rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
        rw [hsin, zero_div, zero_mul]
      · push_neg at hneg
        have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hneg
        have hrefl := Complex.Gamma_mul_Gamma_one_sub z
        have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
          intro h0
          rw [h0, div_zero] at hrefl
          exact mul_ne_zero hGz_ne hG1mz_ne hrefl
        have h1 : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) = (Real.pi : ℂ) := by
          rw [hrefl, div_mul_cancel₀ _ hsin_ne]
        field_simp [hGz_ne, hpi_ne]
        linear_combination -h1
    have hdiff_rhs : DifferentiableAt ℂ
        (fun z : ℂ => (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) * Complex.Gamma (1 - z)) ξ := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) ξ :=
        ((Complex.differentiable_sin.differentiableAt.comp ξ
          (differentiableAt_id.const_mul (Real.pi : ℂ))).div_const _)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) ξ := by
        have hne : ∀ m : ℕ, 1 - ξ ≠ -(m : ℂ) := by
          intro m h0; have := congrArg Complex.re h0; simp at this; linarith
        exact (Complex.differentiableAt_Gamma (1 - ξ) hne).comp ξ
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
      exact h1.mul h2
    exact hdiff_rhs.congr_of_eventuallyEq heq

/-- For `Re ξ < 0`, `hankelRecipGamma ξ = (Complex.Gamma ξ)⁻¹` by letting `r → 0⁺`. -/
private lemma hankelRecipGamma_eq_inv_Gamma_of_re_neg {ξ : ℂ} (hξ : ξ.re < 0) :
    hankelRecipGamma ξ = (Complex.Gamma ξ)⁻¹ := by
  -- Use constancy in `r > 0` for `r = 1 / (n + 1)` as `n → ∞`
  let rSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr_pos : ∀ n : ℕ, 0 < rSeq n := fun n => by dsimp only [rSeq]; positivity
  have hr_le1 : ∀ n : ℕ, rSeq n ≤ 1 := fun n => by
    dsimp only [rSeq]; rw [div_le_one (by positivity)]; linarith
  have hr_lim : Filter.Tendsto rSeq Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  -- Limit 1: `hankelArc (rSeq n) ξ → 0` since `1 - ξ.re > 1 > 0`
  have harc_lim : Filter.Tendsto (fun n : ℕ => hankelArc (rSeq n) ξ) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖hankelArc (rSeq n) ξ‖ ≤
        (2 * Real.pi * Real.exp (‖ξ‖ * Real.pi + 1)) * (rSeq n) ^ (1 - ξ.re) := by
      intro n
      unfold hankelArc
      have hrp := hr_pos n
      have hrl := hr_le1 n
      have hpt : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
          ‖Complex.exp (-ξ * ((Real.log (rSeq n) : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((rSeq n : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          Real.exp (‖ξ‖ * Real.pi + 1) * (rSeq n) ^ (1 - ξ.re) := by
        intro θ hθ
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
        have hnorm_eθ : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by rw [Complex.norm_exp]; simp
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
          Complex.norm_real, Real.norm_of_nonneg hrp.le, Complex.norm_I, hnorm_eθ, mul_one, mul_one]
        have hre1 : (-ξ * ((Real.log (rSeq n) : ℂ) + (θ : ℂ) * Complex.I)).re =
            -ξ.re * Real.log (rSeq n) + ξ.im * θ := by
          simp [mul_add, mul_re]
        have hre2 : ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re ≤ 1 := by
          calc ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re
              ≤ ‖(rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
            _ = rSeq n := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le, hnorm_eθ, mul_one]
            _ ≤ 1 := hrl
        have hxim : ξ.im * θ ≤ ‖ξ‖ * Real.pi := by
          calc ξ.im * θ ≤ |ξ.im * θ| := le_abs_self _
            _ = |ξ.im| * |θ| := abs_mul _ _
            _ ≤ ‖ξ‖ * Real.pi := mul_le_mul (Complex.abs_im_le_norm ξ) hθ_abs (abs_nonneg _) (norm_nonneg _)
        have hpow_r : Real.exp (-ξ.re * Real.log (rSeq n)) = (rSeq n) ^ (-ξ.re) := by
          rw [Real.rpow_def_of_pos hrp, mul_comm]
        rw [hre1, Real.exp_add, hpow_r]
        have hpow_comb : (rSeq n) ^ (-ξ.re) * rSeq n = (rSeq n) ^ (1 - ξ.re) := by
          rw [show (1 : ℝ) - ξ.re = -ξ.re + 1 by ring, Real.rpow_add hrp, Real.rpow_one]
        calc ((rSeq n) ^ (-ξ.re) * Real.exp (ξ.im * θ)) * Real.exp ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re * rSeq n
            = (Real.exp (ξ.im * θ) * Real.exp ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re) *
                ((rSeq n) ^ (-ξ.re) * rSeq n) := by ring
          _ = Real.exp (ξ.im * θ + ((rSeq n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re) *
                (rSeq n) ^ (1 - ξ.re) := by rw [Real.exp_add, hpow_comb]
          _ ≤ Real.exp (‖ξ‖ * Real.pi + 1) * (rSeq n) ^ (1 - ξ.re) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hrp.le _)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
      rw [hlen] at h1
      linarith
    have hpow_lim : Filter.Tendsto (fun n : ℕ => (2 * Real.pi * Real.exp (‖ξ‖ * Real.pi + 1)) * (rSeq n) ^ (1 - ξ.re))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (rSeq n) ^ (1 - ξ.re)) Filter.atTop (nhds ((0 : ℝ) ^ (1 - ξ.re))) :=
        (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp hr_lim
      rw [Real.zero_rpow (by linarith)] at h1
      simpa using h1.const_mul (2 * Real.pi * Real.exp (‖ξ‖ * Real.pi + 1))
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hpow_lim
  -- Limit 2: `hankelCut (rSeq n) ξ → (e^{i π ξ} - e^{-i π ξ}) * Complex.Gamma (1 - ξ)`
  have h1mξ_re : 0 < (1 - ξ).re := by simp; linarith
  have hGamma_int : IntegrableOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)))
      (Set.Ioi 0) := by
    have h1 := Complex.GammaIntegral_convergent h1mξ_re
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    dsimp only
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hu_pos.ne' : (u : ℂ) ≠ 0),
      ← Complex.ofReal_log hu_pos.le, mul_comm (Complex.exp (-(u : ℂ)))]
    congr 2; ring
  have hcut_lim : Filter.Tendsto (fun n : ℕ => hankelCut (rSeq n) ξ) Filter.atTop
      (nhds ((Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
        Complex.Gamma (1 - ξ))) := by
    rw [Complex.Gamma_eq_integral h1mξ_re]
    unfold hankelCut Complex.GammaIntegral
    refine tendsto_const_nhds.mul ?_
    -- Show `∫ u in Ioi (rSeq n), ... → ∫ u in Ioi 0, ...` by DCT on `Ioi 0`
    let f : ℝ → ℂ := fun u => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))
    have hGeq : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (1 - ξ - 1)) =
        ∫ u in Set.Ioi (0 : ℝ), f u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      dsimp only [f]
      rw [Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hu_pos.ne' : (u : ℂ) ≠ 0),
        ← Complex.ofReal_log hu_pos.le, mul_comm (Complex.exp (-(u : ℂ)))]
      congr 2; ring
    rw [hGeq]
    change Filter.Tendsto (fun n : ℕ => ∫ u in Set.Ioi (rSeq n), f u) Filter.atTop
      (nhds (∫ u in Set.Ioi (0 : ℝ), f u))
    have hrewrite : ∀ n : ℕ, (∫ u in Set.Ioi (rSeq n), f u) =
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (rSeq n)).indicator f u := by
      intro n
      rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (hr_pos n).le]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖f u‖)
      (fun n => (hGamma_int.indicator measurableSet_Ioi).aestronglyMeasurable)
      hGamma_int.norm
      (fun n => Filter.Eventually.of_forall fun u => by
        by_cases hu : u ∈ Set.Ioi (rSeq n) <;> simp [Set.indicator, hu, norm_nonneg])
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / u) + 1) fun n hn => ?_
    have hlt : rSeq n < u := by
      dsimp only [rSeq]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / u ≤ (Nat.ceil (1 / u) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / u) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : 1 / u < (n : ℝ) + 1 := by linarith
      have h4 := mul_lt_mul_of_pos_right h3 hu_pos
      rwa [div_mul_cancel₀ 1 hu_pos.ne', mul_comm] at h4
    exact Set.indicator_of_mem hlt f
  -- By constancy in `r`, `hankelCut 1 ξ + hankelArc 1 ξ` equals the limit as `n → ∞`!
  have hsum_lim := hcut_lim.add harc_lim
  rw [add_zero] at hsum_lim
  have hconst_lim : Filter.Tendsto (fun n : ℕ => hankelCut (rSeq n) ξ + hankelArc (rSeq n) ξ)
      Filter.atTop (nhds (hankelCut 1 ξ + hankelArc 1 ξ)) := by
    refine tendsto_const_nhds.congr fun n => hankel_radius_const ξ (hr_pos n)
  have heq_val : hankelCut 1 ξ + hankelArc 1 ξ =
      (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
        Complex.Gamma (1 - ξ) :=
    tendsto_nhds_unique hconst_lim hsum_lim
  unfold hankelRecipGamma
  rw [heq_val]
  -- Simplify `(e^{i π ξ} - e^{-i π ξ}) / (2 π i) = sin(π ξ) / π` and apply Euler reflection!
  have hsin_eq : Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I)) =
      2 * Complex.I * Complex.sin ((Real.pi : ℂ) * ξ) := by
    rw [Complex.sin]
    have h1 : (Real.pi : ℂ) * ξ * Complex.I = ξ * ((Real.pi : ℂ) * Complex.I) := by ring
    have h2 : -((Real.pi : ℂ) * ξ) * Complex.I = -ξ * ((Real.pi : ℂ) * Complex.I) := by ring
    rw [h1, h2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.exp (ξ * ((Real.pi : ℂ) * Complex.I)) - Complex.exp (-ξ * ((Real.pi : ℂ) * Complex.I))) * hI2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdiv_eq : 2 * Complex.I * Complex.sin ((Real.pi : ℂ) * ξ) * Complex.Gamma (1 - ξ) /
      (2 * (Real.pi : ℂ) * Complex.I) =
      (Complex.sin ((Real.pi : ℂ) * ξ) / (Real.pi : ℂ)) * Complex.Gamma (1 - ξ) := by
    field_simp [hpi_ne, Complex.I_ne_zero]
  rw [hsin_eq, hdiv_eq]
  -- Apply Euler's reflection formula `Gamma ξ * Gamma (1 - ξ) = π / sin(π ξ)`
  by_cases hneg : ∃ m : ℕ, ξ = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    rw [Complex.Gamma_neg_nat_eq_zero m, inv_zero]
    have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
      rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
    rw [hsin, zero_div, zero_mul]
  · push_neg at hneg
    have hGξ_ne : Complex.Gamma ξ ≠ 0 := Complex.Gamma_ne_zero hneg
    have hG1mξ_ne : Complex.Gamma (1 - ξ) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m h0 => ?_
      have := congrArg Complex.re h0; simp at this; linarith
    have hrefl := Complex.Gamma_mul_Gamma_one_sub ξ
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * ξ) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hrefl
      exact mul_ne_zero hGξ_ne hG1mξ_ne hrefl
    have h1 : Complex.Gamma ξ * Complex.Gamma (1 - ξ) * Complex.sin ((Real.pi : ℂ) * ξ) = (Real.pi : ℂ) := by
      rw [hrefl, div_mul_cancel₀ _ hsin_ne]
    field_simp [hGξ_ne, hpi_ne]
    linear_combination h1

/-- Hankel's formula for all `ξ : ℂ`: `hankelRecipGamma ξ = (Complex.Gamma ξ)⁻¹`. -/
theorem hankelRecipGamma_eq_inv_Gamma (ξ : ℂ) :
    hankelRecipGamma ξ = (Complex.Gamma ξ)⁻¹ := by
  have ha1 : AnalyticOnNhd ℂ hankelRecipGamma Set.univ := fun z _ =>
    differentiable_hankelRecipGamma.analyticAt z
  have ha2 : AnalyticOnNhd ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) Set.univ := fun z _ =>
    differentiable_inv_Gamma.analyticAt z
  have hev : hankelRecipGamma =ᶠ[𝓝 (-1 : ℂ)] (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
    filter_upwards [(isOpen_lt Complex.continuous_re (continuous_const (y := (0 : ℝ)))).mem_nhds
      (by simp : (-1 : ℂ).re < 0)] with z hz
    exact hankelRecipGamma_eq_inv_Gamma_of_re_neg hz
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 isPreconnected_univ (Set.mem_univ (-1)) hev
    (Set.mem_univ ξ)

end
end KcOmegaSD
