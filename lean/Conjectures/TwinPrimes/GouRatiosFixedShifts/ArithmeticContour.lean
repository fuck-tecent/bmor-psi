import Conjectures.TwinPrimes.GouRatiosFixedShifts.ModelEvaluation
/- Pole subtraction specializes GouQualitativeRatiosSquareIntervals.ZetaBounds at a072e191a. -/
open scoped Topology
open Complex Set MeasureTheory Filter GLRAnt.RiemannZeta
namespace GouFixed.Arithmetic
noncomputable section

def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

/-- Regularized part `-ζ'(s)/ζ(s) - 1/(s-1)` extended holomorphically across `s = 1`. -/
def negLogDerivZetaReg (s : ℂ) : ℂ :=
  -deriv riemannZeta₁ s / riemannZeta₁ s

theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 :=
  (riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp
    (riemannHypothesisProp_iff_mathlib.mpr hRH)) s hs

theorem riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [riemannZeta₁_one]
    exact one_ne_zero
  · intro h0
    have hz := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at hz
    exact riemannZeta_ne_zero_of_RH hRH hs hz

theorem negLogDerivZeta_sub_inv_eq_reg {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    negLogDerivZeta s - (s - 1)⁻¹ = negLogDerivZetaReg s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz1_ne : riemannZeta₁ s ≠ 0 := by
    intro h0
    have := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at this
    exact hz this
  have hd_zeta : HasDerivAt riemannZeta
      (-((s - 1) ^ 2)⁻¹ * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s) s := by
    have hev : riemannZeta =ᶠ[𝓝 s] fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
      filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hs1] with z hz'
      exact riemannZeta_eq_inv_sub_mul hz'
    have hd1 : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
      have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).fun_inv hsub
      simpa [neg_div, one_div] using h
    have hd2 : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ s) s :=
      (differentiable_riemannZeta₁ s).hasDerivAt
    exact (hd1.mul hd2).congr_of_eventuallyEq hev
  have hderiv_eq : deriv riemannZeta s =
      -((s - 1) ^ 2)⁻¹ * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s :=
    hd_zeta.deriv
  unfold negLogDerivZeta negLogDerivZetaReg
  rw [hderiv_eq, riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, hz1_ne]
  ring

theorem differentiableOn_negLogDerivZetaReg (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ negLogDerivZetaReg {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have h1 : AnalyticAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁.analyticAt s
  have hd : DifferentiableAt ℂ (deriv riemannZeta₁) s := h1.deriv.differentiableAt
  exact (hd.neg.div (differentiable_riemannZeta₁ s)
    (riemannZeta₁_ne_zero_of_RH hRH hs)).differentiableWithinAt

def coeff (s : ℂ) (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * (n:ℂ)^(-s)

theorem coeff_series {s z : ℂ} (hz : 1<(s+z).re) :
    LSeriesHasSum (coeff s) z (negLogDerivZeta (s+z)) := by
  have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt hz).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz] at hs
  refine hs.congr_fun ?_
  intro n
  by_cases hn : n=0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ (by exact_mod_cast hn)]
    simp only [coeff, Complex.cpow_neg, div_eq_mul_inv, mul_inv_rev]
    ring

set_option maxHeartbeats 800000 in
theorem shift {s : ℂ} (hS : s.re=1/2) {a b C A : ℝ} (ha : 0<a)
    (ha1 : a<1/2) (hb : 1/2<b) (hRH : RiemannHypothesis) (H : ℂ → ℂ)
    (hH : ∀ z : ℂ, 0<z.re → AnalyticAt ℂ H z)
    (hC : 0≤C)
    (hl : VerticalIntegrable (fun z => H z*negLogDerivZeta (s+z)) a)
    (hr : VerticalIntegrable (fun z => H z*negLogDerivZeta (s+z)) b)
    (hbd : ∀ x∈Icc a b, ∀ y:ℝ, A≤|y| →
      let z := (x:ℂ)+(y:ℂ)*I
      ‖H z*negLogDerivZeta (s+z)‖ ≤ C/(1+y^2)) :
    (∫ y : ℝ, let z := (b:ℂ)+(y:ℂ)*I; H z*negLogDerivZeta (s+z)) =
      (∫ y : ℝ, let z := (a:ℂ)+(y:ℂ)*I; H z*negLogDerivZeta (s+z)) +
      (2*(Real.pi:ℂ))*H (1-s) := by
  let p := 1-s
  have hp : p.re = 1/2 := by dsimp [p]; rw [hS]; norm_num
  let reg (z : ℂ) := H z*negLogDerivZetaReg (s+z) + dslope H p z
  have han {z : ℂ} (hz : 0<z.re) : AnalyticAt ℂ reg z := by
    have hr : AnalyticAt ℂ negLogDerivZetaReg (s+z) := (differentiableOn_negLogDerivZetaReg hRH).analyticAt
      ((isOpen_lt (continuous_const (y:=(1/2:ℝ))) Complex.continuous_re).mem_nhds
        (show 1/2 < (s+z).re by rw [Complex.add_re,hS]; linarith))
    have hl : AnalyticAt ℂ (fun w : ℂ => s+w) z := analyticAt_const.add analyticAt_id
    have hc := hr.comp (f:=fun w : ℂ => s+w) hl
    exact ((hH z hz).mul hc).add ((hH z hz).dslope p)
  apply GouContourBase.vertical_integral_eq_of_simplePole (f:=fun z => H z*negLogDerivZeta (s+z)) (g:=reg) (r:=H p) (p:=p) (a:=a) (b:=b) (A:=A) (C:=C)
    (by rwa [hp]) (by rwa [hp]) hC
    (fun z hz => (han (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz _ _ => (han (ha.trans hz)).differentiableAt) _ hl hr hbd
  intro z ha' _ hz
  have hne : s+z≠1 := fun he => hz (by dsimp [p]; linear_combination he)
  have hzs : 1/2<(s+z).re := by rw [Complex.add_re,hS]; linarith
  have he := negLogDerivZeta_sub_inv_eq_reg hne (riemannZeta_ne_zero_of_RH hRH hzs)
  rw [show s+z-1=z-p by dsimp [p]; ring] at he
  simp only [reg, dslope_of_ne _ hz, slope_def_field, ← he]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

end
end GouFixed.Arithmetic
