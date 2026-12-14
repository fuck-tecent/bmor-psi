import Mathlib
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.ShiftedBarnes
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal

open scoped Topology Classical
open Complex Real Set MeasureTheory Filter GoldbachDensity
open GouEulerKernel GouEulerContinuation GouReciprocalKernel GouSelectorTransform
open GouSelectorInversion GouContourIntegrand GouContours GouMainSeries GouMainContours
open GouConductorProjection GouSmoothedBounds GouMellinSelector GouAveraging GouInductionError
open GouPrincipal

namespace GouComplexWeights
noncomputable section

def regularR (r x : ℝ) (q : ℕ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ z * Dregular q z * M (z - (r : ℂ))

def numeratorR (r x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ z * M (z - (r : ℂ)) * principalRegular z

theorem M_shift_analytic {r : ℝ} (hr1 : r ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (fun w : ℂ => M (w - (r : ℂ))) z :=
  (M_analytic (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)).comp
    (analyticAt_id.sub analyticAt_const)

theorem regularR_analytic {r x : ℝ} (hr1 : r ≤ 1) (hx : 0 < x) (q : ℕ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (regularR r x q) z :=
  ((power_analytic hx z).mul (Dregular_analytic q hz)).mul (M_shift_analytic hr1 hz)

theorem numeratorR_analytic {r x : ℝ} (hr1 : r ≤ 1) (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (numeratorR r x) z :=
  ((power_analytic hx z).mul (M_shift_analytic hr1 hz)).mul (principalRegular_analytic hz)

theorem numeratorR_one (r x : ℝ) : numeratorR r x 1 = (x : ℂ) * M (1 - (r : ℂ)) := by
  simp [numeratorR, principalRegular_one]

theorem regularR_eq (r x : ℝ) {q : ℕ} (hq : 1 < q) {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    regularR r x q z = integrandR r x q z := by
  rw [regularR, integrandR,
    Dregular_eq q hq (by intro h; rw [h, Complex.zero_re] at hz; linarith) hz1]

theorem numeratorR_eq (r x : ℝ) {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    numeratorR r x z = (z - 1) * integrandR r x 1 z := by
  rw [numeratorR, principalRegular_eq (by intro h; rw [h, Complex.zero_re] at hz; linarith) hz1,
    integrandR]
  ring

theorem integrandR_diff {r x : ℝ} (hr1 : r ≤ 1) (hx : 0 < x) (q : ℕ) {z : ℂ}
    (hz : 0 < z.re) (hz1 : z ≠ 1) : DifferentiableAt ℂ (integrandR r x q) z :=
  (((power_analytic hx z).differentiableAt).mul (D_diff q hz hz1)).mul
    (M_shift_analytic hr1 hz).differentiableAt

theorem integrandR_decay {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ u y : ℝ,
      u ∈ Icc δ (3 / 2) → 2 ≤ |y| → ‖integrandR r x q ((u : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2) := by
  obtain ⟨A, hA, hD⟩ := GouEulerGlobalBound.D_large_bound hδ q
  obtain ⟨B, hB, hM⟩ := M_decay (δ - 1) (3 / 2) (by linarith)
  obtain ⟨K, hK, hKbd⟩ := GouPolynomialDecay.fourth_exp_decay (show 0 < Real.pi / 3 by positivity)
  refine ⟨x ^ (3 / 2 : ℝ) * A * B * K, by positivity, ?_⟩
  intro r hr u y hu hy
  have hp : ‖(x : ℂ) ^ ((u : ℂ) + (y : ℂ) * I)‖ ≤ x ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hu.2)
  have hd := hD ((u : ℂ) + (y : ℂ) * I) (by simpa using hu.1) (by simpa using hu.2) (by simpa using hy)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hd
  have hsub : ((u : ℂ) + (y : ℂ) * I) - (r : ℂ) = (((u - r : ℝ) : ℂ) + (y : ℂ) * I) := by
    push_cast; ring
  have hm := hM (u - r) y ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.1]⟩ (by linarith)
  have hpow : |y| ^ (u - r + 1 / 2) ≤ (1 + |y|) ^ 2 := by
    calc
      |y| ^ (u - r + 1 / 2) ≤ |y| ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2, hr.1])
      _ = |y| ^ 2 := Real.rpow_two _
      _ ≤ (1 + |y|) ^ 2 := by gcongr; linarith [abs_nonneg y]
  have hm' : ‖M (((u : ℂ) + (y : ℂ) * I) - (r : ℂ))‖ ≤
      B * (1 + |y|) ^ 2 * Real.exp (-(Real.pi / 3) * |y|) := by
    rw [hsub]
    exact hm.trans (by gcongr)
  rw [integrandR, norm_mul, norm_mul]
  calc
    _ ≤ (x ^ (3 / 2 : ℝ) * (A * (1 + |y|) ^ 2)) * (B * (1 + |y|) ^ 2 * Real.exp (-(Real.pi / 3) * |y|)) := by
      gcongr
    _ = (x ^ (3 / 2 : ℝ) * A * B) * ((1 + |y|) ^ 4 * Real.exp (-(Real.pi / 3) * |y|)) := by ring
    _ ≤ (x ^ (3 / 2 : ℝ) * A * B) * (K / (1 + y ^ 2)) :=
      mul_le_mul_of_nonneg_left (hKbd y (by linarith)) (by positivity)
    _ = _ := by ring

theorem integrandR_vertical {r a x : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (ha1 : a ≠ 1) (ha2 : a ≤ 3 / 2) (hx : 1 ≤ x) (q : ℕ) :
    VerticalIntegrable (integrandR r x q) a := by
  obtain ⟨C, _, hbd⟩ := integrandR_decay ha hx q
  apply GouPolynomialDecay.integrable_of_decay ?_ (fun y hy => hbd r hr a y ⟨le_rfl, ha2⟩ hy)
  apply continuous_iff_continuousAt.mpr
  intro y
  apply (integrandR_diff hr.2 (by linarith : 0 < x) q (by simpa using ha) ?_).continuousAt.comp
    (by fun_prop)
  intro he
  have hh := congrArg Complex.re he
  exact ha1 (by simpa using hh)

theorem nonprincipal_shift_R {r x a b : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : 1 ≤ x) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 / 2)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) {q : ℕ} (hq : 1 < q) :
    (∫ y : ℝ, integrandR r x q ((b : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, integrandR r x q ((a : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨C, hC, hdec⟩ := integrandR_decay ha hx q
  have hline (c : ℝ) (hc : 0 < c) (hc1 : c ≠ 1) :
      (fun y : ℝ => regularR r x q ((c : ℂ) + (y : ℂ) * I)) =
        (fun y : ℝ => integrandR r x q ((c : ℂ) + (y : ℂ) * I)) := by
    funext y
    apply regularR_eq r x hq (by simpa using hc)
    intro h; have hh := congrArg Complex.re h; exact hc1 (by simpa using hh)
  have hc : ContinuousOn (regularR r x q) {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := fun z hz =>
    (regularR_analytic hr.2 (by linarith : 0 < x) q (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hl : Integrable (fun y : ℝ => regularR r x q ((a : ℂ) + (y : ℂ) * I)) := by
    rw [hline a ha ha1]; exact integrandR_vertical hr ha ha1 (hab.le.trans hb) hx q
  have hri : Integrable (fun y : ℝ => regularR r x q ((b : ℂ) + (y : ℂ) * I)) := by
    rw [hline b (ha.trans hab) hb1]; exact integrandR_vertical hr (ha.trans hab) hb1 hb hx q
  have hh := GouContourBase.vertical_integral_eq_of_simplePole
    (f := regularR r x q) (g := regularR r x q) (p := (((a + b) / 2 : ℝ) : ℂ)) (r := 0) (A := 2)
    (by simp; linarith : a < (((a + b) / 2 : ℝ) : ℂ).re)
    (by simp; linarith : (((a + b) / 2 : ℝ) : ℂ).re < b) hC.le hc
    (fun z hz _ _ => (regularR_analytic hr.2 (by linarith : 0 < x) q (ha.trans hz)).differentiableAt)
    (fun _ _ _ _ => by simp) hl hri ?_
  · simpa only [hline a ha ha1, hline b (ha.trans hab) hb1, mul_zero, add_zero] using hh
  · intro u hu y hy
    rw [regularR_eq r x hq (by simpa using ha.trans_le hu.1) (by
      intro h; have hh := congrArg Complex.im h; simp at hh; rw [hh, abs_zero] at hy; norm_num at hy)]
    exact hdec r hr u y ⟨hu.1, hu.2.trans hb⟩ hy

theorem principal_shift_R {r x a b : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : 1 ≤ x) (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (hb : b ≤ 3 / 2) :
    (∫ y : ℝ, integrandR r x 1 ((b : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, integrandR r x 1 ((a : ℂ) + (y : ℂ) * I)) +
        (2 * (Real.pi : ℂ)) * ((x : ℂ) * M (1 - (r : ℂ))) := by
  obtain ⟨C, hC, hdec⟩ := integrandR_decay ha hx 1
  let g : ℂ → ℂ := dslope (numeratorR r x) 1
  have hg {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ g z :=
    (numeratorR_analytic hr.2 (by linarith : 0 < x) hz).dslope 1
  apply GouContourBase.vertical_integral_eq_of_simplePole (g := g) (p := 1) (A := 2)
    (by simpa using ha1) (by simpa using hb1) hC.le
  · intro z hz; exact (hg (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  · intro z hz _ _; exact (hg (ha.trans hz)).differentiableAt
  · intro z hz _ hz1
    dsimp [g]
    rw [dslope_of_ne _ hz1, slope_def_field, numeratorR_eq r x (ha.trans_le hz) hz1, numeratorR_one]
    field_simp [sub_ne_zero.mpr hz1]
    ring
  · exact integrandR_vertical hr ha ha1.ne ((ha1.trans hb1).le.trans hb) hx 1
  · exact integrandR_vertical hr (by linarith) hb1.ne' hb hx 1
  · intro u hu y hy; exact hdec r hr u y ⟨hu.1, hu.2.trans hb⟩ hy

theorem inversion_series_R {a : ℕ → ℂ} {x r σ : ℝ} (hx : 0 < x) (hr : r ∈ Icc (0 : ℝ) 1)
    (hσ : 1 < σ) (hσ2 : σ ≤ 3 / 2) (ha : LSeriesSummable a (σ : ℂ)) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) *
        M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))) =
      ∑' n : ℕ, if n = 0 then 0 else a n * ((x / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ) * F ((n : ℝ) / x) := by
  have hsub (y : ℝ) : ((σ : ℂ) + (y : ℂ) * I) - (r : ℂ) = (((σ - r : ℝ) : ℂ) + (y : ℂ) * I) := by
    push_cast; ring
  have hM : Integrable (fun y : ℝ => M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))) := by
    simp_rw [hsub]
    exact M_vertical (by linarith [hr.2]) (by linarith [hr.1])
  let G : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n * (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) *
      M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))
  have hGc (n : ℕ) : Continuous (G n) := by
    by_cases hn : n = 0
    · simp only [G, hn, LSeries.term_zero, zero_mul]; exact continuous_const
    · have hterm : Continuous (fun y : ℝ => LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n) := by
        simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        exact continuous_const.mul
          (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hn))).continuous).comp (by fun_prop))
      have hxp : Continuous (fun y : ℝ => (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) :=
        ((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))).continuous).comp (by fun_prop)
      have hm : Continuous (fun y : ℝ => M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))) := by
        apply continuous_iff_continuousAt.mpr; intro y
        exact (M_shift_analytic hr.2 (by simp; linarith)).continuousAt.comp (by fun_prop)
      exact (hterm.mul hxp).mul hm
  have hGn (n : ℕ) (y : ℝ) : ‖G n y‖ ≤ (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖) *
      ‖M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))‖ := by
    dsimp [G]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have ht : ‖LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    calc
      _ ≤ (‖LSeries.term a (σ : ℂ) n‖ * x ^ σ) * ‖M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))‖ := by
        gcongr; exact ht.le
      _ = _ := by ring
  have hGi (n : ℕ) : Integrable (G n) :=
    (hM.norm.const_mul (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖)).mono'
      (hGc n).aestronglyMeasurable (Eventually.of_forall (hGn n))
  have hsum : Summable (fun n : ℕ => ∫ y : ℝ, ‖G n y‖) := by
    have hb : Summable (fun n : ℕ =>
        (x ^ σ * (∫ y : ℝ, ‖M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))‖)) * ‖LSeries.term a (σ : ℂ) n‖) :=
      ha.norm.mul_left _
    apply hb.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    have hh := integral_mono (hGi n).norm (hM.norm.const_mul (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖)) (hGn n)
    rw [integral_const_mul] at hh
    convert hh using 1; ring
  have he (y : ℝ) : ∑' n : ℕ, G n y =
      (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) *
        M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ)) := by
    have hh := (((ha.of_re_le_re (by simp : (σ : ℂ).re ≤ ((σ : ℂ) + (y : ℂ) * I).re)).hasSum).mul_right
      ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I))).mul_right (M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ)))
    rw [hh.tsum_eq]
    unfold LSeries
    ring
  have hi : (∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) *
        M (((σ : ℂ) + (y : ℂ) * I) - (r : ℂ))) = ∑' n : ℕ, ∫ y : ℝ, G n y := by
    simp_rw [← he]
    exact (integral_tsum_of_summable_integral_norm hGi hsum).symm
  rw [hi, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [G, hn]
  · rw [if_neg hn]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hinv := inversion (a := σ - r) (by linarith [hr.2]) (by linarith [hr.1]) (div_pos hnR hx)
    unfold mellinInv at hinv
    simp only [Complex.real_smul, smul_eq_mul] at hinv
    have hnx_ne : (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hnR hx).ne'
    have hg : (∫ y : ℝ, G n y) = (a n * ((x / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ)) *
        (∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(((σ - r : ℝ) : ℂ) + (y : ℂ) * I)) *
          M (((σ - r : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp [G]
        rw [hsub y, LSeries.term_of_ne_zero hn]
        have hpow_eq : ((x / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ) *
            (((n : ℝ) / x : ℝ) : ℂ) ^ (-(((σ - r : ℝ) : ℂ) + (y : ℂ) * I)) =
            ((n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I))⁻¹ * (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) := by
          have h1 : ((x / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ) = (((n : ℝ) / x : ℝ) : ℂ) ^ (-(r : ℂ)) := by
            rw [Complex.cpow_neg, ← Complex.inv_cpow _ _ (by
              rw [Complex.arg_ofReal_of_nonneg (div_pos hnR hx).le]; exact Real.pi_pos.ne)]
            congr 1
            push_cast
            field_simp [hnR.ne', hx.ne']
          rw [h1, ← Complex.cpow_add _ _ hnx_ne,
            show -(r : ℂ) + -(((σ - r : ℝ) : ℂ) + (y : ℂ) * I) = -((σ : ℂ) + (y : ℂ) * I) by
              push_cast; ring,
            Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hx.le,
            Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_neg]
          simp only [div_eq_mul_inv, inv_inv]
        calc
          a n / (n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) *
              M (((σ - r : ℝ) : ℂ) + (y : ℂ) * I)
              = a n * (((n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I))⁻¹ * (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) *
                M (((σ - r : ℝ) : ℂ) + (y : ℂ) * I) := by rw [div_eq_mul_inv]; ring
          _ = _ := by rw [← hpow_eq]; ring
    rw [hg, ← mul_assoc, mul_comm _ (a n * ((x / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ)), mul_assoc, hinv]

theorem exact_main_R (N : ℕ) (hN : 0 < N) (he : Even N) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (N : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
        combinedD N (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
        M ((((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - (r : ℂ))) =
      (N.totient : ℂ) * (SS N : ℂ) := by
  have hi := inversion_series_R (a := coefficient N) (x := (N : ℝ)) (r := r) (σ := 3 / 2)
    (by exact_mod_cast hN) hr (by norm_num) le_rfl (coefficient_summable N (by norm_num))
  simp only [Complex.ofReal_natCast] at hi
  have hs : (fun y : ℝ => LSeries (coefficient N) (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (fun y : ℝ => combinedD N (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
    funext fun _ => coefficient_series N (by norm_num)
  simp_rw [congrFun hs] at hi
  rw [hi]
  have hterm (n : ℕ) : (if n = 0 then 0 else coefficient N n *
      (((N : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ) * F ((n : ℝ) / (N : ℝ))) =
      if n = N then (N.totient : ℂ) * (SS N : ℂ) else 0 := by
    have hws := weighted_selector N hN he n
    by_cases hnN : n = N
    · subst n
      have hNne : N ≠ 0 := hN.ne'
      have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNne
      simp only [ite_eq_right hNne, ite_true] at hws ⊢
      rw [div_self hNR, Complex.ofReal_one, Complex.one_cpow, mul_one]
      simpa [div_self hNR] using hws
    · by_cases hn0 : n = 0
      · subst hn0; simp [hnN]
      · simp only [ite_eq_right hn0, ite_eq_right hnN] at hws ⊢
        calc
          coefficient N n * (((N : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ) * F ((n : ℝ) / (N : ℝ))
              = (coefficient N n * F ((n : ℝ) / (N : ℝ))) * (((N : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ (r : ℂ) := by
                ring
          _ = 0 := by rw [hws, zero_mul]
  simp_rw [hterm]
  simp

theorem main_contour_R (N : ℕ) (hN : 0 < N) (he : Even N) {r a : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (ha1 : a < 1) :
    (∑ q ∈ N.divisors, (count q : ℂ) * lineR r ((N : ℝ) / q) a q) + (N : ℂ) * M (1 - (r : ℂ)) =
      (N.totient : ℂ) * (SS N : ℂ) := by
  have hint_sum (z : ℂ) :
      (N : ℂ) ^ z * combinedD N z * M (z - (r : ℂ)) =
        ∑ q ∈ N.divisors, (count q : ℂ) * integrandR r ((N : ℝ) / q) q z := by
    rw [combinedD, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hq
    dsimp [integrandR]
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity : 0 ≤ (N : ℝ)) hp.le,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.cpow_neg]
    ring
  have hright : (∑ q ∈ N.divisors, (count q : ℂ) * lineR r ((N : ℝ) / q) (3 / 2) q) =
      (N.totient : ℂ) * (SS N : ℂ) := by
    rw [← exact_main_R N hN he hr]
    simp_rw [hint_sum]
    rw [integral_finsetSum _ (fun q hq =>
      (integrandR_vertical hr (by norm_num) (by norm_num) le_rfl (quotient_ge_one hN hq) q).const_mul _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [integral_const_mul, lineR]
    ring
  have heq (q : ℕ) (hq : q ∈ N.divisors) :
      (count q : ℂ) * lineR r ((N : ℝ) / q) (3 / 2) q =
        (count q : ℂ) * lineR r ((N : ℝ) / q) a q + (if q = 1 then (N : ℂ) * M (1 - (r : ℂ)) else 0) := by
    by_cases hq1 : q = 1
    · subst q
      simp only [count, one_ne_zero, ite_false, ite_true, Nat.cast_one, div_one, one_mul]
      rw [lineR, lineR, principal_shift_R hr (by exact_mod_cast hN) ha ha1 (by norm_num) le_rfl]
      set I0 := ∫ y : ℝ, integrandR r (N : ℝ) 1 ((a : ℂ) + (y : ℂ) * I)
      push_cast
      field_simp
    · have hqp : 1 < q := by have hh := Nat.pos_of_mem_divisors hq; omega
      simp only [hq1, ite_false, add_zero, lineR]
      rw [nonprincipal_shift_R hr (quotient_ge_one hN hq) ha (by linarith) le_rfl ha1.ne (by norm_num) hqp]
  rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib] at hright
  simpa [Nat.one_mem_divisors.mpr hN.ne'] using hright

theorem pairsW_two (α β z : ℂ) : pairsW 2 α β z = 0 := by
  rw [pairsW_eq, prim_two_empty, Finset.sum_empty]

theorem pairsW_one (α β z : ℂ) :
    pairsW 1 α β z = smoothedTwistW (1 : DirichletCharacter ℂ 1) α z *
      smoothedTwistW (1 : DirichletCharacter ℂ 1) β z := by
  rw [pairsW_eq]
  have hp (χ : DirichletCharacter ℂ 1) : χ.IsPrimitive := by
    rw [Subsingleton.elim χ 1]; exact DirichletCharacter.conductor_one
  simp only [hp, Finset.filter_true]
  rw [Fintype.sum_subsingleton
    (fun χ : DirichletCharacter ℂ 1 => χ (-1) * smoothedTwistW χ α z * smoothedTwistW χ⁻¹ β z)
    (1 : DirichletCharacter ℂ 1)]
  simp

theorem principal_average_W {N : ℝ} (hN : 0 < N) {α β : ℂ}
    (hα1 : α.re ≤ 1 / 2) (hβ1 : β.re ≤ 1 / 2) (him : α.im + β.im = 0) :
    average (fun p => gammaKernel (scaled N (freq p)) (1 - α) *
        gammaKernel (scaled N (freq p)) (1 - β)) =
      betaFactor α β * (N : ℂ) ^ (2 - α - β) * M (1 - ((α.re + β.re : ℝ) : ℂ)) := by
  have hαβ : α + β = (((α.re + β.re : ℝ) : ℂ)) := by apply Complex.ext <;> simp [him]
  have hG2 : Complex.Gamma (2 - α - β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have he (p : ℝ × ℝ) :
      gammaKernel (scaled N (freq p)) (1 - α) * gammaKernel (scaled N (freq p)) (1 - β) =
        Complex.Gamma (1 - α) * Complex.Gamma (1 - β) * (N : ℂ) ^ (2 - α - β) *
          (GouLaplaceDecay.rate (freq p)) ^ (-(2 - α - β)) := by
    have hsc : scaled N (freq p) ≠ 0 := by
      intro h; have hh := scaled_re hN (freq p); rw [h] at hh; simp at hh
      have hpos : 0 < (20 : ℝ) / N := by positivity
      linarith
    unfold gammaKernel
    calc
      Complex.Gamma (1 - α) * scaled N (freq p) ^ (-(1 - α)) *
          (Complex.Gamma (1 - β) * scaled N (freq p) ^ (-(1 - β)))
          = Complex.Gamma (1 - α) * Complex.Gamma (1 - β) *
            (scaled N (freq p) ^ (-(1 - α)) * scaled N (freq p) ^ (-(1 - β))) := by ring
      _ = Complex.Gamma (1 - α) * Complex.Gamma (1 - β) *
            scaled N (freq p) ^ (-(2 - α - β)) := by
          rw [← Complex.cpow_add _ _ hsc]; congr 2; ring
      _ = _ := by rw [GouMellinLaplace.scaled_power hN]; ring
  have hM : M (1 - ((α.re + β.re : ℝ) : ℂ)) =
      Complex.Gamma (2 - α - β) * GouMellinUniform.mixing (2 - α - β) := by
    rw [M_eq (by simp; linarith), show (1 : ℂ) + (1 - ((α.re + β.re : ℝ) : ℂ)) = 2 - α - β by
      rw [← hαβ]; ring]
  rw [hM]
  unfold GouAveraging.average GouMellinUniform.mixing betaFactor
  simp_rw [he]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    unfold phase
    field_simp [hG2]

theorem principal_error_W (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 32 ≤ N →
      ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        ‖average (fun p => pairsW 1 α β (scaled N (freq p))) -
            betaFactor α β * (N : ℂ) ^ (2 - α - β) * M (1 - ((α.re + β.re : ℝ) : ℂ))‖ ≤
          C * (N ^ (3 / 2 + η) * (1 + |α.im|) + N ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) := by
  obtain ⟨B, hB, hb⟩ := primitive_scaled_bound_W hGRH hη hη1
  obtain ⟨Kp, hKp, hPole⟩ := principalPole_bound
  let K : ℝ := B * (Real.log 4 + 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.exp 20 * (2 * K * Kp + K ^ 2), by positivity, ?_⟩
  intro N hN α β hα0 hα1 hβ0 hβ1 him
  have hN0 : 0 < N := by linarith
  have hβim : |β.im| = |α.im| := by
    have hneg : β.im = -α.im := by linarith
    rw [hneg, abs_neg]
  have hc : Continuous (fun p : ℝ × ℝ => pairsW 1 α β (scaled N (freq p))) := by
    simp_rw [pairsW_one]
    have hf : Continuous freq := by unfold freq; fun_prop
    exact ((continuous_smoothedW 1 1 hα0 hN).comp hf).mul ((continuous_smoothedW 1 1 hβ0 hN).comp hf)
  have hp : Continuous (fun p : ℝ × ℝ =>
      gammaKernel (scaled N (freq p)) (1 - α) * gammaKernel (scaled N (freq p)) (1 - β)) := by
    have hsc : Continuous (fun p : ℝ × ℝ => scaled N (freq p)) := by
      unfold scaled GouLaplaceDecay.rate freq; fun_prop
    have hpos (p : ℝ × ℝ) : 0 < (scaled N (freq p)).re := by rw [scaled_re hN0]; positivity
    exact (continuous_const.mul (hsc.cpow continuous_const (fun p => Or.inl (hpos p)))).mul
      (continuous_const.mul (hsc.cpow continuous_const (fun p => Or.inl (hpos p))))
  rw [← principal_average_W hN0 hα1 hβ1 him, GouAveraging.average_sub hc hp]
  have hbound : ∀ᵐ p ∂box,
      ‖pairsW 1 α β (scaled N (freq p)) -
        gammaKernel (scaled N (freq p)) (1 - α) * gammaKernel (scaled N (freq p)) (1 - β)‖ ≤
      (2 * K * Kp + K ^ 2) * (N ^ (3 / 2 + η) * (1 + |α.im|) + N ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) := by
    filter_upwards [freq_bound_ae] with p hfreq
    have hlog4 : Real.log 4 + 2 + |α.im| ≤ (Real.log 4 + 2) * (1 + |α.im|) := by
      have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith [abs_nonneg α.im]
    have hs1 : ‖smoothedTwistW (1 : DirichletCharacter ℂ 1) α (scaled N (freq p)) -
        gammaKernel (scaled N (freq p)) (1 - α)‖ ≤ K * N ^ (1 / 2 + η) * (1 + |α.im|) := by
      have hh := hb 1 1 DirichletCharacter.conductor_one α hα0 hα1 N (freq p) hN hfreq
      simp only [ite_true, Nat.cast_one, mul_one] at hh
      have hnn : 0 ≤ B * N ^ (1 / 2 + η) := by positivity
      exact hh.trans (by dsimp [K]; nlinarith)
    have hs2 : ‖smoothedTwistW (1 : DirichletCharacter ℂ 1) β (scaled N (freq p)) -
        gammaKernel (scaled N (freq p)) (1 - β)‖ ≤ K * N ^ (1 / 2 + η) * (1 + |α.im|) := by
      have hh := hb 1 1 DirichletCharacter.conductor_one β hβ0 hβ1 N (freq p) hN hfreq
      simp only [ite_true, Nat.cast_one, mul_one, hβim] at hh
      have hnn : 0 ≤ B * N ^ (1 / 2 + η) := by positivity
      exact hh.trans (by dsimp [K]; nlinarith)
    have hp1 := hPole α hα0 hα1 N (freq p) hN hfreq
    have hp2 := hPole β hβ0 hβ1 N (freq p) hN hfreq
    rw [pairsW_one]
    have hpd := product_difference (show 0 ≤ K * N ^ (1 / 2 + η) * (1 + |α.im|) by positivity)
      (show 0 ≤ Kp * N by positivity) hs1 hs2 hp1 hp2
    have hpow1 : N ^ (1 / 2 + η) * N = N ^ (3 / 2 + η) := by
      conv_lhs => rhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hpow2 : N ^ (1 / 2 + η) * N ^ (1 / 2 + η) = N ^ (1 + 2 * η) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have h1 : (K * N ^ (1 / 2 + η) * (1 + |α.im|)) * (2 * (Kp * N) + K * N ^ (1 / 2 + η) * (1 + |α.im|)) =
        2 * K * Kp * (N ^ (3 / 2 + η) * (1 + |α.im|)) + K ^ 2 * (N ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) := by
      calc
        _ = 2 * K * Kp * ((N ^ (1 / 2 + η) * N) * (1 + |α.im|)) +
            K ^ 2 * ((N ^ (1 / 2 + η) * N ^ (1 / 2 + η)) * (1 + |α.im|) ^ 2) := by ring
        _ = _ := by rw [hpow1, hpow2]
    rw [h1] at hpd
    exact hpd.trans (by
      have ha : 0 ≤ N ^ (3 / 2 + η) * (1 + |α.im|) := by positivity
      have hb' : 0 ≤ N ^ (1 + 2 * η) * (1 + |α.im|) ^ 2 := by positivity
      nlinarith [sq_nonneg K, mul_pos hK hKp])
  exact (average_bound hbound).trans_eq (by ring)

theorem principal_line_bound_R {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ N : ℝ, 1 ≤ N →
      ‖lineR r N (2 * η) 1‖ ≤ C * N ^ (2 * η) := by
  obtain ⟨Cd, hCd, hdec⟩ := integrandR_decay (show 0 < 2 * η by positivity) (le_rfl : (1 : ℝ) ≤ 1) 1
  have hDcont : ContinuousOn (fun y : ℝ => D 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)) (Icc (-2 : ℝ) 2) := by
    intro y _
    exact ((D_diff 1 (by simp; positivity) (by
      intro h; have hh := congrArg Complex.re h; simp at hh; linarith)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun u : ℝ => ((2 * η : ℝ) : ℂ) + (u : ℂ) * I) y)).continuousWithinAt
  obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn hDcont
  let S : Set ℂ := Icc (2 * η - 1) (2 * η) ×ℂ Icc (-2 : ℝ) 2
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hMcont : ContinuousOn M S := fun z hz =>
    (M_analytic (by linarith [hz.1.1])).continuousAt.continuousWithinAt
  obtain ⟨MM, hMM⟩ := hS.exists_bound_of_continuousOn hMcont
  let C0 : ℝ := max Cd (5 * |MD| * |MM|)
  have hC0 : 0 < C0 := lt_of_lt_of_le hCd (le_max_left _ _)
  let I0 : ℝ := ∫ y : ℝ, (1 + y ^ 2)⁻¹
  have hI0 : 0 ≤ I0 := integral_nonneg fun y => by positivity
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  refine ⟨1 + ‖c‖ * (C0 * I0), by positivity, ?_⟩
  intro r hr N hN
  have hN0 : 0 < N := by linarith
  have hpt (y : ℝ) : ‖integrandR r N 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      N ^ (2 * η) * (C0 * (1 + y ^ 2)⁻¹) := by
    have hpow : ‖(N : ℂ) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ = N ^ (2 * η) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hN0]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    have h1 : ‖integrandR r N 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ =
        N ^ (2 * η) * ‖integrandR r 1 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
      simp only [integrandR, Complex.ofReal_one, Complex.one_cpow, one_mul, mul_assoc, norm_mul, hpow]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN0.le _)
    by_cases hy : 2 ≤ |y|
    · have hh := hdec r hr (2 * η) y ⟨le_rfl, by linarith⟩ hy
      rw [div_eq_mul_inv] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hys : |y| ≤ 2 := (lt_of_not_ge hy).le
      have hyI : y ∈ Icc (-2 : ℝ) 2 := abs_le.mp hys
      have hzS : (((2 * η : ℝ) : ℂ) + (y : ℂ) * I) - (r : ℂ) ∈ S := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp; linarith [hr.2]
        · simp; linarith [hr.1]
        · simpa using hyI
      have hy2 : 1 + y ^ 2 ≤ 5 := by
        have : y ^ 2 ≤ 4 := by nlinarith [sq_abs y, abs_nonneg y]
        linarith
      have hinv5 : (1 / 5 : ℝ) ≤ (1 + y ^ 2)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by positivity) hy2
      simp only [integrandR, Complex.ofReal_one, Complex.one_cpow, one_mul, norm_mul]
      calc
        ‖D 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ * ‖M ((((2 * η : ℝ) : ℂ) + (y : ℂ) * I) - (r : ℂ))‖
            ≤ |MD| * |MM| :=
          mul_le_mul ((hMD y hyI).trans (le_abs_self _)) ((hMM _ hzS).trans (le_abs_self _))
            (norm_nonneg _) (abs_nonneg _)
        _ = (5 * |MD| * |MM|) * (1 / 5) := by ring
        _ ≤ C0 * (1 + y ^ 2)⁻¹ :=
          mul_le_mul (le_max_right _ _) hinv5 (by norm_num) hC0.le
  change ‖c * ∫ y : ℝ, integrandR r N 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [norm_mul]
  calc
    ‖c‖ * ‖∫ y : ℝ, integrandR r N 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ ‖c‖ * ∫ y : ℝ, ‖integrandR r N 1 (((2 * η : ℝ) : ℂ) + (y : ℂ) * I)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ ≤ ‖c‖ * ∫ y : ℝ, N ^ (2 * η) * (C0 * (1 + y ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_inv_one_add_sq.const_mul C0).const_mul _) (Eventually.of_forall hpt))
        (norm_nonneg _)
    _ = ‖c‖ * (N ^ (2 * η) * (C0 * I0)) := by rw [integral_const_mul, integral_const_mul]
    _ ≤ _ := by nlinarith [Real.rpow_nonneg hN0.le (2 * η)]

end
end GouComplexWeights
