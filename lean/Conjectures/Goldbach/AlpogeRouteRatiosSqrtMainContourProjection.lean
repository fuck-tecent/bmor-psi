import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainContours
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal

/- Adapts the verified Mellin inversion and contour-shift framework from
   GouRatiosPointwiseContinuation (commit a606aaa77, Apache-2.0: SelectorTransform,
   SelectorInversion, MellinDirichlet, ContourIntegrand, Contours, MainSeries,
   MainContours, ConductorProjection, Principal) to the shifted square-root weight
   F(u) = (pi / 8) * u^2 * w(u) with Mellin transform (pi / 8) * mellin w (z + 2). -/

open scoped Topology Classical
open Complex Set MeasureTheory Filter
open GouExactSelector GouSelectorTransform GouEulerKernel GouEulerContinuation
  GouReciprocalKernel GouDirichletCoefficients GouConductorProjection GouMainSeries

namespace SqrtMainContour
noncomputable section

private def sinc (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

private def w (x : ℝ) : ℂ := ((Real.exp (20 * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)

private theorem w_eq_weight : w = weight := by
  funext x
  have hs : sinc x = Real.sinc (Real.pi * (x - 1)) := by
    by_cases hx : x = 1
    · simp [sinc, hx]
    · rw [sinc, if_neg hx,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp only [w, weight, GouExactSelector.select, hs]

private def M2 (z : ℂ) : ℂ := ((Real.pi / 8 : ℝ) : ℂ) * mellin weight (z + 2)

private def F2 (x : ℝ) : ℂ := ((Real.pi / 8 : ℝ) : ℂ) * (x : ℂ) ^ (2 : ℕ) * weight x

private theorem M2_eq_M (z : ℂ) : M2 z = ((Real.pi / 8 : ℝ) : ℂ) * M (z + 1) := by
  unfold M2 M
  congr 2
  ring

private theorem F2_continuous : Continuous F2 :=
  (continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul weight_continuous

private theorem F2_mellin (z : ℂ) : mellin F2 z = M2 z := by
  have he : F2 = fun x : ℝ => ((Real.pi / 8 : ℝ) : ℂ) * ((x : ℂ) ^ (2 : ℂ) • weight x) := by
    funext x
    simp only [F2, smul_eq_mul, Complex.cpow_two]
    ring
  rw [he]
  unfold mellin
  have hpull : (fun t : ℝ => (t : ℂ) ^ (z - 1) • (((Real.pi / 8 : ℝ) : ℂ) * ((t : ℂ) ^ (2 : ℂ) • weight t))) =
      fun t : ℝ => ((Real.pi / 8 : ℝ) : ℂ) * ((t : ℂ) ^ (z - 1) • ((t : ℂ) ^ (2 : ℂ) • weight t)) := by
    funext t; simp only [smul_eq_mul]; ring
  rw [hpull, MeasureTheory.integral_const_mul]
  change ((Real.pi / 8 : ℝ) : ℂ) * mellin (fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • weight t) z = M2 z
  rw [mellin_cpow_smul]
  unfold M2
  rfl

private theorem F2_convergent {z : ℂ} (hz : -2 < z.re) : MellinConvergent F2 z := by
  have he : F2 = fun x : ℝ => ((Real.pi / 8 : ℝ) : ℂ) • ((x : ℂ) ^ (2 : ℂ) • weight x) := by
    funext x
    simp only [F2, smul_eq_mul, Complex.cpow_two]
    ring
  rw [he]
  have h1 : MellinConvergent (fun x : ℝ => (x : ℂ) ^ (2 : ℂ) • weight x) z := by
    rw [MellinConvergent.cpow_smul]
    exact weight_mellin_convergent (by simpa using (show 0 < z.re + 2 by linarith))
  exact h1.const_smul _

private theorem M2_analytic {z : ℂ} (hz : -2 < z.re) : AnalyticAt ℂ M2 z := by
  have heq : M2 = fun w : ℂ => ((Real.pi / 8 : ℝ) : ℂ) * M (w + 1) := funext M2_eq_M
  rw [heq]
  exact analyticAt_const.mul ((M_analytic (by simp; linarith)).comp (analyticAt_id.add analyticAt_const))

private theorem M2_decay (a b : ℝ) (ha : -2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      x ∈ Icc a b → 1 ≤ |y| →
        ‖M2 ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * |y| ^ (x + 3 / 2) * Real.exp (-(Real.pi / 3) * |y|) := by
  obtain ⟨C, hC, hbd⟩ := M_decay (a + 1) (b + 1) (by linarith)
  refine ⟨(Real.pi / 8) * C, by positivity, ?_⟩
  intro x y hx hy
  have h1 := hbd (x + 1) y ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy
  have he : ((x : ℂ) + (y : ℂ) * I) + 1 = ((x + 1 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
  rw [M2_eq_M, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), he]
  calc
    (Real.pi / 8) * ‖M (((x + 1 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ (Real.pi / 8) * (C * |y| ^ ((x + 1) + 1 / 2) * Real.exp (-(Real.pi / 3) * |y|)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((Real.pi / 8) * C) * |y| ^ (x + 3 / 2) * Real.exp (-(Real.pi / 3) * |y|) := by
        rw [show (x + 1) + 1 / 2 = x + 3 / 2 by ring]; ring

private theorem poly_seven_exp_decay {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 1 ≤ |y| →
      (1 + |y|) ^ (5 : ℕ) * Real.exp (-c * |y|) ≤ K / (1 + y ^ 2) := by
  have h7 : ∀ t : ℝ, 0 ≤ t → (c * t) ^ 7 / (7 : ℕ).factorial ≤ Real.exp (c * t) := by
    intro t ht
    exact (Finset.single_le_sum (f := fun i : ℕ => (c * t) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hc.le ht) i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by norm_num : 7 < 8))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hc.le ht) 8)
  refine ⟨(2 ^ 7 * ((7 : ℕ).factorial : ℝ)) / c ^ 7, by positivity, ?_⟩
  intro y hy
  have h1y : 1 + |y| ≤ 2 * |y| := by linarith
  have h1y2 : 1 + y ^ 2 ≤ 2 * |y| ^ 2 := by nlinarith [sq_abs y]
  have hprod : (1 + |y|) ^ (5 : ℕ) * (1 + y ^ 2) ≤ (2 : ℝ) ^ 7 * |y| ^ 7 := by
    have h5 : (1 + |y|) ^ (5 : ℕ) ≤ (2 * |y|) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1y 5
    have hm := mul_le_mul h5 h1y2 (by positivity) (by positivity)
    have h6 : (2 * |y|) ^ (5 : ℕ) * (2 * |y| ^ 2) = (2 : ℝ) ^ 6 * |y| ^ 7 := by ring
    rw [h6] at hm
    nlinarith [pow_nonneg (abs_nonneg y) 7]
  have hexp := h7 |y| (abs_nonneg y)
  have hexp' : |y| ^ 7 * Real.exp (-c * |y|) ≤ ((7 : ℕ).factorial : ℝ) / c ^ 7 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul : (c * |y|) ^ 7 ≤ Real.exp (c * |y|) * ((7 : ℕ).factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp hexp
    rw [mul_pow] at hmul
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    (1 + |y|) ^ (5 : ℕ) * Real.exp (-c * |y|) * (1 + y ^ 2)
      = ((1 + |y|) ^ (5 : ℕ) * (1 + y ^ 2)) * Real.exp (-c * |y|) := by ring
    _ ≤ ((2 : ℝ) ^ 7 * |y| ^ 7) * Real.exp (-c * |y|) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = (2 : ℝ) ^ 7 * (|y| ^ 7 * Real.exp (-c * |y|)) := by ring
    _ ≤ (2 : ℝ) ^ 7 * (((7 : ℕ).factorial : ℝ) / c ^ 7) :=
        mul_le_mul_of_nonneg_left hexp' (by positivity)
    _ = (2 ^ 7 * ((7 : ℕ).factorial : ℝ)) / c ^ 7 := by ring

private theorem M2_vertical {a : ℝ} (ha : -2 < a) (ha2 : a ≤ 3 / 2) :
    VerticalIntegrable M2 a := by
  obtain ⟨B, hB, hM⟩ := M2_decay a a ha
  obtain ⟨K, hK, hbd⟩ := poly_seven_exp_decay (show 0 < Real.pi / 3 by positivity)
  apply GouPolynomialDecay.integrable_of_decay (C := B * K) ?_ ?_
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact (M2_analytic (by simpa using ha)).continuousAt.comp (by fun_prop)
  · intro y hy
    have hp : |y| ^ (a + 3 / 2) ≤ (1 + |y|) ^ (5 : ℕ) := by
      calc
        |y| ^ (a + 3 / 2) ≤ |y| ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = |y| ^ (5 : ℕ) := Real.rpow_natCast _ 5
        _ ≤ (1 + |y|) ^ (5 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 5
    calc
      ‖M2 ((a : ℂ) + (y : ℂ) * I)‖
        ≤ B * |y| ^ (a + 3 / 2) * Real.exp (-(Real.pi / 3) * |y|) := hM a y ⟨le_rfl, le_rfl⟩ (by linarith)
      _ ≤ B * (1 + |y|) ^ (5 : ℕ) * Real.exp (-(Real.pi / 3) * |y|) := by gcongr
      _ = B * ((1 + |y|) ^ (5 : ℕ) * Real.exp (-(Real.pi / 3) * |y|)) := by ring
      _ ≤ B * (K / (1 + y ^ 2)) := mul_le_mul_of_nonneg_left (hbd y (by linarith)) hB.le
      _ = (B * K) / (1 + y ^ 2) := by ring

private theorem inversion2 {a x : ℝ} (ha : -2 < a) (ha2 : a ≤ 3 / 2) (hx : 0 < x) :
    mellinInv a M2 x = F2 x := by
  have he : mellin F2 = M2 := funext F2_mellin
  rw [← he]
  apply mellinInv_mellin_eq a F2 hx
  · exact F2_convergent (by simpa using ha)
  · rw [he]; exact M2_vertical ha ha2
  · exact F2_continuous.continuousAt

private theorem F2_nat (k : ℕ) : F2 k = if k = 1 then ((Real.pi / 8 : ℝ) : ℂ) else 0 := by
  simp only [F2, weight, select_nat]
  split_ifs with hk <;> simp [hk]

private theorem inversion_series2 {a : ℕ → ℂ} {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) (hσ2 : σ ≤ 3 / 2)
    (ha : LSeriesSummable a (σ : ℂ)) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x) := by
  let G : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n * (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I)
  have hM : Integrable (fun y : ℝ => M2 ((σ : ℂ) + (y : ℂ) * I)) := M2_vertical (by linarith) hσ2
  have hGc (n : ℕ) : Continuous (G n) := by
    by_cases hn : n = 0
    · simp only [G, hn, LSeries.term_zero, zero_mul]; exact continuous_const
    · have hterm : Continuous (fun y : ℝ => LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n) := by
        simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        exact continuous_const.mul
          (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hn))).continuous).comp (by fun_prop))
      have hxp : Continuous (fun y : ℝ => (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) :=
        ((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))).continuous).comp (by fun_prop)
      have hm : Continuous (fun y : ℝ => M2 ((σ : ℂ) + (y : ℂ) * I)) := by
        apply continuous_iff_continuousAt.mpr
        intro y
        exact (M2_analytic (by simp; linarith)).continuousAt.comp (by fun_prop)
      exact (hterm.mul hxp).mul hm
  have hGn (n : ℕ) (y : ℝ) : ‖G n y‖ ≤ (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖) * ‖M2 ((σ : ℂ) + (y : ℂ) * I)‖ := by
    dsimp [G]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have ht : ‖LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    calc
      _ ≤ (‖LSeries.term a (σ : ℂ) n‖ * x ^ σ) * ‖M2 ((σ : ℂ) + (y : ℂ) * I)‖ := by gcongr; exact ht.le
      _ = _ := by ring
  have hGi (n : ℕ) : Integrable (G n) :=
    (hM.norm.const_mul (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖)).mono'
      (hGc n).aestronglyMeasurable (Eventually.of_forall (hGn n))
  have hsum : Summable (fun n : ℕ => ∫ y : ℝ, ‖G n y‖) := by
    have hb : Summable (fun n : ℕ => (x ^ σ * (∫ y : ℝ, ‖M2 ((σ : ℂ) + (y : ℂ) * I)‖)) * ‖LSeries.term a (σ : ℂ) n‖) :=
      ha.norm.mul_left _
    apply hb.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
    have hh := integral_mono (hGi n).norm (hM.norm.const_mul (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖)) (hGn n)
    rw [integral_const_mul] at hh
    convert hh using 1 <;> ring
  have hterm_eq (n : ℕ) :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, G n y) =
        if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x) := by
    by_cases hn : n = 0
    · simp [G, hn]
    · rw [if_neg hn]
      have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hinv := inversion2 (a := σ) (by linarith) hσ2 (div_pos hnR hx)
      unfold mellinInv at hinv
      simp only [Complex.real_smul, smul_eq_mul] at hinv
      have hg : (∫ y : ℝ, G n y) =
          a n * (∫ y : ℝ, (Complex.ofReal ((n : ℝ) / x)) ^ (-((σ : ℂ) + (y : ℂ) * I)) * M2 ((σ : ℂ) + (y : ℂ) * I)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          dsimp [G]
          rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hx.le,
            Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_neg]
          simp only [div_eq_mul_inv, inv_inv]
          ring
      rw [hg, ← mul_assoc, mul_comm _ (a n), mul_assoc, hinv]
  have hsumm_int : Summable (fun n : ℕ => ∫ y : ℝ, G n y) :=
    Summable.of_norm_bounded hsum (fun n => MeasureTheory.norm_integral_le_integral_norm _)
  have hsumm_out : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x)) := by
    simpa only [hterm_eq] using hsumm_int.mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
  refine ⟨hsumm_out, ?_⟩
  have he (y : ℝ) : ∑' n : ℕ, G n y =
      (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I) := by
    have hh := (((ha.of_re_le_re (by simp : (σ : ℂ).re ≤ ((σ : ℂ) + (y : ℂ) * I).re)).hasSum).mul_right
      ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I))).mul_right (M2 ((σ : ℂ) + (y : ℂ) * I))
    rw [hh.tsum_eq]
    unfold LSeries
    ring
  have hi : (∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I)) =
      ∑' n : ℕ, ∫ y : ℝ, G n y := by
    simp_rw [← he]
    exact (integral_tsum_of_summable_integral_norm hGi hsum).symm
  rw [hi, ← tsum_mul_left]
  exact tsum_congr hterm_eq

private def integrand2 (x : ℝ) (q : ℕ) (z : ℂ) : ℂ := (x : ℂ) ^ z * D q z * M2 z
private def regular2 (x : ℝ) (q : ℕ) (z : ℂ) : ℂ := (x : ℂ) ^ z * Dregular q z * M2 z
private def line2 (x a : ℝ) (q : ℕ) : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, integrand2 x q ((a : ℂ) + (y : ℂ) * I))

private theorem integrand2_decay {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u y : ℝ,
      u ∈ Icc δ (3 / 2) → 2 ≤ |y| → ‖integrand2 x q ((u : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2) := by
  obtain ⟨A, hA, hD⟩ := GouEulerGlobalBound.D_large_bound hδ q
  obtain ⟨B, hB, hM⟩ := M2_decay δ (3 / 2) (by linarith)
  obtain ⟨K, hK, hKbd⟩ := poly_seven_exp_decay (show 0 < Real.pi / 3 by positivity)
  refine ⟨x ^ (3 / 2 : ℝ) * A * B * K, by positivity, ?_⟩
  intro u y hu hy
  have hp : ‖(x : ℂ) ^ ((u : ℂ) + (y : ℂ) * I)‖ ≤ x ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    simpa using hu.2
  have hd := hD ((u : ℂ) + (y : ℂ) * I) (by simpa using hu.1) (by simpa using hu.2) (by simpa using hy)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hd
  have hm := hM u y hu (by linarith)
  have hpow : |y| ^ (u + 3 / 2) ≤ (1 + |y|) ^ (3 : ℕ) := by
    calc
      |y| ^ (u + 3 / 2) ≤ |y| ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2])
      _ = |y| ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ ≤ (1 + |y|) ^ (3 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 3
  have hm' : ‖M2 ((u : ℂ) + (y : ℂ) * I)‖ ≤ B * (1 + |y|) ^ (3 : ℕ) * Real.exp (-(Real.pi / 3) * |y|) := by
    apply hm.trans; gcongr
  rw [integrand2, norm_mul, norm_mul]
  calc
    _ ≤ (x ^ (3 / 2 : ℝ) * (A * (1 + |y|) ^ 2)) * (B * (1 + |y|) ^ (3 : ℕ) * Real.exp (-(Real.pi / 3) * |y|)) := by gcongr
    _ = (x ^ (3 / 2 : ℝ) * A * B) * ((1 + |y|) ^ (5 : ℕ) * Real.exp (-(Real.pi / 3) * |y|)) := by ring
    _ ≤ (x ^ (3 / 2 : ℝ) * A * B) * (K / (1 + y ^ 2)) := mul_le_mul_of_nonneg_left (hKbd y (by linarith)) (by positivity)
    _ = _ := by ring

private theorem integrand2_vertical {a x : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (ha2 : a ≤ 3 / 2) (hx : 1 ≤ x) (q : ℕ) :
    VerticalIntegrable (integrand2 x q) a := by
  obtain ⟨C, hC, hbd⟩ := integrand2_decay ha hx q
  apply GouPolynomialDecay.integrable_of_decay ?_ (fun y hy => hbd a y ⟨le_rfl, ha2⟩ hy)
  apply continuous_iff_continuousAt.mpr
  intro y
  have hdiff : DifferentiableAt ℂ (integrand2 x q) ((a : ℂ) + (y : ℂ) * I) :=
    (((GouContourIntegrand.power_analytic (by linarith : 0 < x) _).differentiableAt).mul
      (GouContourIntegrand.D_diff q (by simpa using ha) (fun he => ha1 (by simpa using congrArg Complex.re he)))).mul
      (M2_analytic (by simp; linarith)).differentiableAt
  exact hdiff.continuousAt.comp (f := fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (by fun_prop)

private theorem nonprincipal_shift2 {x a b : ℝ} (hx : 1 ≤ x) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 / 2)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) {q : ℕ} (hq : 1 < q) :
    (∫ y : ℝ, integrand2 x q ((b : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, integrand2 x q ((a : ℂ) + (y : ℂ) * I) := by
  obtain ⟨C, hC, hdec⟩ := integrand2_decay ha hx q
  have hreg_eq : ∀ {z : ℂ}, 0 < z.re → z ≠ 1 → regular2 x q z = integrand2 x q z := by
    intro z hz hz1
    rw [regular2, integrand2, Dregular_eq q hq (by intro h; rw [h, Complex.zero_re] at hz; linarith) hz1]
  have hreg_an : ∀ {z : ℂ}, 0 < z.re → AnalyticAt ℂ (regular2 x q) z := by
    intro z hz
    exact (((GouContourIntegrand.power_analytic (by linarith : 0 < x) z).mul
      (Dregular_analytic q hz)).mul (M2_analytic (by linarith)))
  have hline_a : (fun y : ℝ => regular2 x q ((a : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => integrand2 x q ((a : ℂ) + (y : ℂ) * I) := by
    funext y; exact hreg_eq (by simpa using ha) (fun h => ha1 (by simpa using congrArg Complex.re h))
  have hline_b : (fun y : ℝ => regular2 x q ((b : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => integrand2 x q ((b : ℂ) + (y : ℂ) * I) := by
    funext y; exact hreg_eq (by simpa using ha.trans hab) (fun h => hb1 (by simpa using congrArg Complex.re h))
  have hc : ContinuousOn (regular2 x q) {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := fun z hz =>
    (hreg_an (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hl : Integrable (fun y : ℝ => regular2 x q ((a : ℂ) + (y : ℂ) * I)) := by
    rw [hline_a]; exact integrand2_vertical ha ha1 (hab.le.trans hb) hx q
  have hr : Integrable (fun y : ℝ => regular2 x q ((b : ℂ) + (y : ℂ) * I)) := by
    rw [hline_b]; exact integrand2_vertical (ha.trans hab) hb1 hb hx q
  have hh := GouContourBase.vertical_integral_eq_of_simplePole
    (f := regular2 x q) (g := regular2 x q) (p := (((a + b) / 2 : ℝ) : ℂ)) (r := 0) (A := 2)
    (by simp; linarith : a < (((a + b) / 2 : ℝ) : ℂ).re)
    (by simp; linarith : (((a + b) / 2 : ℝ) : ℂ).re < b) hC.le hc
    (fun z hz _ _ => (hreg_an (ha.trans hz)).differentiableAt)
    (fun z _ _ _ => by simp) hl hr ?_
  · simpa only [hline_a, hline_b, mul_zero, add_zero] using hh
  · intro u hu y hy
    rw [hreg_eq (by simpa using ha.trans_le hu.1) (by
      intro h; have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy; norm_num at hy)]
    exact hdec u y ⟨hu.1, hu.2.trans hb⟩ hy

private theorem K_eq_D {q : ℕ} (hq : 0 < q) (z : ℂ) :
    ((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta z *
      (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2 else 1) *
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) = D q z := by
  have hinv := GouFiniteEulerExpansion.inverse_one q hq.ne'
  have hfe : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) = finiteEuler q (1 - z) := by
    unfold finiteEuler
    apply Finset.prod_congr rfl
    intro p _
    congr 2; ring
  unfold D FP GouEulerKernel.F
  rw [hfe, ← hinv, div_eq_mul_inv, inv_pow]
  ring

private theorem K1_eq_SS (h : ℕ) (hh : 0 < h) :
    GouDirichletCoefficients.K 1 h = if Even h then (SS h : ℂ) else 0 := by
  have hp := GouConductorProjection.projection 1 h zero_lt_one hh
  have hc : coefficient 1 h = GouDirichletCoefficients.K 1 h := by
    unfold coefficient count
    simp
  rw [hc] at hp
  simpa only [one_dvd, true_and, Nat.totient_one, Nat.cast_one, one_mul] using hp

private theorem main_result (N : ℕ) (hN : 2 ≤ N) (he : Even N) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 8) :
    let F : ℝ → ℝ := fun u => (Real.pi / 8) * u ^ 2 * (w u).re
    let z : ℝ → ℂ := fun y => (d : ℂ) + (y : ℂ) * Complex.I
    let f : ℝ → ℂ := fun y =>
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        (count q : ℂ) * ((N : ℂ) / q) ^ (z y) * D q (z y)) * M2 (z y)
    MeasureTheory.Integrable f ∧
    Summable (fun h : ℕ => if 0 < h ∧ Even h then SS h * F ((h : ℝ) / N) else 0) ∧
    (∫ y : ℝ, f y) / ((2 * Real.pi : ℝ) : ℂ) +
        ((∑' h : ℕ, if 0 < h ∧ Even h then SS h * F ((h : ℝ) / N) else 0) : ℂ) =
      (((N.totient : ℝ) * SS N * (Real.pi / 8) : ℝ) : ℂ) := by
  dsimp only
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  let F : ℝ → ℝ := fun u => (Real.pi / 8) * u ^ 2 * (w u).re
  let z : ℝ → ℂ := fun y => (d : ℂ) + (y : ℂ) * Complex.I
  let f : ℝ → ℂ := fun y =>
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
      (count q : ℂ) * ((N : ℂ) / q) ^ (z y) * D q (z y)) * M2 (z y)
  have hf_eq : f = fun y : ℝ =>
      ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), (count q : ℂ) * integrand2 ((N : ℝ) / q) q (z y) := by
    funext y
    dsimp [f, integrand2]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    ring
  have hf_int : Integrable f := by
    rw [hf_eq]
    apply integrable_finsetSum
    intro q hq
    have hqN : q ∈ N.divisors := (Finset.mem_filter.mp hq).1
    exact (integrand2_vertical hd (by linarith) (by linarith)
      (GouMainContours.quotient_ge_one hN0 hqN) q).const_mul (count q : ℂ)
  -- Inversion for q = 1 on Re = 3/2
  have hK1_hasSum : ∀ {s : ℂ}, 1 < s.re → HasSum (LSeries.term (GouDirichletCoefficients.K 1) s) (D 1 s) := by
    intro s hs
    have h := GouDirichletCoefficients.coefficient_hasSum 1 zero_lt_one hs
    simp only [Nat.cast_one, Complex.one_cpow, one_mul] at h
    apply h.congr_fun
    intro n
    by_cases hn : n = 0
    · simp [hn, GouDirichletCoefficients.K, GouRamanujanCoefficient.ramanujan, GouSingularSeries.scoeff]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]
  have hK1_summ : LSeriesSummable (GouDirichletCoefficients.K 1) ((3 / 2 : ℝ) : ℂ) :=
    (hK1_hasSum (by norm_num)).summable
  have hK1_inv := inversion_series2 (a := GouDirichletCoefficients.K 1) (x := (N : ℝ)) (σ := 3 / 2)
    hNR (by norm_num) le_rfl hK1_summ
  have hK1_term_eq : ∀ h : ℕ,
      (if h = 0 then (0 : ℂ) else GouDirichletCoefficients.K 1 h * F2 ((h : ℝ) / N)) =
        (((if 0 < h ∧ Even h then SS h * F ((h : ℝ) / N) else 0 : ℝ)) : ℂ) := by
    intro h
    by_cases hh : h = 0
    · simp [hh]
    · have hhpos : 0 < h := Nat.pos_of_ne_zero hh
      rw [if_neg hh, K1_eq_SS h hhpos]
      by_cases heh : Even h
      · rw [if_pos heh, if_pos ⟨hhpos, heh⟩]
        dsimp [F2, F]
        rw [w_eq_weight]
        have hwr : (weight ((h : ℝ) / N)).re = GouExactSelector.select ((h : ℝ) / N) := rfl
        rw [hwr, weight]
        push_cast
        ring
      · rw [if_neg heh, if_neg (fun h' => heh h'.2)]
        simp
  have hF_summ : Summable (fun h : ℕ => if 0 < h ∧ Even h then SS h * F ((h : ℝ) / N) else 0) := by
    have h1 := hK1_inv.1
    simp_rw [hK1_term_eq] at h1
    exact Complex.summable_ofReal.mp h1
  refine ⟨hf_int, hF_summ, ?_⟩
  -- Line integral for q = 1 on Re = 3/2
  have hline1 : line2 (N : ℝ) (3 / 2) 1 =
      ∑' h : ℕ, if 0 < h ∧ Even h then (SS h : ℂ) * (F ((h : ℝ) / N) : ℂ) else 0 := by
    have h1 := hK1_inv.2
    have hL : ∀ y : ℝ, LSeries (GouDirichletCoefficients.K 1) (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
        D 1 (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) :=
      fun y => (hK1_hasSum (by simp; norm_num)).tsum_eq
    have hterm_c : ∀ h : ℕ,
        (if h = 0 then (0 : ℂ) else GouDirichletCoefficients.K 1 h * F2 ((h : ℝ) / N)) =
          if 0 < h ∧ Even h then (SS h : ℂ) * (F ((h : ℝ) / N) : ℂ) else 0 := by
      intro h
      rw [hK1_term_eq h]
      split_ifs <;> push_cast <;> rfl
    simp_rw [hL, hterm_c] at h1
    rw [line2]
    exact h1
  -- Full sum on Re = 3/2 for all q | N
  have hall_inv := (inversion_series2 (a := coefficient N) (x := (N : ℝ)) (σ := 3 / 2)
    hNR (by norm_num) le_rfl (coefficient_summable N (by norm_num))).2
  have hall_L : ∀ y : ℝ, LSeries (coefficient N) (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
      combinedD N (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    fun y => coefficient_series N (by simp; norm_num)
  simp_rw [hall_L, Complex.ofReal_natCast] at hall_inv
  have hall_RHS : (∑' h : ℕ, if h = 0 then (0 : ℂ) else coefficient N h * F2 ((h : ℝ) / N)) =
      (((N.totient : ℝ) * SS N * (Real.pi / 8) : ℝ) : ℂ) := by
    have hterm_all : ∀ h : ℕ,
        (if h = 0 then (0 : ℂ) else coefficient N h * F2 ((h : ℝ) / N)) =
          if h = N then (((N.totient : ℝ) * SS N * (Real.pi / 8) : ℝ) : ℂ) else 0 := by
      intro h
      by_cases hh : h = 0
      · subst h; simp [hN0.ne]
      · rw [if_neg hh, projection N h hN0 (Nat.pos_of_ne_zero hh)]
        by_cases hdvd : N ∣ h
        · obtain ⟨k, rfl⟩ := hdvd
          have hNC : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
          rw [Nat.cast_mul, mul_div_cancel_left₀ _ hNC, F2_nat]
          by_cases hk1 : k = 1
          · subst hk1
            simp only [mul_one, dvd_refl, he, and_self, ite_true]
            push_cast
            ring
          · have hne : N * k ≠ N := fun hn => hk1 ((mul_eq_left₀ hN0.ne').mp hn)
            rw [if_neg hk1, mul_zero, if_neg hne]
        · have hne : h ≠ N := fun heq => hdvd (heq ▸ dvd_refl N)
          rw [if_neg (fun h' => hdvd h'.1), zero_mul, if_neg hne]
    simp_rw [hterm_all]
    simp
  have hsum_32 : (∑ q ∈ N.divisors, (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) =
      (((N.totient : ℝ) * SS N * (Real.pi / 8) : ℝ) : ℂ) := by
    have hint_sum : ∀ y : ℝ,
        (N : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          combinedD N (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          M2 (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
        ∑ q ∈ N.divisors, (count q : ℂ) * integrand2 ((N : ℝ) / q) q (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      intro y
      rw [combinedD, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have hp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hq
      dsimp [integrand2]
      have hdiv : (((N : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
          (N : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / (q : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
        rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity : 0 ≤ (N : ℝ)) hp.le,
          Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [hdiv, Complex.cpow_neg]
      ring
    simp_rw [hint_sum] at hall_inv
    rw [integral_finsetSum _ (fun q hq => (integrand2_vertical (by norm_num) (by norm_num) le_rfl
      (GouMainContours.quotient_ge_one hN0 hq) q).const_mul (count q : ℂ)), Finset.mul_sum] at hall_inv
    rw [← hall_RHS, ← hall_inv]
    apply Finset.sum_congr rfl
    intro q _
    rw [integral_const_mul, line2]
    ring
  -- Split N.divisors into q = 1, q = 2, and q >= 3
  have hsplit_div :
      (∑ q ∈ N.divisors, (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) =
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) +
        line2 (N : ℝ) (3 / 2) 1 := by
    have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hN0.ne'
    have hrew : (∑ q ∈ N.divisors, (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) =
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) +
        (∑ q ∈ N.divisors.filter (fun q => ¬ 3 ≤ q), (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hrew]
    congr 1
    have hsmall : ∑ q ∈ N.divisors.filter (fun q => ¬ 3 ≤ q), (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q =
        (count 1 : ℂ) * line2 ((N : ℝ) / 1) (3 / 2) 1 := by
      have h1in : 1 ∈ N.divisors.filter (fun q => ¬ 3 ≤ q) := Finset.mem_filter.mpr ⟨h1mem, by omega⟩
      rw [← Finset.add_sum_erase _ _ h1in]
      have hrest : ∑ q ∈ (N.divisors.filter (fun q => ¬ 3 ≤ q)).erase 1,
          (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqne1 : q ≠ 1 := (Finset.mem_erase.mp hq).1
        have hqdiv := Finset.mem_filter.mp (Finset.mem_erase.mp hq).2
        have hqpos : 0 < q := Nat.pos_of_mem_divisors hqdiv.1
        have hqlt3 : ¬ 3 ≤ q := hqdiv.2
        have hq2 : q = 2 := by omega
        subst hq2
        rw [GouPrincipal.count_two, Nat.cast_zero, zero_mul]
      rw [hrest, add_zero, Nat.cast_one]
    rw [hsmall]
    simp [count]
  -- Shift every q >= 3 from 3/2 to d
  have hshift_sum :
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q) =
      (∫ y : ℝ, f y) / ((2 * Real.pi : ℝ) : ℂ) := by
    have hshift_each : ∀ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        (count q : ℂ) * line2 ((N : ℝ) / q) (3 / 2) q =
          (count q : ℂ) * line2 ((N : ℝ) / q) d q := by
      intro q hq
      obtain ⟨hqN, hq3⟩ := Finset.mem_filter.mp hq
      unfold line2
      rw [nonprincipal_shift2 (GouMainContours.quotient_ge_one hN0 hqN) hd (by linarith) le_rfl
        (by linarith) (by norm_num) (by omega)]
    rw [Finset.sum_congr rfl hshift_each, hf_eq,
      integral_finsetSum _ (fun q hq => (integrand2_vertical hd (by linarith) (by linarith)
        (GouMainContours.quotient_ge_one hN0 (Finset.mem_filter.mp hq).1) q).const_mul (count q : ℂ)),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    rw [integral_const_mul, line2]
    push_cast
    ring
  rw [← hshift_sum, ← hline1, ← hsplit_div, hsum_32]

end
end SqrtMainContour

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let count : ℕ → ℕ := fun q =>
      if hq : q = 0 then 0 else
        letI : NeZero q := ⟨hq⟩
        if q=1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card
    let K : ℕ → ℂ → ℂ := fun q z =>
      ((q : ℂ)/(q.totient : ℂ))^2 * riemannZeta z *
        (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (1-2/(p : ℂ)+(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2 else 1) *
        (∏ p ∈ q.primeFactors, (1-(p : ℂ)^(z-1)))
    let F : ℝ → ℝ := fun u => (Real.pi/8)*u^2*(w u).re
    ∀ (N : ℕ), 2 ≤ N → Even N → ∀ d : ℝ, 0 < d → d ≤ 1/8 →
      let z := fun y : ℝ => (d : ℂ)+(y : ℂ)*Complex.I
      let f := fun y : ℝ =>
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          (count q : ℂ)*((N : ℂ)/q)^(z y)*K q (z y)) *
          (Real.pi/8 : ℝ) * mellin w (z y+2)
      MeasureTheory.Integrable f ∧
      Summable (fun h : ℕ => if 0 < h ∧ Even h then SS h*F ((h : ℝ)/N) else 0) ∧
      (∫ y : ℝ, f y)/((2*Real.pi : ℝ) : ℂ) +
          ((∑' h : ℕ, if 0 < h ∧ Even h then SS h*F ((h : ℝ)/N) else 0) : ℂ) =
        (((N.totient : ℝ)*SS N*(Real.pi/8) : ℝ) : ℂ)) := by
  classical
  intro sinc w C₀ SS count K F N hN he d hd hd1 z f
  have hcount : count = GouConductorProjection.count := rfl
  have hSS : SS = GouConductorProjection.SS := rfl
  have hw : w = SqrtMainContour.w := rfl
  have hres := SqrtMainContour.main_result N hN he d hd hd1
  have hfeq : f = fun y : ℝ =>
      (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        (GouConductorProjection.count q : ℂ) * ((N : ℂ) / q) ^ (z y) *
          GouEulerKernel.D q (z y)) *
        SqrtMainContour.M2 (z y) := by
    funext y
    dsimp only [f]
    rw [mul_assoc]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
      rw [hcount]
      dsimp only [K]
      rw [SqrtMainContour.K_eq_D (by omega)]
    · dsimp only [SqrtMainContour.M2]
      rw [hw, SqrtMainContour.w_eq_weight]
  rw [hfeq, hSS]
  have hF_eq : F = fun u => (Real.pi / 8) * u ^ 2 * (SqrtMainContour.w u).re := rfl
  rw [hF_eq]
  exact hres
