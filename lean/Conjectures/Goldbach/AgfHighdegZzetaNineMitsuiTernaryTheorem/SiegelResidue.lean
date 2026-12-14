import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelTaylor

/- Adapted from zc635, QGold5Siegel2, Apache-2.0.
The Taylor disk has variable radius to accommodate arbitrary extension degrees. -/
open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology
noncomputable section
namespace CMGoldNine

private lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 2 * (A / τ) ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 1 + 2 * τ) (hzε : (5 / τ) * (z - 1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A * Q ^ 2) / (1 + 4 * τ) ^ n)
    (ha0 : 1 - R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n * z ^ n) ≤ R / (z - 1)) :
    ((z - 1) / (2 * z)) * Q ^ (-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith only [hQ])
  have hz0 : 0 < z := by linarith only [hz]
  let N : ℕ := ⌈(5 / τ) * Real.log Q⌉₊
  have hNlo : (5 / τ) * Real.log Q ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < (5 / τ) * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by
    have : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  have hρ : 0 < z / (1 + 4 * τ) := by positivity
  have hρ1 : z / (1 + 4 * τ) ≤ 1 - τ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hz1, hτ1, hτ]
  have hlogρ : Real.log (z / (1 + 4 * τ)) ≤ -τ := by
    linarith only [Real.log_le_sub_one_of_pos hρ, hρ1]
  have hdecay : (z / (1 + 4 * τ)) ^ N ≤ Q ^ (-5 : ℝ) := by
    calc (z / (1 + 4 * τ)) ^ N
        = Real.exp (Real.log (z / (1 + 4 * τ)) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ]
      _ ≤ Real.exp ((-τ) * ((5 / τ) * Real.log Q)) := by
          apply Real.exp_le_exp.2
          exact (mul_le_mul_of_nonneg_right hlogρ (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonpos_left hNlo (neg_nonpos.mpr hτ.le))
      _ = Q ^ (-5 : ℝ) := by
          rw [Real.rpow_def_of_pos hQ0]
          congr 1
          field_simp
  have htail : (A * Q ^ 2) * (z / (1 + 4 * τ)) ^ N / (1 - z / (1 + 4 * τ)) ≤ 1 / 2 := by
    have hden : τ ≤ 1 - z / (1 + 4 * τ) := by linarith only [hρ1]
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0.le, Real.rpow_natCast]
    calc (A * Q ^ 2) * (z / (1 + 4 * τ)) ^ N / (1 - z / (1 + 4 * τ))
        ≤ (A * Q ^ 2) * Q ^ (-5 : ℝ) / τ :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) hτ hden
      _ = (A / τ) / Q ^ 3 := by rw [hQ5]; field_simp [hQ0.ne']
      _ ≤ (Q / 2) / Q ^ 3 := div_le_div_of_nonneg_right (by linarith only [hQA]) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hQ0 3)]
          have : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
          nlinarith only [hQ0, this]
  have hres := OAI.LargePrimeGaps.residue_lower_bound_of_taylor
    (by positivity : 0 ≤ A * Q ^ 2) (by positivity : (0 : ℝ) < 1 + 4 * τ) hz
    (by linarith only [hz1, hτ]) hb ha0 ha hN1 hv htail
  have hzN : z ^ N ≤ z * Q ^ ε := by
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    calc z ^ N
        = Real.exp (Real.log z * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z * ((5 / τ) * Real.log Q + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNhi.le hlogz_pos.le)
      _ = Real.exp (Real.log z) * Real.exp ((5 / τ) * Real.log z * Real.log Q) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ z * Real.exp (ε * Real.log Q) := by
          rw [Real.exp_log hz0]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz0.le
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ 5 / τ)).trans hzε) hlogQ.le
      _ = z * Q ^ ε := by rw [Real.rpow_def_of_pos hQ0, mul_comm (Real.log Q) ε]
  have hR_nn : 0 ≤ R := by
    have : 0 < (z - 1) / 2 := by linarith only [hz]
    have : 0 < R * z ^ N := lt_of_lt_of_le this hres
    exact le_of_lt (pos_of_mul_pos_left this (pow_nonneg hz0.le N))
  have hQeps_pos : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 ε
  rw [Real.rpow_neg hQ0.le]
  calc ((z - 1) / (2 * z)) * (Q ^ ε)⁻¹
      = ((z - 1) / 2) / (z * Q ^ ε) := by field_simp [hz0.ne', hQeps_pos.ne']
    _ ≤ (R * z ^ N) / (z * Q ^ ε) := div_le_div_of_nonneg_right hres (by positivity)
    _ ≤ (R * (z * Q ^ ε)) / (z * Q ^ ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN hR_nn) (by positivity)
    _ = R := mul_div_cancel_right₀ R (by positivity)


/-- Regularize the product at its simple pole and control its boundary values. -/
private lemma regularized_bound {F P : ℂ → ℂ} {B L τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hF : Differentiable ℂ F)
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖F s‖ ≤ L)
    (hP : DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ B) :
    let Q : ℂ → ℂ := fun s => F s * P s
    let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Q
    DiffContOnCl ℂ H (Metric.ball 2 (1 + 4 * τ)) ∧
      ∀ s ∈ Metric.sphere (2 : ℂ) (1 + 4 * τ), ‖H s‖ ≤ (17 * L + (2 * L) / (4 * τ)) * B := by
  intro Q H
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 - 8 * τ < s.re} :=
    hF.differentiableOn.mul hP
  have hball_sub_re : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), 1 - 8 * τ < s.re := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ 1 + 4 * τ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist, hτ]
  have hsub : Metric.closedBall (2 : ℂ) (1 + 4 * τ) ⊆ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) :=
    Metric.closedBall_subset_closedBall (by linarith only [hτ1])
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 - 8 * τ < s.re} := by
    have hs1 : {s : ℂ | 1 - 8 * τ < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {z : ℂ | 1 - 8 * τ < z.re} by simp; linarith only [hτ])
    have hd := (Complex.differentiableOn_dslope hs1).2 hQ_diff
    have hz : DifferentiableOn ℂ OAI.LargePrimeGaps.zetaRegular {s : ℂ | 1 - 8 * τ < s.re} :=
      fun s hs => by
        change 1 - 8 * τ < s.re at hs
        exact (OAI.LargePrimeGaps.zetaRegular_differentiableAt
          (by linarith only [hs, hτ1])).differentiableWithinAt
    exact (hz.mul hQ_diff).add hd
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity : (1 + 4 * τ) ≠ 0)]
    exact hH_diff.mono fun s hs => hball_sub_re s hs
  · intro s hs
    have hs_cb : s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := Metric.sphere_subset_closedBall hs
    have hs_dist2 : ‖s - 2‖ = 1 + 4 * τ := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hs_dist1 : 4 * τ ≤ ‖s - 1‖ := by
      have htri := norm_add_le (s - 1) (-1 : ℂ)
      rw [show (s - 1) + (-1 : ℂ) = s - 2 by ring, norm_neg, norm_one] at htri
      linarith only [htri, hs_dist2]
    have hs1 : s ≠ 1 := fun h => by
      rw [h, sub_self, norm_zero] at hs_dist1
      linarith only [hτ, hs_dist1]
    have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
      norm_num [Metric.mem_closedBall, dist_eq_norm]
      linarith only [hτ]
    have hQs : ‖Q s‖ ≤ L * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul (hf s (hsub hs_cb)) (hb s hs_cb) (norm_nonneg _) hL
    have hQ1 : ‖Q 1‖ ≤ L * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul (hf 1 (hsub h1)) (hb 1 h1) (norm_nonneg _) hL
    have hzeta : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ 17 :=
      OAI.LargePrimeGaps.zetaRegular_norm_le_seventeen (hsub hs_cb)
    have hdslope : ‖dslope Q 1 s‖ ≤ (2 * L) / (4 * τ) * B := by
      rw [dslope_of_ne Q hs1, slope_def_field, norm_div]
      calc ‖Q s - Q 1‖ / ‖s - 1‖
          ≤ (‖Q s‖ + ‖Q 1‖) / (4 * τ) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by positivity) hs_dist1
        _ ≤ (L * B + L * B) / (4 * τ) :=
            div_le_div_of_nonneg_right (add_le_add hQs hQ1) (by positivity)
        _ = (2 * L) / (4 * τ) * B := by ring
    dsimp [H, OAI.LargePrimeGaps.regularizedZetaProduct]
    calc ‖OAI.LargePrimeGaps.zetaRegular s * Q s + dslope Q 1 s‖
        ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ * ‖Q s‖ + ‖dslope Q 1 s‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 17 * (L * B) + (2 * L) / (4 * τ) * B :=
          (add_le_add (mul_le_mul hzeta hQs (norm_nonneg _) (by norm_num)) hdslope)
      _ = (17 * L + (2 * L) / (4 * τ)) * B := by ring

set_option maxHeartbeats 600000 in
/-- Master residue lower bound for Z * P = exp(LSeries b) with P(β) ≥ 0. -/
lemma siegel_residue_lower {Z F P : ℂ → ℂ} {b : ℕ → ℂ} {A Q β β0 η L τ : ℝ}
    (hZ : ∀ s, Z s = riemannZeta s * F s) (hF : Differentiable ℂ F)
    (hF1 : (F 1).im = 0) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖F s‖ ≤ L)
    (hβ0_neg : ∀ x : ℝ, β0 ≤ x → x < 1 → (Z (x : ℂ)).im = 0 ∧ (Z (x : ℂ)).re < 0)
    (hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re})
    (hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * Q ^ 2)
    (hP_im : ∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0)
    (hF_exp : ∀ s : ℂ, 1 < s.re → Z s * P s = Complex.exp (LSeries b s))
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 2 * (((17 * L + (2 * L) / (4 * τ)) * A) / τ) ≤ Q)
    (hβ_lo : max (1 - 2 * τ) β0 ≤ β) (hβ_lt1 : β < 1) (hβη : (5 / τ) * (1 - β) ≤ η)
    (hPβ : 0 ≤ (P (β : ℂ)).re) :
    ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ (F 1).re * (P 1).re := by
  let R0 : ℝ := (F 1).re
  let Qfun : ℂ → ℂ := fun s => F s * P s
  let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Qfun
  let R : ℝ := R0 * (P 1).re
  have hQ1_eq : Qfun 1 = (R : ℂ) := by
    have hc : F 1 = ((F 1).re : ℂ) :=
      Complex.ext rfl (by simp [hF1])
    have hp_im1 : (P 1).im = 0 := by simpa using hP_im 1 (by linarith only [hτ])
    have hp : P 1 = ((P 1).re : ℂ) := Complex.ext rfl (by simp [hp_im1])
    dsimp [Qfun, R, R0]
    rw [Complex.ofReal_mul, ← hc, ← hp]
  have hH_bnd := regularized_bound hτ hτ1 hF hL hf hP_diff (by positivity : 0 ≤ A * Q ^ 2) hP_bnd
  have ha_bnd : ∀ n : ℕ, |OAI.LargePrimeGaps.signedTaylorCoeff H n| ≤
      (((17 * L + (2 * L) / (4 * τ)) * A) * Q ^ 2) / (1 + 4 * τ) ^ n := by
    intro n
    have h := OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
      (by positivity : (0 : ℝ) < 1 + 4 * τ) hH_bnd.1 hH_bnd.2 n
    simpa only [mul_assoc] using h
  open scoped ComplexOrder in
  have hb_co : ∀ n : ℕ, 0 ≤ b n := fun n => Complex.nonneg_iff.2 ⟨(hb_nn n).1, (hb_nn n).2.symm⟩
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_co hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show H s = riemannZeta s * Qfun s - Qfun 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hQ1_eq]
    have hmul : riemannZeta s * Qfun s = Z s * P s := by dsimp [Qfun]; rw [hZ]; ring
    rw [hmul, hF_exp s hs]
  have hP_pole_an : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) / (s - 1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  have ha0 : 1 - R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H 0 := by
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hH_ev.self_of_nhds]
    simp only [show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.sub_re, Complex.ofReal_re]
    linarith only [hexp_ge.1.1]
  have ha_ge : ∀ n : ℕ, -R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H n := by
    intro n
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff H n =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1)) n := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hH_ev.iteratedDeriv_eq]
    have hexp_an : AnalyticAt ℂ (fun s => Complex.exp (LSeries b s)) 2 := hG_an.cexp
    rw [heq, OAI.LargePrimeGaps.signedTaylorCoeff_sub hexp_an hP_pole_an,
      OAI.LargePrimeGaps.signedTaylorCoeff_pole]
    have hnn : 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) n :=
      (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_co hb_absc n).trans (hexp_ge.2.2 n)
    linarith only [hnn]
  let z : ℝ := 2 - β
  have hz1 : 1 < z := by dsimp [z]; linarith only [hβ_lt1]
  have hz_up : z ≤ 1 + 2 * τ := by dsimp [z]; linarith only [le_max_left (1 - 2 * τ) β0, hβ_lo]
  have hz_sub : z - 1 = 1 - β := by dsimp [z]; ring
  have hsum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum hH_bnd.1.differentiableOn
    (z := z) (by rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz_up, hτ])
  have hval : ∑' n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff H n * z ^ n ≤ R / (z - 1) := by
    rw [hsum.tsum_eq, show (2 - z : ℝ) = β by dsimp [z]; ring]
    have hβ0' : 0 < (β : ℂ).re := by simp; linarith only [le_max_left (1 - 2 * τ) β0, hβ_lo, hτ1]
    have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    have hreg_eq : OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ) =
        riemannZeta (β : ℂ) * Qfun (β : ℂ) - Qfun 1 / ((β : ℂ) - 1) :=
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hβ0' hβ1'
    change (OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ)).re ≤ R / (z - 1)
    rw [hreg_eq, hQ1_eq]
    have hqz_re := hβ0_neg β ((le_max_right (1 - 2 * τ) β0).trans hβ_lo) hβ_lt1
    have hprod_re : (riemannZeta (β : ℂ) * Qfun (β : ℂ)).re ≤ 0 := by
      have hmul : riemannZeta (β : ℂ) * Qfun (β : ℂ) = Z (β : ℂ) * P (β : ℂ) := by
        dsimp [Qfun]; rw [hZ]; ring
      rw [hmul, Complex.mul_re, hqz_re.1, hP_im β (by linarith only [le_max_left (1 - 2 * τ) β0, hβ_lo, hτ]),
        mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hqz_re.2.le hPβ
    have hpole_re : ((R : ℂ) / ((β : ℂ) - 1)).re = -(R / (z - 1)) := by
      have : (R : ℂ) / ((β : ℂ) - 1) = ((-(R / (z - 1)) : ℝ) : ℂ) := by
        rw [hz_sub]; push_cast
        have hne : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hβ1'
        have hne' : (1 : ℂ) - (β : ℂ) ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, hpole_re]
    linarith only [hprod_re]
  have hres := residue_polynomial_lower (ε := η) hτ hτ1 (by positivity : 0 ≤ (17 * L + (2 * L) / (4 * τ)) * A) hQ hQA hz1 hz_up
    (by rw [hz_sub]; exact hβη) ha_bnd ha0 ha_ge hval
  simpa only [hz_sub, z, R, R0] using hres

end CMGoldNine
end
