import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.HeckeSeries
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.ZS3Aux

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/HeckeSiegelBase.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
/- The Taylor coefficient lemma is from QGold5Siegel1 at fbf7a1ce84. -/
namespace QGold5Mitsui
open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators
open scoped ComplexOrder in
theorem signedTaylorCoeff_exp_ge {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 2)
    (hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n G 2) :
    (1 ≤ (Complex.exp (G 2)).re ∧ (Complex.exp (G 2)).im = 0) ∧
    (∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (fun s => Complex.exp (G s)) 2) ∧
    (∀ n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff G n ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (G s)) n) := by
  let F : ℂ → ℂ := fun s => Complex.exp (G s)
  have hG2_nn : 0 ≤ (G 2).re ∧ (G 2).im = 0 := by
    have h0 := hG_nn 0
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
    have h0' := Complex.nonneg_iff.1 h0
    exact ⟨h0'.1, h0'.2.symm⟩
  have hF2 : 1 ≤ (F 2).re ∧ (F 2).im = 0 := by
    dsimp [F]
    rw [Complex.exp_re, Complex.exp_im, hG2_nn.2, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact ⟨Real.one_le_exp hG2_nn.1, rfl⟩
  have hderiv_ev : deriv F =ᶠ[𝓝 (2 : ℂ)] fun s => deriv G s * F s := by
    filter_upwards [hG.eventually_analyticAt] with s hs
    have hd : HasDerivAt F (Complex.exp (G s) * deriv G s) s :=
      hs.differentiableAt.hasDerivAt.cexp
    rw [hd.deriv]; dsimp [F]; ring
  have hF_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        simp only [pow_zero, one_mul, iteratedDeriv_zero]
        exact Complex.nonneg_iff.2 ⟨by linarith only [hF2.1], hF2.2.symm⟩
      | succ m =>
        rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
        have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
        have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
        change 0 ≤ (-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2
        rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum]
        refine Finset.sum_nonneg fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
          rw [← pow_add]; congr 1; omega
        have hterm : (-1 : ℂ) ^ (m + 1) *
            ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
            (m.choose i : ℂ) *
              ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
              ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
          rw [hpow, ← iteratedDeriv_succ']; ring
        rw [hterm]
        have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
          Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
        exact mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (ih (m - i) (by omega))
  refine ⟨hF2, hF_nn, fun n => ?_⟩
  cases n with
  | zero =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [Complex.exp_re, hG2_nn.2, Real.cos_zero, mul_one]
    linarith only [Real.add_one_le_exp (G 2).re]
  | succ m =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ)⁻¹ := by positivity
    have hre_eq : ∀ H : ℂ → ℂ,
        (((-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2)).re =
        (((m + 1).factorial : ℝ)⁻¹) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2).re := by
      intro H
      have : (-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2 =
          ((((m + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre_eq G, hre_eq F]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
    have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
    have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
    change ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re ≤
      ((-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2).re
    rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum, Complex.re_sum]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    have hterm_nn : ∀ i ∈ Finset.range (m + 1),
        0 ≤ ((-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2)).re := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
        rw [← pow_add]; congr 1; omega
      have hterm : (-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
          (m.choose i : ℂ) *
            ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
            ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
        rw [hpow, ← iteratedDeriv_succ']; ring
      rw [hterm]
      have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
        Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
      exact (Complex.nonneg_iff.1 (mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (hF_nn (m - i)))).1
    have hsingle := Finset.single_le_sum hterm_nn hmem
    refine le_trans ?_ hsingle
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      ← iteratedDeriv_succ']
    have hreG : (0 : ℝ) ≤ ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).1
    have himG : ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).im = 0 :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).2.symm
    have hmul_eq : ((-1 : ℂ) ^ (m + 1) * (iteratedDeriv (m + 1) G 2 * F 2)).re =
        ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re * (F 2).re := by
      rw [← mul_assoc, Complex.mul_re, himG, hF2.2, mul_zero, sub_zero]
    rw [hmul_eq]
    nlinarith only [hreG, hF2.1]

end QGold5Mitsui

/- Adapted from ZS3Smooth in AntZsqrt3RademacherMitsuiTernary at fbf7a1ce84. -/
section
namespace ZS3Mitsui

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Real Filter Topology Set MeasureTheory
open ZS3Aux (qStep qStepD1 qStepD2 qStep_of_le_zero qStep_of_one_le qStep_nonneg
  qStep_le_one abs_qStepD1_le abs_qStepD2_le hasDerivAt_qStep hasDerivAt_qStepD1
  qEta qEtaD1 qEtaD2 qEta_nonneg qEta_le_one qEta_eq_zero_of_le qEta_eq_zero_of_ge
  hasDerivAt_qEta hasDerivAt_qEtaD1 abs_qEtaD1_le abs_qEtaD2_le norm_second_diff_le)

noncomputable section

theorem one_le_log_etaR : 1 ≤ Real.log etaR := by
  have h1 : Real.exp 1 ≤ etaR := by
    have h := Real.exp_one_lt_d9
    linarith only [h, three_lt_etaR]
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

theorem etaR_pow_five : etaR ^ 5 = 158801 * etaR - 7960 := by
  linear_combination (etaR ^ 3 + 20 * etaR ^ 2 + 399 * etaR + 7960) * etaR_sq

theorem etaR_rpow_half_le : etaR ^ ((1 / 2 : ℝ)) ≤ 5 := by
  have hx : 0 ≤ etaR ^ ((1 / 2 : ℝ)) := Real.rpow_nonneg etaR_pos.le _
  have hxx : etaR ^ ((1 / 2 : ℝ)) * etaR ^ ((1 / 2 : ℝ)) = etaR := by
    rw [← Real.rpow_add etaR_pos]; norm_num
  nlinarith only [hx, hxx, etaR_lt_four]

theorem etaR_rpow_five_halves_le : etaR ^ ((5 / 2 : ℝ)) ≤ 1800 := by
  have hx : 0 ≤ etaR ^ ((5 / 2 : ℝ)) := Real.rpow_nonneg etaR_pos.le _
  have hxx : etaR ^ ((5 / 2 : ℝ)) * etaR ^ ((5 / 2 : ℝ)) = etaR ^ 5 := by
    rw [← Real.rpow_add etaR_pos, ← Real.rpow_natCast]; norm_num
  have h5 : etaR ^ 5 < 3240000 := by
    rw [etaR_pow_five]; linarith only [etaR_lt_four]
  nlinarith only [hx, hxx, h5]

theorem half_le_etaR_rpow_neg_half : (1 / 5 : ℝ) ≤ etaR ^ (-(1 / 2) : ℝ) := by
  rw [Real.rpow_neg etaR_pos.le]
  have hpos : 0 < etaR ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos etaR_pos _
  have h := inv_anti₀ hpos etaR_rpow_half_le
  linarith only [h]

def qKernel (s : ℂ) (u v : ℝ) : ℂ :=
  if 0 < u ∧ 0 < v then
    ((qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) : ℝ) : ℂ) *
      ((u * v : ℝ) : ℂ) ^ (-s)
  else 0

theorem qKernel_of_pos {s : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    qKernel s u v =
      ((qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) : ℝ) : ℂ) *
        ((u * v : ℝ) : ℂ) ^ (-s) := by
  unfold qKernel; rw [ite_eq_left ⟨hu, hv⟩]

theorem qKernel_of_not_pos {s : ℂ} {u v : ℝ} (h : ¬ (0 < u ∧ 0 < v)) : qKernel s u v = 0 := by
  unfold qKernel; rw [ite_eq_right h]

theorem qKernel_differentiable (u v : ℝ) : Differentiable ℂ (fun s : ℂ => qKernel s u v) := by
  unfold qKernel
  split_ifs with hp
  · have hpos : 0 < u * v := mul_pos hp.1 hp.2
    exact (differentiable_const _).mul
      (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
  · exact differentiable_const 0

private lemma ratio_bounds_of_angle {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlo : -(1 / 4 : ℝ) ≤ Real.log (u / v) / (2 * Real.log etaR))
    (hhi : Real.log (u / v) / (2 * Real.log etaR) ≤ 5 / 4) :
    etaR ^ (-(1 / 2) : ℝ) ≤ u / v ∧ u / v ≤ etaR ^ ((5 / 2 : ℝ)) ∧ v ≤ 5 * u ∧ u ≤ 1800 * v := by
  have hlog : 0 < Real.log etaR := log_etaR_pos
  have hdiv_lo : etaR ^ (-(1 / 2) : ℝ) ≤ u / v := by
    have h1 : (-(1 / 2) : ℝ) * Real.log etaR ≤ Real.log (u / v) := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log etaR)).mp hlo
      linarith only [this]
    rw [← Real.log_rpow etaR_pos] at h1
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos etaR_pos _) (div_pos hu hv)).mp h1
  have hdiv_hi : u / v ≤ etaR ^ ((5 / 2 : ℝ)) := by
    have h1 : Real.log (u / v) ≤ (5 / 2 : ℝ) * Real.log etaR := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log etaR)).mp hhi
      linarith only [this]
    rw [← Real.log_rpow etaR_pos] at h1
    exact (Real.log_le_log_iff (div_pos hu hv) (Real.rpow_pos_of_pos etaR_pos _)).mp h1
  refine ⟨hdiv_lo, hdiv_hi, ?_, ?_⟩
  · have h1 := (le_div_iff₀ hv).mp (half_le_etaR_rpow_neg_half.trans hdiv_lo)
    linarith only [h1]
  · exact (div_le_iff₀ hv).mp (hdiv_hi.trans etaR_rpow_five_halves_le)

private lemma qKernel_small_dichotomy {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hsmall : u < 1 / 46 ∨ v < 1 / 46) :
    (u * v - 1 ≤ 0) ∨
      (Real.log (u / v) / (2 * Real.log etaR) ≤ -(1 / 4 : ℝ)) ∨
      ((5 / 4 : ℝ) ≤ Real.log (u / v) / (2 * Real.log etaR)) := by
  by_cases huv : u * v ≤ 1
  · left; linarith only [huv]
  · right
    have huv' : 1 < u * v := lt_of_not_ge huv
    have hlog : 0 < Real.log etaR := log_etaR_pos
    rcases hsmall with hu46 | hv46
    · left
      have hv46' : 46 < v := by nlinarith only [hu, hv, huv', hu46]
      have hdiv : u / v < etaR ^ (-(1 / 2) : ℝ) := by
        calc u / v < (1 / 46 : ℝ) / 46 := by
              have h1 : u / v < (1 / 46 : ℝ) / v := div_lt_div_of_pos_right hu46 hv
              have h2 : (1 / 46 : ℝ) / v < (1 / 46 : ℝ) / 46 :=
                div_lt_div_of_pos_left (by norm_num) (by norm_num) hv46'
              exact h1.trans h2
          _ ≤ 1 / 5 := by norm_num
          _ ≤ etaR ^ (-(1 / 2) : ℝ) := half_le_etaR_rpow_neg_half
      rw [div_le_iff₀ (by positivity)]
      have hl := Real.log_lt_log (div_pos hu hv) hdiv
      rw [Real.log_rpow etaR_pos] at hl
      linarith only [hl]
    · right
      have hu46' : 46 < u := by nlinarith only [hu, hv, huv', hv46]
      have hdiv : etaR ^ ((5 / 2 : ℝ)) < u / v := by
        calc etaR ^ ((5 / 2 : ℝ)) ≤ 1800 := etaR_rpow_five_halves_le
          _ < (46 : ℝ) / (1 / 46) := by norm_num
          _ < u / v := by
              have h1 : (46 : ℝ) / (1 / 46) < (46 : ℝ) / v :=
                div_lt_div_of_pos_left (by norm_num) hv hv46
              have h2 : (46 : ℝ) / v < u / v := div_lt_div_of_pos_right hu46' hv
              exact h1.trans h2
      rw [le_div_iff₀ (by positivity)]
      have hl := Real.log_lt_log (Real.rpow_pos_of_pos etaR_pos _) hdiv
      rw [Real.log_rpow etaR_pos] at hl
      linarith only [hl]

theorem qKernel_eq_zero_of_small {s : ℂ} {u v : ℝ} (h : u < 1 / 46 ∨ v < 1 / 46) :
    qKernel s u v = 0 := by
  unfold qKernel
  split_ifs with hp
  · rcases qKernel_small_dichotomy hp.1 hp.2 h with h1 | h2 | h3
    · rw [qStep_of_le_zero h1, zero_mul, Complex.ofReal_zero, zero_mul]
    · rw [qEta_eq_zero_of_le h2, mul_zero, Complex.ofReal_zero, zero_mul]
    · rw [qEta_eq_zero_of_ge h3, mul_zero, Complex.ofReal_zero, zero_mul]
  · rfl

theorem qKernel_support_bounds {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    0 < u ∧ 0 < v ∧ 1 ≤ u * v ∧ 1 / 46 ≤ u ∧ 1 / 46 ≤ v ∧
      etaR ^ (-(1 / 2) : ℝ) ≤ u / v ∧ u / v ≤ etaR ^ ((5 / 2 : ℝ)) ∧
      1 + u ^ 2 + v ^ 2 ≤ 1806 * (u * v) := by
  have hu46 : 1 / 46 ≤ u := by
    by_contra h; exact hne (qKernel_eq_zero_of_small (Or.inl (lt_of_not_ge h)))
  have hv46 : 1 / 46 ≤ v := by
    by_contra h; exact hne (qKernel_eq_zero_of_small (Or.inr (lt_of_not_ge h)))
  have hu : 0 < u := by linarith only [hu46]
  have hv : 0 < v := by linarith only [hv46]
  have huv : 1 ≤ u * v := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qStep_of_le_zero (by linarith only [h]), zero_mul,
      Complex.ofReal_zero, zero_mul]
  have hth_lo : -(1 / 4 : ℝ) ≤ Real.log (u / v) / (2 * Real.log etaR) := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qEta_eq_zero_of_le (le_of_not_ge h), mul_zero,
      Complex.ofReal_zero, zero_mul]
  have hth_hi : Real.log (u / v) / (2 * Real.log etaR) ≤ 5 / 4 := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qEta_eq_zero_of_ge (le_of_not_ge h), mul_zero,
      Complex.ofReal_zero, zero_mul]
  obtain ⟨hdiv_lo, hdiv_hi, h5u, h1800v⟩ := ratio_bounds_of_angle hu hv hth_lo hth_hi
  have hu2_le : u ^ 2 ≤ 1800 * (u * v) := by nlinarith only [h1800v, hu]
  have hv2_le : v ^ 2 ≤ 5 * (u * v) := by nlinarith only [h5u, hv]
  exact ⟨hu, hv, huv, hu46, hv46, hdiv_lo, hdiv_hi, by linarith only [huv, hu2_le, hv2_le]⟩

theorem qKernel_support_ratio {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    v ≤ 5 * u ∧ u ≤ 1800 * v := by
  obtain ⟨hu, hv, _, _, _, hlo, hhi, _⟩ := qKernel_support_bounds hne
  refine ⟨?_, ?_⟩
  · have h1 := (le_div_iff₀ hv).mp (half_le_etaR_rpow_neg_half.trans hlo)
    linarith only [h1]
  · exact (div_le_iff₀ hv).mp (hhi.trans etaR_rpow_five_halves_le)

theorem norm_qKernel_le {s : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ‖qKernel s u v‖ ≤ (u * v) ^ (-s.re) := by
  unfold qKernel
  rw [ite_eq_left ⟨hu, hv⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (qStep_nonneg _) (qEta_nonneg _)),
    Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hu hv), Complex.neg_re]
  have h1 : qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (qStep_le_one _) (qEta_le_one _) (qEta_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_pos hu hv).le _) h1

set_option maxHeartbeats 800000 in

theorem qKernel_line_second_diff {s : ℂ} (hs : 0 < s.re) (u₀ v₀ u₁ v₁ α : ℝ) :
    let g : ℝ → ℂ := fun t => qKernel s (u₀ + t * u₁) (v₀ + t * v₁)
    ∃ C : ℝ, 0 ≤ C ∧ C = 10 ^ 9 * (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) ∧
      ∀ M : ℝ, (∀ t, min 0 (min 1 α) ≤ t → t ≤ max 0 (max 1 α) →
        (1 + (u₀ + t * u₁) ^ 2 + (v₀ + t * v₁) ^ 2) ^ (-s.re - 1) ≤ M) →
      ‖g α - g 0 - (α : ℂ) * (g 1 - g 0)‖ ≤ |α| * (|α| + 1) * C * M := by
  intro g
  set C : ℝ := 10 ^ 9 * (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2)
  refine ⟨C, by dsimp [C]; positivity, rfl, fun M hM => ?_⟩
  have hlogeta : 0 < Real.log etaR := log_etaR_pos
  have hden : 1 ≤ 2 * Real.log etaR := by linarith only [one_le_log_etaR]
  let u : ℝ → ℝ := fun t => u₀ + t * u₁
  let v : ℝ → ℝ := fun t => v₀ + t * v₁
  have hcu : Continuous u := continuous_const.add (continuous_id.mul continuous_const)
  have hcv : Continuous v := continuous_const.add (continuous_id.mul continuous_const)
  let P : ℝ → ℝ := fun t => u t * v t
  let P1 : ℝ → ℝ := fun t => u₁ * v t + u t * v₁
  let P2 : ℝ := 2 * u₁ * v₁
  let L : ℝ → ℝ := fun t => Real.log (u t / v t) / (2 * Real.log etaR)
  let L1 : ℝ → ℝ := fun t => (u₁ / u t - v₁ / v t) / (2 * Real.log etaR)
  let L2 : ℝ → ℝ := fun t => (-(u₁ ^ 2 / u t ^ 2) + v₁ ^ 2 / v t ^ 2) / (2 * Real.log etaR)
  let R : ℝ → ℂ := fun t => ((qStep (P t - 1) : ℝ) : ℂ)
  let R1 : ℝ → ℂ := fun t => ((qStepD1 (P t - 1) * P1 t : ℝ) : ℂ)
  let R2 : ℝ → ℂ := fun t => ((qStepD2 (P t - 1) * P1 t ^ 2 + qStepD1 (P t - 1) * P2 : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t => ((qEta (L t) : ℝ) : ℂ)
  let E1 : ℝ → ℂ := fun t => ((qEtaD1 (L t) * L1 t : ℝ) : ℂ)
  let E2 : ℝ → ℂ := fun t => ((qEtaD2 (L t) * L1 t ^ 2 + qEtaD1 (L t) * L2 t : ℝ) : ℂ)
  let W : ℝ → ℂ := fun t => ((P t : ℝ) : ℂ) ^ (-s)
  let W1 : ℝ → ℂ := fun t => (-s) * ((P1 t / P t : ℝ) : ℂ) * W t
  let W2 : ℝ → ℂ := fun t =>
    ((-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
      (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)) * W t
  let g' : ℝ → ℂ := fun t =>
    if 0 < u t ∧ 0 < v t then R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t else 0
  let g'' : ℝ → ℂ := fun t =>
    if 0 < u t ∧ 0 < v t then
      R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
      2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)
    else 0

  have hR_zero : ∀ t, P t - 1 ≤ 0 → R t = 0 ∧ R1 t = 0 ∧ R2 t = 0 := fun t hP0 => by
    have h1 : qStep (P t - 1) = 0 := qStep_of_le_zero hP0
    have h2 : qStepD1 (P t - 1) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hP0]
    have h3 : qStepD2 (P t - 1) = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hP0]
    exact ⟨by dsimp [R]; rw [h1]; simp, by dsimp [R1]; rw [h2]; simp, by dsimp [R2]; rw [h2, h3]; simp⟩
  have hE_zero_lo : ∀ t, L t ≤ -(1 / 4 : ℝ) → E t = 0 ∧ E1 t = 0 ∧ E2 t = 0 := fun t hL1 => by
    have h0 : qStep (2 * L t + 1 / 2) = 0 := qStep_of_le_zero (by linarith only [hL1])
    have h1 : qStepD1 (2 * L t + 1 / 2) = 0 := by
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hL1]
    have h2 : qStepD2 (2 * L t + 1 / 2) = 0 := by
      unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hL1]
    exact ⟨by dsimp [E, qEta]; rw [h0]; simp,
      by dsimp [E1, qEtaD1]; rw [h0, h1]; simp,
      by dsimp [E2, qEtaD1, qEtaD2]; rw [h0, h1, h2]; simp⟩
  have hE_zero_hi : ∀ t, (5 / 4 : ℝ) ≤ L t → E t = 0 ∧ E1 t = 0 ∧ E2 t = 0 := fun t hL2 => by
    have h0 : qStep (2 * L t - 3 / 2) = 1 := qStep_of_one_le (by linarith only [hL2])
    have h1 : qStepD1 (2 * L t - 3 / 2) = 0 := by
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hL2]
    have h2 : qStepD2 (2 * L t - 3 / 2) = 0 := by
      unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hL2]
    exact ⟨by dsimp [E, qEta]; rw [h0]; simp,
      by dsimp [E1, qEtaD1]; rw [h0, h1]; simp,
      by dsimp [E2, qEtaD1, qEtaD2]; rw [h0, h1, h2]; simp⟩
  have hvanish : ∀ t : ℝ, u t < 1 / 46 ∨ v t < 1 / 46 → g t = 0 ∧ g' t = 0 ∧ g'' t = 0 := by
    intro t hsmall
    refine ⟨qKernel_eq_zero_of_small hsmall, ?_, ?_⟩
    · dsimp only [g']; split_ifs with hp
      · rcases qKernel_small_dichotomy hp.1 hp.2 hsmall with h1 | h2 | h3
        · obtain ⟨r0, r1, _⟩ := hR_zero t h1; simp [r0, r1]
        · obtain ⟨e0, e1, _⟩ := hE_zero_lo t h2; simp [e0, e1]
        · obtain ⟨e0, e1, _⟩ := hE_zero_hi t h3; simp [e0, e1]
      · rfl
    · dsimp only [g'']; split_ifs with hp
      · rcases qKernel_small_dichotomy hp.1 hp.2 hsmall with h1 | h2 | h3
        · obtain ⟨r0, r1, r2⟩ := hR_zero t h1; simp [r0, r1, r2]
        · obtain ⟨e0, e1, e2⟩ := hE_zero_lo t h2; simp [e0, e1, e2]
        · obtain ⟨e0, e1, e2⟩ := hE_zero_hi t h3; simp [e0, e1, e2]
      · rfl

  have hderiv_pos : ∀ t : ℝ, 0 < u t ∧ 0 < v t →
      HasDerivAt (fun x => R x * E x * W x) (R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t) t ∧
      HasDerivAt (fun x => R1 x * E x * W x + R x * E1 x * W x + R x * E x * W1 x)
        (R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
          2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)) t := by
    intro t ⟨hu, hv⟩
    have hdu : HasDerivAt u u₁ t := by
      have h := (hasDerivAt_const t u₀).fun_add ((hasDerivAt_id t).mul_const u₁)
      simpa [u] using h
    have hdv : HasDerivAt v v₁ t := by
      have h := (hasDerivAt_const t v₀).fun_add ((hasDerivAt_id t).mul_const v₁)
      simpa [v] using h
    have hdP : HasDerivAt P (P1 t) t := by
      have h := hdu.fun_mul hdv
      change HasDerivAt P _ t at h
      exact h
    have hdP1 : HasDerivAt P1 P2 t := by
      have h := (hdv.const_mul u₁).fun_add (hdu.mul_const v₁)
      change HasDerivAt P1 _ t at h
      convert h using 1; dsimp [P2]; ring
    have hPpos : 0 < P t := mul_pos hu hv
    have hdR : HasDerivAt R (R1 t) t := by
      have h := ((hasDerivAt_qStep (P t - 1)).comp t (hdP.sub_const 1)).ofReal_comp
      simpa [R, R1] using h
    have hdR1 : HasDerivAt R1 (R2 t) t := by
      have h1 : HasDerivAt (fun x => qStepD1 (P x - 1)) (qStepD2 (P t - 1) * P1 t) t := by
        simpa only [Function.comp_def] using (hasDerivAt_qStepD1 (P t - 1)).comp t (hdP.sub_const 1)
      have h := (h1.fun_mul hdP1).ofReal_comp
      convert h using 1; dsimp only [R2]; push_cast; ring
    have hdL : HasDerivAt L (L1 t) t := by
      have hlu : HasDerivAt (fun x => Real.log (u x)) (u₁ / u t) t := hdu.log hu.ne'
      have hlv : HasDerivAt (fun x => Real.log (v x)) (v₁ / v t) t := hdv.log hv.ne'
      have hev : (fun x => Real.log (u x / v x)) =ᶠ[𝓝 t] fun x => Real.log (u x) - Real.log (v x) := by
        have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
            (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
        filter_upwards [hopen.mem_nhds ⟨hu, hv⟩] with x ⟨hux, hvx⟩
        exact Real.log_div hux.ne' hvx.ne'
      exact ((hlu.fun_sub hlv).congr_of_eventuallyEq hev).div_const (2 * Real.log etaR)
    have hdL1 : HasDerivAt L1 (L2 t) t := by
      have h1 : HasDerivAt (fun x => u₁ / u x) (-(u₁ ^ 2 / u t ^ 2)) t := by
        convert (hasDerivAt_const t u₁).fun_div hdu hu.ne' using 1; ring
      have h2 : HasDerivAt (fun x => v₁ / v x) (-(v₁ ^ 2 / v t ^ 2)) t := by
        convert (hasDerivAt_const t v₁).fun_div hdv hv.ne' using 1; ring
      convert (h1.fun_sub h2).div_const (2 * Real.log etaR) using 1
      dsimp [L2]; ring
    have hdE : HasDerivAt E (E1 t) t := by
      have h := ((hasDerivAt_qEta (L t)).comp t hdL).ofReal_comp
      simpa [E, E1] using h
    have hdE1 : HasDerivAt E1 (E2 t) t := by
      have h1 : HasDerivAt (fun x => qEtaD1 (L x)) (qEtaD2 (L t) * L1 t) t := by
        simpa only [Function.comp_def] using (hasDerivAt_qEtaD1 (L t)).comp t hdL
      have h := (h1.fun_mul hdL1).ofReal_comp
      convert h using 1; dsimp only [E2]; push_cast; ring
    have hdW : HasDerivAt W (W1 t) t := by
      have hlogP : HasDerivAt (fun x => Real.log (P x)) (P1 t / P t) t := hdP.log hPpos.ne'
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log (P x) : ℝ) : ℂ) * (-s)))
          (Complex.exp (((Real.log (P t) : ℝ) : ℂ) * (-s)) * (((P1 t / P t : ℝ) : ℂ) * (-s))) t :=
        (hlogP.ofReal_comp.mul_const (-s)).cexp
      have hev : W =ᶠ[𝓝 t] fun x : ℝ => Complex.exp (((Real.log (P x) : ℝ) : ℂ) * (-s)) := by
        have hopen : IsOpen {x : ℝ | 0 < P x} :=
          isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) (hcu.mul hcv)
        filter_upwards [hopen.mem_nhds hPpos] with x hx
        dsimp only [W]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
      have hW_eq : Complex.exp (((Real.log (P t) : ℝ) : ℂ) * (-s)) = W t := by
        dsimp only [W]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hPpos.ne'), Complex.ofReal_log hPpos.le]
      have h2 := hexp.congr_of_eventuallyEq hev
      convert h2 using 1
      rw [hW_eq]; dsimp only [W1]; ring
    have hdW1 : HasDerivAt W1 (W2 t) t := by
      have hquot : HasDerivAt (fun x : ℝ => ((P1 x / P x : ℝ) : ℂ))
          (((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)) t := by
        have hq := hdP1.fun_div hdP hPpos.ne'
        convert hq.ofReal_comp using 1
        congr 1; field_simp [hPpos.ne']
      have hmul := (hquot.const_mul (-s)).fun_mul hdW
      convert hmul using 1
      dsimp [W2, W1]
      push_cast; ring
    constructor
    · convert (hdR.fun_mul hdE).fun_mul hdW using 1; ring
    · have h1 := (hdR1.fun_mul hdE).fun_mul hdW
      have h2 := (hdR.fun_mul hdE1).fun_mul hdW
      have h3 := (hdR.fun_mul hdE).fun_mul hdW1
      convert (h1.fun_add h2).fun_add h3 using 1; ring
  have hd1 : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    by_cases hpos : 0 < u t ∧ 0 < v t
    · have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
      have hev : g =ᶠ[𝓝 t] fun x => R x * E x * W x := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp only [g, qKernel, R, E, W]
        rw [ite_eq_left hx, Complex.ofReal_mul]
      have hg' : g' t = R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t := by
        dsimp only [g']; rw [ite_eq_left hpos]
      rw [hg']
      exact (hderiv_pos t hpos).1.congr_of_eventuallyEq hev
    · have hsmall : u t < 1 / 46 ∨ v t < 1 / 46 := by
        rcases not_and_or.mp hpos with h1 | h2
        · left; linarith only [le_of_not_gt h1]
        · right; linarith only [le_of_not_gt h2]
      have hopen : IsOpen {x : ℝ | u x < 1 / 46 ∨ v x < 1 / 46} :=
        (isOpen_lt hcu continuous_const).union (isOpen_lt hcv continuous_const)
      have hev : g =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hsmall] with x hx
        exact (hvanish x hx).1
      rw [(hvanish t hsmall).2.1]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hd2 : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    by_cases hpos : 0 < u t ∧ 0 < v t
    · have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
      have hev : g' =ᶠ[𝓝 t] fun x => R1 x * E x * W x + R x * E1 x * W x + R x * E x * W1 x := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp only [g']; rw [ite_eq_left hx]
      have hg'' : g'' t = R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
          2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t) := by
        dsimp only [g'']; rw [ite_eq_left hpos]
      rw [hg'']
      exact (hderiv_pos t hpos).2.congr_of_eventuallyEq hev
    · have hsmall : u t < 1 / 46 ∨ v t < 1 / 46 := by
        rcases not_and_or.mp hpos with h1 | h2
        · left; linarith only [le_of_not_gt h1]
        · right; linarith only [le_of_not_gt h2]
      have hopen : IsOpen {x : ℝ | u x < 1 / 46 ∨ v x < 1 / 46} :=
        (isOpen_lt hcu continuous_const).union (isOpen_lt hcv continuous_const)
      have hev : g' =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hsmall] with x hx
        exact (hvanish x hx).2.1
      rw [(hvanish t hsmall).2.2]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hc1 : Continuous g' := continuous_iff_continuousAt.mpr fun t => (hd2 t).continuousAt
  have hg''_bnd : ∀ t : ℝ, ‖g'' t‖ ≤ C * (1 + u t ^ 2 + v t ^ 2) ^ (-s.re - 1) := by
    intro t
    by_cases hgt : g'' t = 0
    · rw [hgt, norm_zero]; exact mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg (by positivity) _)
    have hpos : 0 < u t ∧ 0 < v t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_right h]
    have hP1_ge : 1 ≤ P t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨r0, r1, r2⟩ := hR_zero t (by linarith only [h]); simp [r0, r1, r2]
    have hL_lo : -(1 / 4 : ℝ) ≤ L t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨e0, e1, e2⟩ := hE_zero_lo t (le_of_not_ge h); simp [e0, e1, e2]
    have hL_hi : L t ≤ 5 / 4 := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨e0, e1, e2⟩ := hE_zero_hi t (le_of_not_ge h); simp [e0, e1, e2]
    set Q : ℝ := 1 + u t ^ 2 + v t ^ 2
    have hQpos : 0 < Q := by dsimp [Q]; positivity
    have hPpos : 0 < P t := mul_pos hpos.1 hpos.2
    obtain ⟨_, _, h5u, h1800v⟩ := ratio_bounds_of_angle hpos.1 hpos.2 hL_lo hL_hi
    have hQ_le_1806P : Q ≤ 1806 * P t := by
      have hu2 : u t ^ 2 ≤ 1800 * P t := by dsimp [P]; nlinarith only [h1800v, hpos.1]
      have hv2 : v t ^ 2 ≤ 5 * P t := by dsimp [P]; nlinarith only [h5u, hpos.2]
      dsimp [Q]; linarith only [hP1_ge, hu2, hv2]
    have hu_sq_ge : P t / 5 ≤ u t ^ 2 := by
      dsimp [P]; nlinarith only [h5u, hpos.1]
    have hv_sq_ge : P t / 1800 ≤ v t ^ 2 := by
      dsimp [P]; nlinarith only [h1800v, hpos.2]
    set V : ℝ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
    have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
    have hV2 : V ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hu1_le : |u₁| ≤ V := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg v₁])
    have hv1_le : |v₁| ≤ V := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u₁])
    have hW_norm : ‖W t‖ ≤ (1806 : ℝ) ^ s.re * Q ^ (-s.re) := by
      dsimp [W]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hPpos, Complex.neg_re]
      have h1 : Q / 1806 ≤ P t := by linarith only [hQ_le_1806P]
      calc P t ^ (-s.re) ≤ (Q / 1806) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith only [hs])
        _ = (1806 : ℝ) ^ s.re * Q ^ (-s.re) := by
            rw [div_eq_mul_inv, Real.mul_rpow hQpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 1806), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1806),
              inv_inv, mul_comm]
    have hR_norm : ‖R t‖ ≤ 1 := by
      dsimp [R]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qStep_nonneg _)]
      exact qStep_le_one _
    have hE_norm : ‖E t‖ ≤ 1 := by
      dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qEta_nonneg _)]
      exact qEta_le_one _
    have hu_inv : 1 / u t ≤ 4 / Real.sqrt (P t) := by
      rw [div_le_div_iff₀ hpos.1 (Real.sqrt_pos.mpr hPpos), one_mul]
      have hsq : Real.sqrt (P t) ^ 2 ≤ (4 * u t) ^ 2 := by
        rw [Real.sq_sqrt hPpos.le]; nlinarith only [hu_sq_ge]
      nlinarith only [hsq, Real.sqrt_nonneg (P t), hpos.1]
    have hv_inv : 1 / v t ≤ 46 / Real.sqrt (P t) := by
      rw [div_le_div_iff₀ hpos.2 (Real.sqrt_pos.mpr hPpos), one_mul]
      have hsq : Real.sqrt (P t) ^ 2 ≤ (46 * v t) ^ 2 := by
        rw [Real.sq_sqrt hPpos.le]; nlinarith only [hv_sq_ge, sq_nonneg (v t)]
      nlinarith only [hsq, Real.sqrt_nonneg (P t), hpos.2]
    have hu_pos : 0 < u t := hpos.1
    have hv_pos : 0 < v t := hpos.2
    have hP1_div_P : |P1 t / P t| ≤ 50 * V / Real.sqrt (P t) := by
      have h1 : P1 t / P t = u₁ / u t + v₁ / v t := by dsimp [P1, P]; field_simp [hu_pos.ne', hv_pos.ne']
      rw [h1]
      calc |u₁ / u t + v₁ / v t|
          ≤ |u₁ / u t| + |v₁ / v t| := abs_add_le _ _
        _ = |u₁| * (1 / u t) + |v₁| * (1 / v t) := by
            rw [abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos hv_pos]; ring
        _ ≤ V * (4 / Real.sqrt (P t)) + V * (46 / Real.sqrt (P t)) :=
            (add_le_add (mul_le_mul hu1_le hu_inv (by positivity) hV_nn)
              (mul_le_mul hv1_le hv_inv (by positivity) hV_nn))
        _ ≤ 50 * V / Real.sqrt (P t) := by
            have : 0 ≤ V / Real.sqrt (P t) := by positivity
            linarith only [this, show V * (4 / Real.sqrt (P t)) + V * (46 / Real.sqrt (P t)) =
              50 * (V / Real.sqrt (P t)) by ring, show 50 * V / Real.sqrt (P t) = 50 * (V / Real.sqrt (P t)) by ring]
    have hP2_div_P : |P2 / P t| ≤ V ^ 2 / P t := by
      dsimp [P2]; rw [abs_div, abs_of_pos hPpos]
      refine div_le_div_of_nonneg_right ?_ hPpos.le
      rw [hV2]
      have h1 : |2 * u₁ * v₁| = 2 * |u₁| * |v₁| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1]; nlinarith only [sq_nonneg (|u₁| - |v₁|), sq_abs u₁, sq_abs v₁]
    have hR1_norm : ‖R1 t‖ ≤ 3000 * V / Real.sqrt (P t) := by
      dsimp [R1]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hP2 : P t < 2
      · have hP1_le : |P1 t| ≤ 100 * V / Real.sqrt (P t) := by
          have : |P1 t| = P t * |P1 t / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P1 t / P t| ≤ 2 * (50 * V / Real.sqrt (P t)) :=
                mul_le_mul hP2.le hP1_div_P (abs_nonneg _) (by norm_num)
            _ = 100 * V / Real.sqrt (P t) := by ring
        calc |qStepD1 (P t - 1)| * |P1 t| ≤ 30 * (100 * V / Real.sqrt (P t)) :=
              mul_le_mul (abs_qStepD1_le _) hP1_le (abs_nonneg _) (by norm_num)
          _ = 3000 * V / Real.sqrt (P t) := by ring
      · have h0 : qStepD1 (P t - 1) = 0 := by
          unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        rw [h0, abs_zero, zero_mul]; positivity
    have hR2_norm : ‖R2 t‖ ≤ 700000 * V ^ 2 / P t := by
      dsimp [R2]; rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hP2 : P t < 2
      · have hP1_le : |P1 t| ≤ 100 * V / Real.sqrt (P t) := by
          have : |P1 t| = P t * |P1 t / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P1 t / P t| ≤ 2 * (50 * V / Real.sqrt (P t)) :=
                mul_le_mul hP2.le hP1_div_P (abs_nonneg _) (by norm_num)
            _ = 100 * V / Real.sqrt (P t) := by ring
        have hP1sq : P1 t ^ 2 ≤ 10000 * V ^ 2 / P t := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hP1_le 2
          rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hPpos.le] at h1
          linarith only [h1, show (100 : ℝ) ^ 2 * V ^ 2 / P t = 10000 * V ^ 2 / P t by ring]
        have hP2_le : |P2| ≤ 2 * V ^ 2 / P t := by
          have : |P2| = P t * |P2 / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P2 / P t| ≤ 2 * (V ^ 2 / P t) :=
                mul_le_mul hP2.le hP2_div_P (abs_nonneg _) (by norm_num)
            _ = 2 * V ^ 2 / P t := by ring
        calc |qStepD2 (P t - 1) * P1 t ^ 2 + qStepD1 (P t - 1) * P2|
            ≤ |qStepD2 (P t - 1) * P1 t ^ 2| + |qStepD1 (P t - 1) * P2| := abs_add_le _ _
          _ = |qStepD2 (P t - 1)| * P1 t ^ 2 + |qStepD1 (P t - 1)| * |P2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (P1 t))]
          _ ≤ 60 * (10000 * V ^ 2 / P t) + 30 * (2 * V ^ 2 / P t) :=
              (add_le_add (mul_le_mul (abs_qStepD2_le _) hP1sq (sq_nonneg _) (by norm_num))
                (mul_le_mul (abs_qStepD1_le _) hP2_le (abs_nonneg _) (by norm_num)))
          _ ≤ 700000 * V ^ 2 / P t := by
              have : 0 ≤ V ^ 2 / P t := by positivity
              linarith only [this, show 60 * (10000 * V ^ 2 / P t) + 30 * (2 * V ^ 2 / P t) =
                600060 * (V ^ 2 / P t) by ring, show 700000 * V ^ 2 / P t = 700000 * (V ^ 2 / P t) by ring]
      · have h1 : qStepD1 (P t - 1) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        have h2 : qStepD2 (P t - 1) = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        rw [h1, h2]; simp; positivity
    have hL1_le : |L1 t| ≤ 50 * V / Real.sqrt (P t) := by
      dsimp [L1]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log etaR)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      calc |u₁ / u t - v₁ / v t|
          ≤ |u₁ / u t| + |v₁ / v t| := abs_sub _ _
        _ = |u₁| * (1 / u t) + |v₁| * (1 / v t) := by
            rw [abs_div, abs_div, abs_of_pos hpos.1, abs_of_pos hpos.2]; ring
        _ ≤ V * (4 / Real.sqrt (P t)) + V * (46 / Real.sqrt (P t)) :=
            (add_le_add (mul_le_mul hu1_le hu_inv (by positivity) hV_nn)
              (mul_le_mul hv1_le hv_inv (by positivity) hV_nn))
        _ ≤ 50 * V / Real.sqrt (P t) := by
            have : 0 ≤ V / Real.sqrt (P t) := by positivity
            linarith only [this, show V * (4 / Real.sqrt (P t)) + V * (46 / Real.sqrt (P t)) =
              50 * (V / Real.sqrt (P t)) by ring, show 50 * V / Real.sqrt (P t) = 50 * (V / Real.sqrt (P t)) by ring]
    have hL2_le : |L2 t| ≤ 1806 * V ^ 2 / P t := by
      dsimp [L2]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log etaR)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      have h1 : u₁ ^ 2 / u t ^ 2 ≤ 5 * V ^ 2 / P t := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos.1) hPpos]
        have h1a : u₁ ^ 2 ≤ V ^ 2 := by rw [hV2]; linarith only [sq_nonneg v₁]
        nlinarith only [h1a, hu_sq_ge, hPpos]
      have h2 : v₁ ^ 2 / v t ^ 2 ≤ 1800 * V ^ 2 / P t := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos.2) hPpos]
        have h2a : v₁ ^ 2 ≤ V ^ 2 := by rw [hV2]; linarith only [sq_nonneg u₁]
        nlinarith only [h2a, hv_sq_ge, hPpos]
      calc |-(u₁ ^ 2 / u t ^ 2) + v₁ ^ 2 / v t ^ 2|
          ≤ |-(u₁ ^ 2 / u t ^ 2)| + |v₁ ^ 2 / v t ^ 2| := abs_add_le _ _
        _ = u₁ ^ 2 / u t ^ 2 + v₁ ^ 2 / v t ^ 2 := by
            rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 5 * V ^ 2 / P t + 1800 * V ^ 2 / P t := add_le_add h1 h2
        _ ≤ 1806 * V ^ 2 / P t := by
            have : 0 ≤ V ^ 2 / P t := by positivity
            linarith only [this, show 5 * V ^ 2 / P t + 1800 * V ^ 2 / P t = 1805 * (V ^ 2 / P t) by ring,
              show 1806 * V ^ 2 / P t = 1806 * (V ^ 2 / P t) by ring]
    have hE1_norm : ‖E1 t‖ ≤ 6000 * V / Real.sqrt (P t) := by
      dsimp [E1]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |qEtaD1 (L t)| * |L1 t| ≤ 120 * (50 * V / Real.sqrt (P t)) :=
            mul_le_mul (abs_qEtaD1_le _) hL1_le (abs_nonneg _) (by norm_num)
        _ = 6000 * V / Real.sqrt (P t) := by ring
    have hE2_norm : ‖E2 t‖ ≤ 10 ^ 8 * V ^ 2 / P t := by
      dsimp [E2]; rw [Complex.norm_real, Real.norm_eq_abs]
      have hL1sq : L1 t ^ 2 ≤ 2500 * V ^ 2 / P t := by
        calc L1 t ^ 2 = |L1 t| ^ 2 := (sq_abs _).symm
          _ ≤ (50 * V / Real.sqrt (P t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hL1_le 2
          _ = 2500 * V ^ 2 / P t := by rw [div_pow, mul_pow, Real.sq_sqrt hPpos.le]; ring
      calc |qEtaD2 (L t) * L1 t ^ 2 + qEtaD1 (L t) * L2 t|
          ≤ |qEtaD2 (L t) * L1 t ^ 2| + |qEtaD1 (L t) * L2 t| := abs_add_le _ _
        _ = |qEtaD2 (L t)| * L1 t ^ 2 + |qEtaD1 (L t)| * |L2 t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (L1 t))]
        _ ≤ 8000 * (2500 * V ^ 2 / P t) + 120 * (1806 * V ^ 2 / P t) :=
            (add_le_add (mul_le_mul (abs_qEtaD2_le _) hL1sq (sq_nonneg _) (by norm_num))
              (mul_le_mul (abs_qEtaD1_le _) hL2_le (abs_nonneg _) (by norm_num)))
        _ ≤ 10 ^ 8 * V ^ 2 / P t := by
            have : 0 ≤ V ^ 2 / P t := by positivity
            linarith only [this, show 8000 * (2500 * V ^ 2 / P t) + 120 * (1806 * V ^ 2 / P t) =
              20216720 * (V ^ 2 / P t) by ring, show (10 : ℝ) ^ 8 * V ^ 2 / P t = 10 ^ 8 * (V ^ 2 / P t) by ring]
    have hW1_norm : ‖W1 t‖ ≤ 50 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖ := by
      dsimp [W1]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖s‖ * |P1 t / P t| ≤ ‖s‖ * (50 * V / Real.sqrt (P t)) :=
        mul_le_mul_of_nonneg_left hP1_div_P (norm_nonneg s)
      calc ‖s‖ * |P1 t / P t| * ‖W t‖ ≤ ‖s‖ * (50 * V / Real.sqrt (P t)) * ‖W t‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 50 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖ := by ring
    have hW2_norm : ‖W2 t‖ ≤ (2501 * ‖s‖ + 2500 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
      dsimp [W2]; rw [norm_mul]
      have hP1sq : P1 t ^ 2 / P t ^ 2 ≤ 2500 * V ^ 2 / P t := by
        calc P1 t ^ 2 / P t ^ 2 = |P1 t / P t| ^ 2 := by rw [sq_abs, div_pow]
          _ ≤ (50 * V / Real.sqrt (P t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP1_div_P 2
          _ = 2500 * V ^ 2 / P t := by rw [div_pow, mul_pow, Real.sq_sqrt hPpos.le]; ring
      have h1 : ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
          (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ ≤ (2501 * ‖s‖ + 2500 * ‖s‖ ^ 2) * (V ^ 2 / P t) := by
        calc ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
                (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖
            ≤ ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ +
                ‖(-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖s‖ * |P2 / P t - P1 t ^ 2 / P t ^ 2| + ‖s‖ ^ 2 * |P1 t ^ 2 / P t ^ 2| := by
              rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖s‖ * (|P2 / P t| + P1 t ^ 2 / P t ^ 2) + ‖s‖ ^ 2 * (P1 t ^ 2 / P t ^ 2) := by
              have ha := abs_sub (P2 / P t) (P1 t ^ 2 / P t ^ 2)
              rw [abs_of_nonneg (by positivity : 0 ≤ P1 t ^ 2 / P t ^ 2)] at ha ⊢
              exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg s)) le_rfl
          _ ≤ ‖s‖ * (V ^ 2 / P t + 2500 * V ^ 2 / P t) + ‖s‖ ^ 2 * (2500 * V ^ 2 / P t) :=
              (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP2_div_P hP1sq) (norm_nonneg s))
                (mul_le_mul_of_nonneg_left hP1sq (sq_nonneg _)))
          _ = (2501 * ‖s‖ + 2500 * ‖s‖ ^ 2) * (V ^ 2 / P t) := by ring
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hVsq_P : (V / Real.sqrt (P t)) * (V / Real.sqrt (P t)) = V ^ 2 / P t := by
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hPpos.le]
    have hS : ‖g'' t‖ ≤ 5 * 10 ^ 8 * (1 + ‖s‖ + ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
      dsimp only [g'']; rw [ite_eq_left hpos]
      have ht1 : ‖R2 t * E t * W t‖ ≤ 700000 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R2 t‖ * ‖E t‖ * ‖W t‖ ≤ (700000 * V ^ 2 / P t) * 1 * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR2_norm hE_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = 700000 * (V ^ 2 / P t) * ‖W t‖ := by ring
      have ht2 : ‖R t * E2 t * W t‖ ≤ 10 ^ 8 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R t‖ * ‖E2 t‖ * ‖W t‖ ≤ 1 * (10 ^ 8 * V ^ 2 / P t) * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR_norm hE2_norm (norm_nonneg _) zero_le_one) (norm_nonneg _)
          _ = 10 ^ 8 * (V ^ 2 / P t) * ‖W t‖ := by ring
      have ht3 : ‖R t * E t * W2 t‖ ≤ (2501 * ‖s‖ + 2500 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        have h1 : ‖R t‖ * ‖E t‖ ≤ 1 := by
          calc ‖R t‖ * ‖E t‖ ≤ 1 * 1 := mul_le_mul hR_norm hE_norm (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖R t‖ * ‖E t‖ * ‖W2 t‖ ≤ 1 * ((2501 * ‖s‖ + 2500 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖) :=
              mul_le_mul h1 hW2_norm (norm_nonneg _) zero_le_one
          _ = (2501 * ‖s‖ + 2500 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := one_mul _
      have ht4 : ‖R1 t * E1 t * W t‖ ≤ 18000000 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R1 t‖ * ‖E1 t‖ * ‖W t‖
            ≤ (3000 * V / Real.sqrt (P t)) * (6000 * V / Real.sqrt (P t)) * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR1_norm hE1_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = 18000000 * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 18000000 * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have ht5 : ‖R1 t * E t * W1 t‖ ≤ 150000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R1 t‖ * ‖E t‖ * ‖W1 t‖
            ≤ ((3000 * V / Real.sqrt (P t)) * 1) * (50 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖) :=
              mul_le_mul (mul_le_mul hR1_norm hE_norm (norm_nonneg _) (by positivity)) hW1_norm
                (norm_nonneg _) (by positivity)
          _ = 150000 * ‖s‖ * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 150000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have ht6 : ‖R t * E1 t * W1 t‖ ≤ 300000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R t‖ * ‖E1 t‖ * ‖W1 t‖
            ≤ (1 * (6000 * V / Real.sqrt (P t))) * (50 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖) :=
              mul_le_mul (mul_le_mul hR_norm hE1_norm (norm_nonneg _) zero_le_one) hW1_norm
                (norm_nonneg _) (by positivity)
          _ = 300000 * ‖s‖ * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 300000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have htri := norm_add_le (R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t)
        (2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t))
      have htriA := norm_add_le (R2 t * E t * W t + R t * E2 t * W t) (R t * E t * W2 t)
      have htriA1 := norm_add_le (R2 t * E t * W t) (R t * E2 t * W t)
      have htriB : ‖2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)‖ ≤
          2 * (‖R1 t * E1 t * W t‖ + ‖R1 t * E t * W1 t‖ + ‖R t * E1 t * W1 t‖) := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1 := norm_add_le (R1 t * E1 t * W t + R1 t * E t * W1 t) (R t * E1 t * W1 t)
        have h2 := norm_add_le (R1 t * E1 t * W t) (R1 t * E t * W1 t)
        linarith only [h1, h2]
      have hfac_nn : 0 ≤ (V ^ 2 / P t) * ‖W t‖ := by positivity
      have hsn : 0 ≤ ‖s‖ := norm_nonneg s
      have hsn2 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
      nlinarith only [htri, htriA, htriA1, htriB, ht1, ht2, ht3, ht4, ht5, ht6, hfac_nn, hsn, hsn2]
    have hPinv : 1 / P t ≤ 1806 * Q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hQpos.le, Real.rpow_one, one_div]
      have : Q / 1806 ≤ P t := by linarith only [hQ_le_1806P]
      calc (P t)⁻¹ ≤ (Q / 1806)⁻¹ := inv_anti₀ (by positivity) this
        _ = 1806 * Q⁻¹ := by field_simp [hQpos.ne']
    have hcomb : (V ^ 2 / P t) * ‖W t‖ ≤ (1806 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1) := by
      calc (V ^ 2 / P t) * ‖W t‖
          = V ^ 2 * (1 / P t) * ‖W t‖ := by ring
        _ ≤ V ^ 2 * (1806 * Q ^ (-1 : ℝ)) * ((1806 : ℝ) ^ s.re * Q ^ (-s.re)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPinv (sq_nonneg _)) hW_norm (norm_nonneg _) (by positivity)
        _ = ((1806 : ℝ) ^ s.re * (1806 : ℝ) ^ (1 : ℝ)) * V ^ 2 * (Q ^ (-s.re) * Q ^ (-1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (1806 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1806), ← Real.rpow_add hQpos]; ring_nf
    calc ‖g'' t‖ ≤ 5 * 10 ^ 8 * (1 + ‖s‖ + ‖s‖ ^ 2) * ((V ^ 2 / P t) * ‖W t‖) := by linarith only [hS]
      _ ≤ 5 * 10 ^ 8 * (1 + ‖s‖ + ‖s‖ ^ 2) * ((1806 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ ≤ C * Q ^ (-s.re - 1) := by
          dsimp [C]; rw [hV2]
          have hnn : 0 ≤ (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) * Q ^ (-s.re - 1) := by
            positivity
          nlinarith only [hnn]
  have hM_nn : 0 ≤ M := by
    have h0 := hM 0 (min_le_left _ _) (le_max_left _ _)
    exact (Real.rpow_nonneg (by positivity) _).trans h0
  have hdiff := norm_second_diff_le (α := α) (M := C * M) (mul_nonneg (by dsimp [C]; positivity) hM_nn)
    hd1 hd2 hc1 (fun t ht1 ht2 => (hg''_bnd t).trans (mul_le_mul_of_nonneg_left (hM t ht1 ht2) (by dsimp [C]; positivity)))
  simpa only [mul_assoc] using hdiff

end

end ZS3Mitsui
end

/- Adapted from ZS3Siegel1a in AntZsqrt3RademacherMitsuiTernary at fbf7a1ce84. -/
section
namespace ZS3Mitsui

open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators
open ZS3Aux (qStep qEta qStep_of_le_zero qStep_of_one_le qEta_eq_zero_of_le
  qEta_eq_zero_of_ge qEta_sum_three summable_int_pair_sq_rpow)

noncomputable section

private lemma emb_linear_lower_bound {d : ZS3} (hd : d ≠ 0) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∀ x y : ℝ,
      c_d * (1 + x ^ 2 + y ^ 2) ≤
        1 + (emb1 d * (x + y * Real.sqrt 11)) ^ 2 +
          (sg * (emb2 d * (x - y * Real.sqrt 11))) ^ 2 := by
  have he1d : emb1 d ≠ 0 := emb1_ne_zero hd
  have he2d : emb2 d ≠ 0 := emb2_ne_zero hd
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  let A : ℝ := 1 / |emb1 d| + 1 / |emb2 d|
  have hA : 0 < A := by dsimp [A]; positivity
  let K : ℝ := max 1 (10 * A ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K, by positivity, fun x y => ?_⟩
  rw [mul_pow sg, hsg2, one_mul]
  set u := emb1 d * (x + y * Real.sqrt 11)
  set v := emb2 d * (x - y * Real.sqrt 11)
  have hu_eq : x + y * Real.sqrt 11 = u / emb1 d := by dsimp [u]; field_simp [he1d]
  have hv_eq : x - y * Real.sqrt 11 = v / emb2 d := by dsimp [v]; field_simp [he2d]
  have h23pos : 0 < 2 * Real.sqrt 11 := by linarith only [sqrt3_pos]
  have hy_eq : y = (u / emb1 d - v / emb2 d) / (2 * Real.sqrt 11) := by
    have h1 : y * (2 * Real.sqrt 11) = u / emb1 d - v / emb2 d := by linarith only [hu_eq, hv_eq]
    exact (eq_div_iff h23pos.ne').mpr h1
  have hsq_ge2 : (2 : ℝ) ≤ 2 * Real.sqrt 11 := by linarith only [one_lt_sqrt3]
  have hy_abs : |y| ≤ (|u| / |emb1 d| + |v| / |emb2 d|) / 2 := by
    rw [hy_eq, abs_div, abs_of_pos h23pos]
    calc |u / emb1 d - v / emb2 d| / (2 * Real.sqrt 11)
        ≤ (|u / emb1 d| + |v / emb2 d|) / (2 * Real.sqrt 11) :=
          div_le_div_of_nonneg_right (abs_sub _ _) h23pos.le
      _ ≤ (|u| / |emb1 d| + |v| / |emb2 d|) / 2 := by
          rw [abs_div, abs_div]
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq_ge2
  have hx_abs : |x| ≤ 2 * (|u| / |emb1 d| + |v| / |emb2 d|) := by
    have hx_eq : x = (u / emb1 d + v / emb2 d) / 2 := by linarith only [hu_eq, hv_eq]
    rw [hx_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := abs_add_le (u / emb1 d) (v / emb2 d)
    rw [abs_div, abs_div] at h
    linarith only [h, abs_nonneg (u / emb1 d + v / emb2 d)]
  have hsum_le : |u| / |emb1 d| + |v| / |emb2 d| ≤ A * Real.sqrt (u ^ 2 + v ^ 2) := by
    have hu_le : |u| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg v])
    have hv_le : |v| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u])
    calc |u| / |emb1 d| + |v| / |emb2 d|
        ≤ Real.sqrt (u ^ 2 + v ^ 2) / |emb1 d| + Real.sqrt (u ^ 2 + v ^ 2) / |emb2 d| :=
          (add_le_add (div_le_div_of_nonneg_right hu_le (abs_nonneg _))
            (div_le_div_of_nonneg_right hv_le (abs_nonneg _)))
      _ = A * Real.sqrt (u ^ 2 + v ^ 2) := by dsimp [A]; ring
  have hxy_sq : x ^ 2 + y ^ 2 ≤ 10 * A ^ 2 * (u ^ 2 + v ^ 2) := by
    have hx2 : x ^ 2 ≤ 4 * (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg x)
        (hx_abs.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) 2
      rw [sq_abs] at h1
      linarith only [h1, show (2 * (A * Real.sqrt (u ^ 2 + v ^ 2))) ^ 2 =
        4 * (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 by ring]
    have hy2 : y ^ 2 ≤ (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg y)
        (hy_abs.trans ((div_le_self (by positivity) (by norm_num)).trans hsum_le)) 2
      rwa [sq_abs] at h1
    have hsqA : (A * Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 = A ^ 2 * (u ^ 2 + v ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsqA] at hx2 hy2
    have hnn : 0 ≤ A ^ 2 * (u ^ 2 + v ^ 2) := by positivity
    linarith only [hx2, hy2, hnn]
  rw [one_div, inv_mul_le_iff₀ hK]
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 10 * A ^ 2 ≤ K := le_max_right _ _
  have h2 : 10 * A ^ 2 * (u ^ 2 + v ^ 2) ≤ K * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right hK2 (by positivity)
  linarith only [hK1, hxy_sq, h2]

private lemma summable_qKernel_shift {d : ZS3} {sg c_d : ℝ} (hc_d_pos : 0 < c_d)
    (hlin : ∀ x y : ℝ, c_d * (1 + x ^ 2 + y ^ 2) ≤
      1 + (emb1 d * (x + y * Real.sqrt 11)) ^ 2 + (sg * (emb2 d * (x - y * Real.sqrt 11))) ^ 2)
    {s : ℂ} (hs : 1 < s.re) (c1 c2 : ℝ) :
    Summable (fun ab : ℤ × ℤ =>
      qKernel s (emb1 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * Real.sqrt 11))
        (sg * (emb2 d * (((ab.1 : ℝ) + c1) - ((ab.2 : ℝ) + c2) * Real.sqrt 11)))) := by
  have hs0 : 0 < s.re := by linarith only [hs]
  let M : ℝ := |c1| + |c2| + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg c1, abs_nonneg c2]
  have hs1 : 0 < s.re - 1 := by linarith only [hs]
  have hdom := (summable_int_pair_sq_rpow hs1).mul_left
    ((1806 : ℝ) ^ s.re * (5 * M ^ 2 / c_d) ^ s.re)
  refine Summable.of_norm_bounded hdom fun ab => ?_
  set u := emb1 d * (((ab.1 : ℝ) + c1) + ((ab.2 : ℝ) + c2) * Real.sqrt 11)
  set v := sg * (emb2 d * (((ab.1 : ℝ) + c1) - ((ab.2 : ℝ) + c2) * Real.sqrt 11))
  by_cases h0 : qKernel s u v = 0
  · rw [h0, norm_zero]; positivity
  have hsupp := qKernel_support_bounds h0
  rcases hsupp with ⟨hu, hv, _huv, _, _, _, _, hQ1806⟩
  have hnorm : ‖qKernel s u v‖ ≤ (u * v) ^ (-s.re) := norm_qKernel_le hu hv
  have hga : (ab.1 : ℝ) ^ 2 ≤ 2 * ((ab.1 : ℝ) + c1) ^ 2 + 2 * M ^ 2 := by
    have h1 : |(ab.1 : ℝ)| ≤ |(ab.1 : ℝ) + c1| + M := by
      have habs := abs_sub_abs_le_abs_sub (ab.1 : ℝ) ((ab.1 : ℝ) + c1)
      rw [show (ab.1 : ℝ) - ((ab.1 : ℝ) + c1) = -c1 by ring, abs_neg] at habs
      have h2 : |c1| ≤ M := by dsimp [M]; linarith only [abs_nonneg c2]
      linarith only [habs, h2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith only [h2, sq_nonneg (|(ab.1 : ℝ) + c1| - M), sq_abs ((ab.1 : ℝ) + c1)]
  have hgb : (ab.2 : ℝ) ^ 2 ≤ 2 * ((ab.2 : ℝ) + c2) ^ 2 + 2 * M ^ 2 := by
    have h1 : |(ab.2 : ℝ)| ≤ |(ab.2 : ℝ) + c2| + M := by
      have habs := abs_sub_abs_le_abs_sub (ab.2 : ℝ) ((ab.2 : ℝ) + c2)
      rw [show (ab.2 : ℝ) - ((ab.2 : ℝ) + c2) = -c2 by ring, abs_neg] at habs
      have h2 : |c2| ≤ M := by dsimp [M]; linarith only [abs_nonneg c1]
      linarith only [habs, h2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith only [h2, sq_nonneg (|(ab.2 : ℝ) + c2| - M), sq_abs ((ab.2 : ℝ) + c2)]
  have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM1]
  have h12 : 1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 ≤
      5 * M ^ 2 * (1 + ((ab.1 : ℝ) + c1) ^ 2 + ((ab.2 : ℝ) + c2) ^ 2) := by
    have hx2 : 0 ≤ ((ab.1 : ℝ) + c1) ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ ((ab.2 : ℝ) + c2) ^ 2 := sq_nonneg _
    have h1 : 2 * ((ab.1 : ℝ) + c1) ^ 2 ≤ 5 * M ^ 2 * ((ab.1 : ℝ) + c1) ^ 2 := by
      nlinarith only [hM2, hx2]
    have h2 : 2 * ((ab.2 : ℝ) + c2) ^ 2 ≤ 5 * M ^ 2 * ((ab.2 : ℝ) + c2) ^ 2 := by
      nlinarith only [hM2, hy2]
    linarith only [hga, hgb, hM2, h1, h2]
  have hlin' : c_d * (1 + ((ab.1 : ℝ) + c1) ^ 2 + ((ab.2 : ℝ) + c2) ^ 2) ≤ 1 + u ^ 2 + v ^ 2 :=
    hlin ((ab.1 : ℝ) + c1) ((ab.2 : ℝ) + c2)
  have hlb : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / (1806 * (5 * M ^ 2 / c_d)) ≤ u * v := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hlin' (by positivity : 0 ≤ 5 * M ^ 2)
    have h2 : 1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 ≤
        (5 * M ^ 2 / c_d) * (1 + u ^ 2 + v ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_d_pos]
      nlinarith only [h12, h1, hc_d_pos]
    have h3 := mul_le_mul_of_nonneg_left hQ1806 (by positivity : 0 ≤ 5 * M ^ 2 / c_d)
    linarith only [h2, h3]
  calc ‖qKernel s u v‖
      ≤ (u * v) ^ (-s.re) := hnorm
    _ ≤ ((1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / (1806 * (5 * M ^ 2 / c_d))) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlb (by linarith only [hs0])
    _ = (1806 : ℝ) ^ s.re * (5 * M ^ 2 / c_d) ^ s.re *
          (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-((s.re - 1) + 1)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          Real.mul_rpow (by norm_num) (by positivity), show -((s.re - 1) + 1) = -s.re by ring]
        ring

set_option maxHeartbeats 800000 in

private lemma kernel_lattice_sum_analytic {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun z : ZS3 => qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z)) ∧
        A s = ∑' z : ZS3, qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z) := by
  letI : Fintype (QMod d) := fintypeQMod hd
  choose rep hrep using fun r : QMod d => qModMk_surjective d r
  have he1d : emb1 d ≠ 0 := emb1_ne_zero hd
  have he2d : emb2 d ≠ 0 := emb2_ne_zero hd
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  have hsq3 : Real.sqrt 11 ≠ 0 := sqrt3_pos.ne'
  let α₂ : QMod d → ℝ := fun r =>
    (emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d) / (2 * Real.sqrt 11)
  let α₁ : QMod d → ℝ := fun r => emb1 (rep r) / emb1 d - α₂ r * Real.sqrt 11
  have hα_emb1 : ∀ r : QMod d, emb1 d * (α₁ r + α₂ r * Real.sqrt 11) = emb1 (rep r) := fun r => by
    dsimp [α₁]; field_simp [he1d]; ring
  have hα_emb2 : ∀ r : QMod d, emb2 d * (α₁ r - α₂ r * Real.sqrt 11) = emb2 (rep r) := fun r => by
    have hstep : α₁ r - α₂ r * Real.sqrt 11 = emb2 (rep r) / emb2 d := by
      have h2 : α₂ r * (2 * Real.sqrt 11) = emb1 (rep r) / emb1 d - emb2 (rep r) / emb2 d := by
        dsimp [α₂]
        exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsq3)
      dsimp [α₁]
      linarith only [h2]
    rw [hstep, mul_div_cancel₀ _ he2d]
  let H : ℂ → ℝ → ℝ → ℂ := fun s x y =>
    qKernel s (emb1 d * (x + y * Real.sqrt 11)) (sg * (emb2 d * (x - y * Real.sqrt 11)))
  have hH_lattice : ∀ (s : ℂ) (a b : ℤ) (r : QMod d),
      H s ((a : ℝ) + α₁ r) ((b : ℝ) + α₂ r) =
        qKernel s (emb1 (d * ⟨a, b⟩ + rep r)) (sg * emb2 (d * ⟨a, b⟩ + rep r)) := by
    intro s a b r
    dsimp only [H]
    congr 1
    · rw [emb1_add, emb1_mul, ← hα_emb1 r]; simp only [emb1]; ring
    · rw [emb2_add, emb2_mul, ← hα_emb2 r]; simp only [emb2]; ring
  let Rterm : ℤ × ℤ → ℂ → ℂ := fun ab s =>
    ∑ r : QMod d, χ r *
      ((H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
        (α₂ r : ℂ) *
          (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) - H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) +
       (H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
        (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))))
  obtain ⟨c_d, hc_d_pos, hlin⟩ := emb_linear_lower_bound hd sg hsg
  let Mα : ℝ := 1 + ∑ r : QMod d, (|α₁ r| + |α₂ r|)
  have hMα_ge1 : 1 ≤ Mα := by
    have : 0 ≤ ∑ r : QMod d, (|α₁ r| + |α₂ r|) :=
      Finset.sum_nonneg fun r _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp [Mα]; linarith only [this]
  have hα_le : ∀ r : QMod d, |α₁ r| ≤ Mα ∧ |α₂ r| ≤ Mα := fun r => by
    have hle : |α₁ r| + |α₂ r| ≤ ∑ r' : QMod d, (|α₁ r'| + |α₂ r'|) :=
      Finset.single_le_sum (f := fun r' : QMod d => |α₁ r'| + |α₂ r'|)
        (fun r' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ r)
    constructor <;> dsimp [Mα] <;> linarith only [hle, abs_nonneg (α₁ r), abs_nonneg (α₂ r)]
  have hshift_geom : ∀ (a b : ℤ) (x y : ℝ), |x - (a : ℝ)| ≤ Mα + 1 → |y - (b : ℝ)| ≤ Mα + 1 →
      1 + (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 5 * (Mα + 1) ^ 2 * (1 + x ^ 2 + y ^ 2) := by
    intro a b x y hx hy
    have ha : (a : ℝ) ^ 2 ≤ 2 * x ^ 2 + 2 * (Mα + 1) ^ 2 := by
      have h1 : |(a : ℝ)| ≤ |x| + (Mα + 1) := by
        have := abs_sub_abs_le_abs_sub (a : ℝ) x
        rw [abs_sub_comm] at this
        linarith only [this, hx]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (|x| - (Mα + 1)), sq_abs x]
    have hb : (b : ℝ) ^ 2 ≤ 2 * y ^ 2 + 2 * (Mα + 1) ^ 2 := by
      have h1 : |(b : ℝ)| ≤ |y| + (Mα + 1) := by
        have := abs_sub_abs_le_abs_sub (b : ℝ) y
        rw [abs_sub_comm] at this
        linarith only [this, hy]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith only [h2, sq_nonneg (|y| - (Mα + 1)), sq_abs y]
    have hM2 : 1 ≤ (Mα + 1) ^ 2 := by nlinarith only [hMα_ge1]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h1 : 2 * x ^ 2 ≤ 5 * (Mα + 1) ^ 2 * x ^ 2 := by nlinarith only [hM2, hx2]
    have h2 : 2 * y ^ 2 ≤ 5 * (Mα + 1) ^ 2 * y ^ 2 := by nlinarith only [hM2, hy2]
    linarith only [ha, hb, hM2, h1, h2]
  let Kgeo : ℝ := 5 * (Mα + 1) ^ 2 / c_d
  have hKgeo_pos : 0 < Kgeo := by dsimp [Kgeo]; positivity
  let Kvec : ℝ := (emb1 d) ^ 2 * 11 + (emb2 d) ^ 2 * 11
  have hKvec_nn : 0 ≤ Kvec := by dsimp [Kvec]; positivity
  have hRterm_le : ∀ (ab : ℤ × ℤ) (s : ℂ), 0 < s.re →
      ‖Rterm ab s‖ ≤
        (Fintype.card (QMod d) : ℝ) * (2 * Mα * (Mα + 1)) *
          (10 ^ 9 * (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * Kvec) *
          Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1) := by
    intro ab s hs
    dsimp only [Rterm]
    calc ‖∑ r : QMod d, _‖
        ≤ ∑ r : QMod d, ‖χ r * _‖ := norm_sum_le _ _
      _ ≤ ∑ _r : QMod d, (2 * Mα * (Mα + 1)) *
            (10 ^ 9 * (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * Kvec) *
            (Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (norm_qChar_le_one hd χ r)).trans ?_
          set M_ab : ℝ := Kgeo ^ (s.re + 1) * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1)
          have hM_bound : ∀ x y : ℝ, |x - (ab.1 : ℝ)| ≤ Mα + 1 → |y - (ab.2 : ℝ)| ≤ Mα + 1 →
              (1 + (emb1 d * (x + y * Real.sqrt 11)) ^ 2 +
                (sg * (emb2 d * (x - y * Real.sqrt 11))) ^ 2) ^ (-s.re - 1) ≤ M_ab := by
            intro x y hx hy
            have h1 := hshift_geom ab.1 ab.2 x y hx hy
            have h2 := hlin x y
            have h3 : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / Kgeo ≤
                1 + (emb1 d * (x + y * Real.sqrt 11)) ^ 2 +
                  (sg * (emb2 d * (x - y * Real.sqrt 11))) ^ 2 := by
              rw [div_le_iff₀ hKgeo_pos]
              dsimp [Kgeo]
              rw [mul_div_assoc', le_div_iff₀ hc_d_pos]
              have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * (Mα + 1) ^ 2)
              have hcomm : 5 * (Mα + 1) ^ 2 * (c_d * (1 + x ^ 2 + y ^ 2)) =
                  c_d * (5 * (Mα + 1) ^ 2 * (1 + x ^ 2 + y ^ 2)) := by ring
              have h1c := mul_le_mul_of_nonneg_left h1 hc_d_pos.le
              linarith only [h1c, hmul, hcomm]
            have hbase_pos : 0 < (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) / Kgeo := by positivity
            have h4 := Real.rpow_le_rpow_of_nonpos hbase_pos h3
              (show -s.re - 1 ≤ 0 by linarith only [hs])
            refine h4.trans_eq ?_
            dsimp [M_ab]
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow hKgeo_pos.le, ← Real.rpow_neg hKgeo_pos.le,
              show -(-s.re - 1) = s.re + 1 by ring, mul_comm]
          have hy_diff := qKernel_line_second_diff hs
            (emb1 d * (((ab.1 : ℝ) + α₁ r) + (ab.2 : ℝ) * Real.sqrt 11))
            (sg * (emb2 d * (((ab.1 : ℝ) + α₁ r) - (ab.2 : ℝ) * Real.sqrt 11)))
            (emb1 d * Real.sqrt 11) (-(sg * emb2 d * Real.sqrt 11)) (α₂ r)
          rcases hy_diff with ⟨Cy, _, hCy_eq, hy_bnd⟩
          have hy_norm : ‖H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
              (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
                H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))‖ ≤
              Mα * (Mα + 1) *
                (10 ^ 9 * (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * Kvec) * M_ab := by
            have hby := hy_bnd M_ab fun t ht1 ht2 => by
              have ht_abs : |t| ≤ Mα + 1 := by
                have h1 : -(Mα + 1) ≤ min 0 (min 1 (α₂ r)) :=
                  le_min (by linarith only [hMα_ge1]) (le_min (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).2).1]))
                have h2 : max 0 (max 1 (α₂ r)) ≤ Mα + 1 :=
                  max_le (by linarith only [hMα_ge1]) (max_le (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).2).2]))
                rw [abs_le]; constructor <;> linarith only [h1, h2, ht1, ht2]
              convert hM_bound ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + t)
                (by rw [add_sub_cancel_left]; linarith only [(hα_le r).1])
                (by rw [add_sub_cancel_left]; exact ht_abs) using 2 <;> ring
            have hconv : ‖H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
                H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) -
                (α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
                  H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))‖ ≤
                |α₂ r| * (|α₂ r| + 1) * Cy * M_ab := by
              convert hby using 3 <;> dsimp [H] <;> congr 1 <;> ring
            refine hconv.trans ?_
            rw [hCy_eq]
            have hkv : (emb1 d * Real.sqrt 11) ^ 2 + (-(sg * emb2 d * Real.sqrt 11)) ^ 2 ≤ Kvec := by
              have e : (emb1 d * Real.sqrt 11) ^ 2 + (-(sg * emb2 d * Real.sqrt 11)) ^ 2 =
                  emb1 d ^ 2 * Real.sqrt 11 ^ 2 + sg ^ 2 * (emb2 d ^ 2 * Real.sqrt 11 ^ 2) := by
                ring
              rw [e, sqrt3_sq, hsg2]
              dsimp [Kvec]; nlinarith only [sq_nonneg (emb1 d), sq_nonneg (emb2 d)]
            have ha2 : |α₂ r| * (|α₂ r| + 1) ≤ Mα * (Mα + 1) :=
              mul_le_mul (hα_le r).2 (by linarith only [(hα_le r).2]) (by positivity)
                (by linarith only [hMα_ge1])
            gcongr
          have hx_diff := qKernel_line_second_diff hs
            (emb1 d * ((ab.1 : ℝ) + (ab.2 : ℝ) * Real.sqrt 11))
            (sg * (emb2 d * ((ab.1 : ℝ) - (ab.2 : ℝ) * Real.sqrt 11)))
            (emb1 d) (sg * emb2 d) (α₁ r)
          rcases hx_diff with ⟨Cx, _, hCx_eq, hx_bnd⟩
          have hx_norm : ‖H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
              (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))‖ ≤
              Mα * (Mα + 1) *
                (10 ^ 9 * (1 + ‖s‖ + ‖s‖ ^ 2) * (1806 : ℝ) ^ (s.re + 1) * Kvec) * M_ab := by
            have hbx := hx_bnd M_ab fun t ht1 ht2 => by
              have ht_abs : |t| ≤ Mα + 1 := by
                have h1 : -(Mα + 1) ≤ min 0 (min 1 (α₁ r)) :=
                  le_min (by linarith only [hMα_ge1]) (le_min (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).1).1]))
                have h2 : max 0 (max 1 (α₁ r)) ≤ Mα + 1 :=
                  max_le (by linarith only [hMα_ge1]) (max_le (by linarith only [hMα_ge1])
                    (by linarith only [(abs_le.mp (hα_le r).1).2]))
                rw [abs_le]; constructor <;> linarith only [h1, h2, ht1, ht2]
              convert hM_bound ((ab.1 : ℝ) + t) (ab.2 : ℝ)
                (by rw [add_sub_cancel_left]; exact ht_abs)
                (by rw [sub_self, abs_zero]; linarith only [hMα_ge1]) using 2 <;> ring
            have hconv : ‖H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ) -
                (α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))‖ ≤
                |α₁ r| * (|α₁ r| + 1) * Cx * M_ab := by
              convert hbx using 3 <;> dsimp [H] <;> congr 1 <;> ring
            refine hconv.trans ?_
            rw [hCx_eq]
            have hkv : emb1 d ^ 2 + (sg * emb2 d) ^ 2 ≤ Kvec := by
              rw [mul_pow, hsg2, one_mul]
              dsimp [Kvec]; nlinarith only [sq_nonneg (emb1 d), sq_nonneg (emb2 d)]
            have ha1 : |α₁ r| * (|α₁ r| + 1) ≤ Mα * (Mα + 1) :=
              mul_le_mul (hα_le r).1 (by linarith only [(hα_le r).1]) (by positivity)
                (by linarith only [hMα_ge1])
            gcongr
          exact (norm_add_le _ _).trans (by linarith only [hy_norm, hx_norm])
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

  have htail_diff : DifferentiableOn ℂ (fun s => ∑' ab : ℤ × ℤ, Rterm ab s) {s : ℂ | 0 < s.re} := by
    have hRterm_diff : ∀ ab : ℤ × ℤ, Differentiable ℂ (Rterm ab) := by
      intro ab; dsimp only [Rterm]
      refine Differentiable.fun_sum fun r _ => (differentiable_const _).mul ?_
      have hH_d : ∀ x y : ℝ, Differentiable ℂ (fun s => H s x y) :=
        fun x y => qKernel_differentiable _ _
      exact (((hH_d _ _).sub (hH_d _ _)).sub
          ((differentiable_const _).mul ((hH_d _ _).sub (hH_d _ _)))).add
        (((hH_d _ _).sub (hH_d _ _)).sub
          ((differentiable_const _).mul ((hH_d _ _).sub (hH_d _ _))))
    intro s₀ hs₀
    change 0 < s₀.re at hs₀
    set ρ : ℝ := s₀.re / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hs₀]
    set R0 : ℝ := ‖s₀‖ + 1
    have hR0 : 0 < R0 := by dsimp [R0]; positivity
    let U : Set ℂ := {s : ℂ | ρ < s.re ∧ ‖s‖ < R0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hs₀_U : s₀ ∈ U := ⟨by dsimp [ρ]; linarith only [hs₀], by dsimp [R0]; linarith only⟩
    let C_U : ℝ := (Fintype.card (QMod d) : ℝ) * (2 * Mα * (Mα + 1)) *
        (10 ^ 9 * (1 + R0 + R0 ^ 2) * (1806 : ℝ) ^ (R0 + 1) * Kvec) *
        (max 1 Kgeo) ^ (R0 + 1)
    have hu_summ : Summable (fun ab : ℤ × ℤ =>
        C_U * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1))) :=
      (summable_int_pair_sq_rpow hρ).mul_left C_U
    have hterm_le : ∀ (ab : ℤ × ℤ) (s : ℂ), s ∈ U →
        ‖Rterm ab s‖ ≤ C_U * (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1)) := by
      intro ab s ⟨hsρ, hsR⟩
      have hs0 : 0 < s.re := hρ.trans hsρ
      have hsre_le : s.re ≤ R0 := (Complex.re_le_norm s).trans hsR.le
      have hb := hRterm_le ab s hs0
      refine hb.trans ?_
      have h1 : 1 + ‖s‖ + ‖s‖ ^ 2 ≤ 1 + R0 + R0 ^ 2 := by
        have : ‖s‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg s) hsR.le 2
        linarith only [hsR, this]
      have h2 : (1806 : ℝ) ^ (s.re + 1) ≤ (1806 : ℝ) ^ (R0 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsre_le])
      have h3 : Kgeo ^ (s.re + 1) ≤ (max 1 Kgeo) ^ (R0 + 1) := by
        calc Kgeo ^ (s.re + 1) ≤ (max 1 Kgeo) ^ (s.re + 1) :=
              Real.rpow_le_rpow hKgeo_pos.le (le_max_right _ _) (by linarith only [hs0])
          _ ≤ (max 1 Kgeo) ^ (R0 + 1) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith only [hsre_le])
      have h4 : (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-s.re - 1) ≤
          (1 + (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-(ρ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le
          (by linarith only [sq_nonneg (ab.1 : ℝ), sq_nonneg (ab.2 : ℝ)])
          (by linarith only [hsρ])
      dsimp only [C_U]
      gcongr
    have hdiffU := differentiableOn_tsum_of_summable_norm hu_summ
      (fun ab => (hRterm_diff ab).differentiableOn) hU_open hterm_le
    exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt

  refine ⟨fun s => ∑' ab : ℤ × ℤ, Rterm ab s, htail_diff, fun s hs => ?_⟩
  have hH_summ_shift : ∀ (c1 c2 : ℝ),
      Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c1) ((ab.2 : ℝ) + c2)) :=
    fun c1 c2 => summable_qKernel_shift hc_d_pos hlin hs c1 c2
  have htele : ∑' ab : ℤ × ℤ, Rterm ab s =
      ∑' ab : ℤ × ℤ, ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) := by
    have hsumm_r : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
        χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) := fun r =>
      (hH_summ_shift (α₁ r) (α₂ r)).mul_left (χ r)
    have hsumm_x1 : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
        χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) :=
      fun r => (((hH_summ_shift (α₁ r) 1).sub
        (by simpa using hH_summ_shift (α₁ r) 0)).mul_left _).mul_left _
    have hsumm_y1 : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ =>
        χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) :=
      fun r => by
        have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 1 0
        have h2 : Summable (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ)) := by
          simpa using hH_summ_shift 0 0
        exact ((h1.sub h2).mul_left _).mul_left _
    have hshift_zero_b : ∀ (c : ℝ),
        ∑' ab : ℤ × ℤ, (H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + c) (ab.2 : ℝ)) = 0 := by
      intro c
      have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1)) := by
        simpa using hH_summ_shift c 1
      have h2 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) (ab.2 : ℝ)) := by
        simpa using hH_summ_shift c 0
      rw [h1.tsum_sub h2]
      let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))
      have heq : ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + c) ((ab.2 : ℝ) + 1) =
          ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + c) (ab.2 : ℝ) := by
        have := e.tsum_eq (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + c) (ab.2 : ℝ))
        simpa [e, Int.cast_add, Int.cast_one] using this
      rw [heq, sub_self]
    have hshift_zero_a :
        ∑' ab : ℤ × ℤ, (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)) = 0 := by
      have h1 : Summable (fun ab : ℤ × ℤ => H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ)) := by
        simpa using hH_summ_shift 1 0
      have h2 : Summable (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ)) := by
        simpa using hH_summ_shift 0 0
      rw [h1.tsum_sub h2]
      let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)
      have heq : ∑' ab : ℤ × ℤ, H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) =
          ∑' ab : ℤ × ℤ, H s (ab.1 : ℝ) (ab.2 : ℝ) := by
        have := e.tsum_eq (fun ab : ℤ × ℤ => H s (ab.1 : ℝ) (ab.2 : ℝ))
        simpa [e, Int.cast_add, Int.cast_one] using this
      rw [heq, sub_self]
    have hRterm_simp : ∀ ab : ℤ × ℤ,
        Rterm ab s =
          (∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) -
          (∑ r : QMod d, χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
            H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) -
          (∑ r : QMod d, χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) -
            H s (ab.1 : ℝ) (ab.2 : ℝ)))) := by
      intro ab
      dsimp only [Rterm]
      have hsum0 : ∑ r : QMod d, χ r * H s (ab.1 : ℝ) (ab.2 : ℝ) = 0 := by
        rw [← Finset.sum_mul, sum_qChar_apply_eq_zero_of_ne_one hχ, zero_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hrew : ∑ r : QMod d, (χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
            χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) -
            χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) =
          (∑ r : QMod d, (χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) -
            χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
              H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) -
            χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) -
              H s (ab.1 : ℝ) (ab.2 : ℝ))))) -
            ∑ r : QMod d, χ r * H s (ab.1 : ℝ) (ab.2 : ℝ) := by rw [hsum0, sub_zero]
      rw [hrew, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hRterm_simp]
    have hS1 : Summable (fun ab : ℤ × ℤ =>
        ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r)) :=
      summable_sum fun r _ => hsumm_r r
    have hS2 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d,
        χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ)))) :=
      summable_sum fun r _ => hsumm_x1 r
    have hS3 : Summable (fun ab : ℤ × ℤ => ∑ r : QMod d,
        χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ)))) :=
      summable_sum fun r _ => hsumm_y1 r
    rw [(hS1.sub hS2).tsum_sub hS3, hS1.tsum_sub hS2]
    have hz2 : ∑' ab : ℤ × ℤ, ∑ r : QMod d,
        χ r * ((α₂ r : ℂ) * (H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + 1) -
          H s ((ab.1 : ℝ) + α₁ r) (ab.2 : ℝ))) = 0 := by
      rw [Summable.tsum_finsetSum fun r _ => hsumm_x1 r]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [tsum_mul_left, tsum_mul_left, hshift_zero_b (α₁ r), mul_zero, mul_zero]
    have hz3 : ∑' ab : ℤ × ℤ, ∑ r : QMod d,
        χ r * ((α₁ r : ℂ) * (H s ((ab.1 : ℝ) + 1) (ab.2 : ℝ) - H s (ab.1 : ℝ) (ab.2 : ℝ))) = 0 := by
      rw [Summable.tsum_finsetSum fun r _ => hsumm_y1 r]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [tsum_mul_left, tsum_mul_left, hshift_zero_a, mul_zero, mul_zero]
    rw [hz2, hz3, sub_zero, sub_zero]
  let Fz : ZS3 → ℂ := fun z => qCharEval χ z * qKernel s (emb1 z) (sg * emb2 z)
  have hFz_eq : ∀ (ab : ℤ × ℤ) (r : QMod d),
      χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) = Fz (d * ⟨ab.1, ab.2⟩ + rep r) := by
    intro ab r
    dsimp only [Fz]
    rw [hH_lattice s ab.1 ab.2 r]
    congr 1
    unfold qCharEval
    have hmk : qModMk d (d * ⟨ab.1, ab.2⟩ + rep r) = r := by
      rw [map_add, map_mul, (qModMk_eq_zero_iff).mpr (dvd_refl d), zero_mul, zero_add, hrep r]
    rw [hmk]
  have hbij_surj : Function.Surjective
      (fun p : (ℤ × ℤ) × QMod d => d * (⟨p.1.1, p.1.2⟩ : ZS3) + rep p.2) := by
    intro z
    let r := qModMk d z
    have hdvd : d ∣ z - rep r := qModMk_eq_iff.mp (hrep r).symm
    rcases hdvd with ⟨w, hw⟩
    refine ⟨((w.re, w.im), r), ?_⟩
    dsimp only
    have hw' : (⟨w.re, w.im⟩ : ZS3) = w := rfl
    rw [hw']; linear_combination -hw
  have hbij_inj : Function.Injective
      (fun p : (ℤ × ℤ) × QMod d => d * (⟨p.1.1, p.1.2⟩ : ZS3) + rep p.2) := by
    intro p1 p2 heq
    dsimp only at heq
    have hr : p1.2 = p2.2 := by
      have h1 := congrArg (qModMk d) heq
      simp only [map_add, map_mul, (qModMk_eq_zero_iff).mpr (dvd_refl d), zero_mul, zero_add,
        hrep] at h1
      exact h1
    have hw : (⟨p1.1.1, p1.1.2⟩ : ZS3) = ⟨p2.1.1, p2.1.2⟩ := by
      rw [hr] at heq
      exact mul_left_cancel₀ hd (add_right_cancel heq)
    exact Prod.ext (Prod.ext (congrArg Zsqrtd.re hw) (congrArg Zsqrtd.im hw)) hr
  let eQ : (ℤ × ℤ) × QMod d ≃ ZS3 := Equiv.ofBijective _ ⟨hbij_inj, hbij_surj⟩
  have hsumm_r_norm : ∀ r : QMod d, Summable (fun ab : ℤ × ℤ => ‖Fz (eQ (ab, r))‖) := fun r => by
    have h1 := ((hH_summ_shift (α₁ r) (α₂ r)).mul_left (χ r)).norm
    refine h1.congr fun ab => ?_
    dsimp only [eQ, Equiv.ofBijective_apply]
    rw [hFz_eq ab r]
    rfl
  have hsumm_prod_norm : Summable (fun p : (ℤ × ℤ) × QMod d => ‖Fz (eQ p)‖) := by
    have hcomm : Summable
        (fun p : QMod d × (ℤ × ℤ) => ‖Fz (eQ (Equiv.prodComm (QMod d) (ℤ × ℤ) p))‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun r => hsumm_r_norm r, (hasSum_fintype _).summable⟩
    exact ((Equiv.prodComm (QMod d) (ℤ × ℤ)).summable_iff (f := fun p => ‖Fz (eQ p)‖)).mp hcomm
  have hsumm_prod : Summable (fun p : (ℤ × ℤ) × QMod d => Fz (eQ p)) :=
    Summable.of_norm hsumm_prod_norm
  have hFz_summ : Summable Fz := (eQ.summable_iff).mp hsumm_prod
  refine ⟨hFz_summ, ?_⟩
  change ∑' ab : ℤ × ℤ, Rterm ab s = ∑' z : ZS3, Fz z
  rw [htele]
  have hcongr : ∑' ab : ℤ × ℤ, ∑ r : QMod d, χ r * H s ((ab.1 : ℝ) + α₁ r) ((ab.2 : ℝ) + α₂ r) =
      ∑' ab : ℤ × ℤ, ∑' r : QMod d, Fz (eQ (ab, r)) := by
    refine tsum_congr fun ab => ?_
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [eQ, Equiv.ofBijective_apply]
    exact hFz_eq ab r
  rw [hcongr, ← hsumm_prod.tsum_prod, eQ.tsum_eq Fz]

set_option maxHeartbeats 800000 in

theorem exists_qLFunction_analytic_pos_re {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ eta = 1) (a : Bool) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → Lext s = qLFunction χ a 0 s := by
  obtain ⟨Ap, hAp_diff, hAp⟩ := kernel_lattice_sum_analytic hd hχ 1 (Or.inl rfl)
  obtain ⟨Am, hAm_diff, hAm⟩ := kernel_lattice_sum_analytic hd hχ (-1) (Or.inr rfl)
  let τ : ℂ := if a = true then -1 else 1
  let Lext : ℂ → ℂ := fun s => 1 + Ap s + τ * Am s
  have hLext_diff : DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} :=
    ((differentiableOn_const (1 : ℂ)).add hAp_diff).add ((differentiableOn_const τ).mul hAm_diff)

  have hLext_eq_gt1 : ∀ s : ℂ, 1 < s.re → Lext s = qLFunction χ a 0 s := by
    intro s hs
    rw [qLFunction_eq_LSeries hd χ a 0 hs]
    obtain ⟨hsummP, hApeq⟩ := hAp s hs
    obtain ⟨hsummM, hAmeq⟩ := hAm s hs
    let Fz : ZS3 → ℂ := fun z =>
      qCharEval χ z * qKernel s (emb1 z) (1 * emb2 z) +
        τ * (qCharEval χ z * qKernel s (emb1 z) (-1 * emb2 z))
    have hFz_summ : Summable Fz := hsummP.add (hsummM.mul_left τ)
    have hLext_Fz : Lext s = 1 + ∑' z : ZS3, Fz z := by
      dsimp only [Lext, Fz]
      rw [hsummP.tsum_add (hsummM.mul_left τ), tsum_mul_left, ← hApeq, ← hAmeq]
      ring
    have hFz_not : ∀ z : ZS3, ¬ 0 < emb1 z → Fz z = 0 := by
      intro z hn
      dsimp only [Fz]
      rw [qKernel_of_not_pos (fun h => hn h.1), qKernel_of_not_pos (fun h => hn h.1)]
      ring
    have hFz_pos : ∀ z : ZS3, 0 < emb1 z → Fz z =
        ((qStep ((qnorm z : ℝ) - 1) * qEta (theta z) : ℝ) : ℂ) *
          (qCharEval χ z * sgnPow a z) * (qnorm z : ℂ) ^ (-s) := by
      intro z h1
      have hz : z ≠ 0 := by
        rintro rfl
        rw [emb1_zero] at h1
        exact lt_irrefl _ h1
      have hth := theta_of_emb1_pos h1
      have hqn := qnorm_eq_abs_emb z
      rw [abs_of_pos h1] at hqn
      rcases lt_or_gt_of_ne (emb2_ne_zero hz) with h2 | h2
      · have hk1 : qKernel s (emb1 z) (emb2 z) = 0 :=
          qKernel_of_not_pos fun h => absurd h.2 (not_lt.mpr h2.le)
        have hsgn : sgnPow a z = τ := by
          have hn : sgnN z = -1 :=
            (sgnN_eq_neg_one_iff z).mpr ((norm_neg_iff_emb2_neg h1).mpr h2)
          cases a
          · simp [τ]
          · simp [τ, hn]
        rw [abs_of_neg h2] at hqn hth
        dsimp only [Fz]
        rw [one_mul, neg_one_mul, hk1, qKernel_of_pos h1 (neg_pos.mpr h2), ← hqn, ← hth, hsgn,
          Complex.ofReal_natCast]
        ring
      · have hk2 : qKernel s (emb1 z) (-emb2 z) = 0 :=
          qKernel_of_not_pos fun h => absurd h.2 (not_lt.mpr (by linarith only [h2]))
        have hsgn : sgnPow a z = 1 := sgnPow_of_isTP a ((isTP_iff_emb z).mpr ⟨h1, h2⟩)
        rw [abs_of_pos h2] at hqn hth
        dsimp only [Fz]
        rw [one_mul, neg_one_mul, hk2, qKernel_of_pos h1 h2, ← hqn, ← hth, hsgn,
          Complex.ofReal_natCast]
        ring
    have hFz_eval : ∀ (y : ZS3) (_hy : IsRep y) (k : ℤ),
        Fz (etaZpow k * y) =
          ((qStep ((qnorm y : ℝ) - 1) * qEta (theta y + (k : ℝ)) : ℝ) : ℂ) *
            psiChar χ a 0 y * (qnorm y : ℂ) ^ (-s) := by
      intro y hy k
      have h1 : 0 < emb1 (etaZpow k * y) := by
        rw [emb1_mul, emb1_etaZpow]
        exact mul_pos (zpow_pos etaR_pos k) hy.emb1_pos
      have hek : qCharEval χ (etaZpow k) = 1 := by
        have hpos : 0 < emb1 (etaZpow k) := by
          rw [emb1_etaZpow]; exact zpow_pos etaR_pos k
        have h2 := psiChar_etaZpow hd χ false 0 k
        rw [psiChar_zero_of_eta_one hd heps false hpos, sgnPow_false, mul_one] at h2
        exact h2
      rw [hFz_pos _ h1, qnorm_etaZpow_mul, theta_etaZpow_mul k hy.ne_zero, qCharEval_mul, hek,
        one_mul, sgnPow_mul, sgnPow_of_isTP a (isTP_etaZpow k), one_mul,
        psiChar_zero_of_eta_one hd heps a hy.emb1_pos, add_comm (k : ℝ) (theta y)]
    have hunit_back : ∀ (k : ℤ) (z : ZS3), z = etaZpow (-k) * (etaZpow k * z) := by
      intro k z
      rw [← mul_assoc, etaZpow_neg_mul, one_mul]
    have hFz_tsum_eq : 1 + ∑' z : ZS3, Fz z = LSeries (qDirCoeff χ a 0) s := by
      have hsig : Summable (fun p : Σ n : ℕ, {z : ZS3 // qnorm z = n} => Fz p.2.1) :=
        (Equiv.sigmaFiberEquiv qnorm).summable_iff.mpr hFz_summ
      rw [← (Equiv.sigmaFiberEquiv qnorm).tsum_eq Fz]
      change 1 + ∑' p : Σ n : ℕ, {z : ZS3 // qnorm z = n}, Fz p.2.1 = _
      rw [hsig.tsum_sigma' (fun _ => hsig.comp_injective sigma_mk_injective)]
      have hfiber : ∀ n : ℕ, ∑' z : {z : ZS3 // qnorm z = n}, Fz z.1 =
          if n ≤ 1 then 0 else LSeries.term (qDirCoeff χ a 0) s n := by
        intro n
        by_cases hn0 : n = 0
        · subst hn0; simp only [Nat.zero_le, ↓reduceIte]
          rw [tsum_congr (g := fun _ => (0 : ℂ)) fun ⟨z, hz⟩ => hFz_not z fun hpos => by
            have hz0 : z = 0 := (qnorm_eq_zero_iff z).mp hz
            rw [hz0, emb1_zero] at hpos
            exact lt_irrefl _ hpos, tsum_zero]
        by_cases hn1 : n = 1
        · subst hn1; simp only [le_refl, ↓reduceIte]
          rw [tsum_congr (g := fun _ => (0 : ℂ)) fun ⟨z, hz⟩ => by
            by_cases hpos : 0 < emb1 z
            · have hz0 : z ≠ 0 := fun h0 => by
                rw [h0, qnorm_zero] at hz; exact absurd hz (by norm_num)
              obtain ⟨k, hy, _⟩ := exists_unique_etaZpow_isRep hz0 hpos
              have hny : qnorm (etaZpow k * z) = 1 := by rw [qnorm_etaZpow_mul, hz]
              calc Fz z = Fz (etaZpow (-k) * (etaZpow k * z)) := congrArg Fz (hunit_back k z)
                _ = 0 := by
                  rw [hFz_eval _ hy (-k), hny, Nat.cast_one, sub_self,
                    qStep_of_le_zero le_rfl, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul]
            · exact hFz_not z hpos, tsum_zero]
        have hge2 : 2 ≤ n := by omega
        have hn_not : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hn_not]
        let Kset : Finset ℤ := {-1, 0, 1}
        let img : Finset ZS3 := (qRepNormSet n ×ˢ Kset).image (fun p => etaZpow p.2 * p.1)
        have hsupp : ∀ z : {z : ZS3 // qnorm z = n}, z.1 ∉ img → Fz z.1 = 0 := by
          intro ⟨z, hz⟩ hnot
          by_cases hpos : 0 < emb1 z
          · have hz0 : z ≠ 0 := fun h0 => by
              rw [h0, qnorm_zero] at hz; exact hn0 hz.symm
            obtain ⟨k0, hy, _⟩ := exists_unique_etaZpow_isRep hz0 hpos
            set y := etaZpow k0 * z
            set k := -k0
            have hzeq : z = etaZpow k * y := hunit_back k0 z
            have hny : qnorm y = n := by
              dsimp [y]; rw [qnorm_etaZpow_mul, hz]
            have hk_not : k ∉ Kset := fun hk => hnot (Finset.mem_image.mpr
              ⟨(y, k), Finset.mem_product.mpr ⟨mem_qRepNormSet.mpr ⟨hy, hny⟩, hk⟩, hzeq.symm⟩)
            have hk_out : k ≤ -2 ∨ 2 ≤ k := by
              dsimp [Kset] at hk_not
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
              omega
            obtain ⟨ht0, ht1⟩ := (isRep_iff_theta.mp hy).2
            have heta0 : qEta (theta y + (k : ℝ)) = 0 := by
              rcases hk_out with hk1 | hk2
              · have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast hk1
                exact qEta_eq_zero_of_le (by linarith only [ht1, hkR])
              · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                exact qEta_eq_zero_of_ge (by linarith only [ht0, hkR])
            calc Fz z = Fz (etaZpow k * y) := congrArg Fz hzeq
              _ = 0 := by
                rw [hFz_eval y hy k, heta0, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
          · exact hFz_not z hpos
        let S : Finset {z : ZS3 // qnorm z = n} :=
          (qRepNormSet n ×ˢ Kset).attach.image fun p =>
            ⟨etaZpow p.1.2 * p.1.1, by
              have h1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p.2).1).2
              rw [qnorm_etaZpow_mul, h1]⟩
        rw [tsum_eq_sum (s := S) fun z hz => hsupp z fun himg => hz (by
          rcases Finset.mem_image.mp himg with ⟨p, hp, hpz⟩
          exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext hpz⟩)]
        have hinj : ∀ (p1 p2 : {p // p ∈ qRepNormSet n ×ˢ Kset}),
            (⟨etaZpow p1.1.2 * p1.1.1, by
              have h1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p1.2).1).2
              rw [qnorm_etaZpow_mul, h1]⟩ : {z : ZS3 // qnorm z = n}) =
            ⟨etaZpow p2.1.2 * p2.1.1, by
              have h1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p2.2).1).2
              rw [qnorm_etaZpow_mul, h1]⟩ → p1 = p2 := by
          intro p1 p2 heq
          have hv : etaZpow p1.1.2 * p1.1.1 = etaZpow p2.1.2 * p2.1.1 := congrArg Subtype.val heq
          have hy1 := (mem_qRepNormSet.mp (Finset.mem_product.mp p1.2).1).1
          have hy2 := (mem_qRepNormSet.mp (Finset.mem_product.mp p2.2).1).1
          have hne : etaZpow p1.1.2 * p1.1.1 ≠ 0 :=
            mul_ne_zero (isTP_etaZpow p1.1.2).ne_zero hy1.ne_zero
          have hpos : 0 < emb1 (etaZpow p1.1.2 * p1.1.1) := by
            rw [emb1_mul, emb1_etaZpow]
            exact mul_pos (zpow_pos etaR_pos _) hy1.emb1_pos
          obtain ⟨k0, _, huniq⟩ := exists_unique_etaZpow_isRep hne hpos
          have heq1 : etaZpow (-p1.1.2) * (etaZpow p1.1.2 * p1.1.1) = p1.1.1 :=
            (hunit_back p1.1.2 p1.1.1).symm
          have heq2 : etaZpow (-p2.1.2) * (etaZpow p1.1.2 * p1.1.1) = p2.1.1 := by
            rw [hv]; exact (hunit_back p2.1.2 p2.1.1).symm
          have hk1 : -p1.1.2 = k0 := huniq (-p1.1.2) (by dsimp only; rw [heq1]; exact hy1)
          have hk2 : -p2.1.2 = k0 := huniq (-p2.1.2) (by dsimp only; rw [heq2]; exact hy2)
          have hkeq : p1.1.2 = p2.1.2 := by omega
          rw [hkeq] at hv
          have hyeq : p1.1.1 = p2.1.1 := mul_left_cancel₀ (isTP_etaZpow p2.1.2).ne_zero hv
          exact Subtype.ext (Prod.ext hyeq hkeq)
        dsimp only [S]
        rw [Finset.sum_image (fun a _ b _ h => hinj a b h),
          Finset.sum_attach (qRepNormSet n ×ˢ Kset) (fun p => Fz (etaZpow p.2 * p.1)),
          Finset.sum_product]
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
        unfold qDirCoeff
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases mem_qRepNormSet.mp hy with ⟨hy_rep, hyn⟩
        have hstep1 : qStep ((qnorm y : ℝ) - 1) = 1 := by
          have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge2
          exact qStep_of_one_le (by rw [hyn]; linarith only [h2r])
        have hrew : ∀ k ∈ Kset, Fz (etaZpow k * y) =
            ((qEta (theta y + (k : ℝ)) : ℝ) : ℂ) * (psiChar χ a 0 y * (n : ℂ) ^ (-s)) :=
          fun k _ => by
            rw [hFz_eval y hy_rep k, hstep1, one_mul, hyn]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Complex.ofReal_sum]
        have hKval : ∑ k ∈ Kset, qEta (theta y + (k : ℝ)) = 1 := by
          dsimp [Kset]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          obtain ⟨ht0, ht1⟩ := (isRep_iff_theta.mp hy_rep).2
          have h3 := qEta_sum_three ht0 ht1
          convert h3 using 1; push_cast; ring
        rw [hKval, Complex.ofReal_one, one_mul]
      simp_rw [hfiber]
      have hterm_summ : Summable (LSeries.term (qDirCoeff χ a 0) s) :=
        LSeriesSummable_qDirCoeff hd χ a 0 hs
      rw [LSeries, ← Summable.sum_add_tsum_nat_add 2 hterm_summ]
      have hhead2 : ∑ i ∈ Finset.range 2, LSeries.term (qDirCoeff χ a 0) s i = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [LSeries.term, qDirCoeff_one]
      rw [hhead2]
      refine congrArg ((1 : ℂ) + ·) ?_
      have hsumm_if : Summable
          (fun n : ℕ => if n ≤ 1 then (0 : ℂ) else LSeries.term (qDirCoeff χ a 0) s n) :=
        hterm_summ.congr_cofinite (Filter.eventually_cofinite.mpr
          ((Set.finite_le_nat 1).subset fun n hn => by
            by_contra hgt
            have hgt' : ¬ n ≤ 1 := hgt
            exact hn (by simp [hgt'])))
      rw [← Summable.sum_add_tsum_nat_add 2 hsumm_if]
      have h02 : ∑ i ∈ Finset.range 2,
          (if i ≤ 1 then (0 : ℂ) else LSeries.term (qDirCoeff χ a 0) s i) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      rw [h02, zero_add]
      refine tsum_congr fun k => ?_
      have hnot : ¬ k + 2 ≤ 1 := by omega
      simp [hnot]
    rw [hLext_Fz, hFz_tsum_eq]

  refine ⟨Lext, hLext_diff, fun s hs => ?_⟩
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have han1 : AnalyticOnNhd ℂ Lext {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    (hLext_diff.mono fun z hz => by
      change (1 / 2 : ℝ) < z.re at hz; change 0 < z.re; linarith only [hz]).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (qLFunction χ a 0) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => qLFunction_analyticAt_half hd (Or.inl hχ) heps hz
  have hev : Lext =ᶠ[𝓝 (2 : ℂ)] qLFunction χ a 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with z hz
    exact hLext_eq_gt1 z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re}) hev hs

end

end ZS3Mitsui
end
