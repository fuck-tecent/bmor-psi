import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SymmetricAFE
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.WindowTimeIBP
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorCore
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators Topology ArithmeticFunction.Moebius

noncomputable section

/-! ### Section 1: Normalized Gaussian CDF `hbGaussCDF` and exact identity for `V0` -/

/-- Normalized Gaussian CDF `(2√π)⁻¹ ∫_{-∞}^L exp(-s²/4) ds`. -/
def hbGaussCDF (L : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * ∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)

private lemma integrable_exp_neg_sq_div_four_mt :
    Integrable (fun s : ℝ => Real.exp (-s ^ 2 / 4)) volume := by
  have h : Integrable (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have heq : (fun s : ℝ => Real.exp (-(1 / 4 : ℝ) * s ^ 2)) = fun s => Real.exp (-s ^ 2 / 4) := by
    funext s; congr 1; ring
  rwa [heq] at h

private lemma integral_exp_neg_sq_div_four_mt :
    ∫ s : ℝ, Real.exp (-s ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have heq : (fun s : ℝ => Real.exp (-s ^ 2 / 4)) = fun s => Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
    ext s; congr 1; ring
  rw [heq, integral_gaussian (1 / 4 : ℝ), show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

lemma hbGaussCDF_bounds (L : ℝ) : 0 ≤ hbGaussCDF L ∧ hbGaussCDF L ≤ 1 := by
  unfold hbGaussCDF
  have hpos : 0 < 2 * Real.sqrt Real.pi := by positivity
  constructor
  · exact mul_nonneg (by positivity)
      (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le)
  · have hle : (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)) ≤ ∫ s : ℝ, Real.exp (-s ^ 2 / 4) :=
      MeasureTheory.setIntegral_le_integral integrable_exp_neg_sq_div_four_mt
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [integral_exp_neg_sq_div_four_mt] at hle
    calc (1 / (2 * Real.sqrt Real.pi)) * (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4))
        ≤ (1 / (2 * Real.sqrt Real.pi)) * (2 * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

lemma hasDerivAt_hbGaussCDF (L : ℝ) :
    HasDerivAt hbGaussCDF ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-L ^ 2 / 4)) L := by
  have hsplit : ∀ x : ℝ,
      (∫ s in Set.Iic x, Real.exp (-s ^ 2 / 4)) =
        (∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 4)) + ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4) := by
    intro x
    have hi := integrable_exp_neg_sq_div_four_mt
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx]
      have hunion : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) x := by
        ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]; constructor
        · intro h; by_cases h0 : s ≤ 0
          · exact Or.inl h0
          · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        · rintro (h | h); exact h.trans hx; exact h.2
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) x) :=
        Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1 hs2.1
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      have hunion : Set.Iic (0 : ℝ) = Set.Iic x ∪ Set.Ioc x 0 := by
        ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]; constructor
        · intro h; by_cases h0 : s ≤ x
          · exact Or.inl h0
          · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        · rintro (h | h); exact h.trans hx; exact h.2
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
        Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1 hs2.1
      have hU := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn
      rw [← hunion] at hU
      linarith
  have heq : hbGaussCDF = fun x =>
      (1 / (2 * Real.sqrt Real.pi)) *
        ((∫ s in Set.Iic (0 : ℝ), Real.exp (-s ^ 2 / 4)) + ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4)) := by
    ext x; unfold hbGaussCDF; rw [hsplit x]
  rw [heq]
  have hcont : Continuous (fun s : ℝ => Real.exp (-s ^ 2 / 4)) := by fun_prop
  have hd : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 4)) (Real.exp (-L ^ 2 / 4)) L :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 L)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact (hd.const_add _).const_mul _

lemma hbGaussCDF_mono : Monotone hbGaussCDF := by
  refine monotone_of_deriv_nonneg (fun L => (hasDerivAt_hbGaussCDF L).differentiableAt) fun L => ?_
  rw [(hasDerivAt_hbGaussCDF L).deriv]
  positivity

lemma hbGaussCDF_lipschitz (L₁ L₂ : ℝ) : |hbGaussCDF L₁ - hbGaussCDF L₂| ≤ |L₁ - L₂| := by
  have hbound : ∀ x : ℝ, ‖deriv hbGaussCDF x‖ ≤ 1 := by
    intro x
    rw [(hasDerivAt_hbGaussCDF x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-x ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hpi : 1 ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith [Real.two_le_pi]
    have hden : 1 ≤ 2 * Real.sqrt Real.pi := by linarith
    calc (1 / (2 * Real.sqrt Real.pi)) * Real.exp (-x ^ 2 / 4)
        ≤ (1 / (2 * Real.sqrt Real.pi)) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 1 := by rw [mul_one, div_le_one (by positivity)]; exact hden
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hasDerivAt_hbGaussCDF x).differentiableAt) (fun x _ => hbound x)
    convex_univ (Set.mem_univ L₂) (Set.mem_univ L₁)
  simpa only [Real.norm_eq_abs, one_mul] using hlip

lemma hbGaussCDF_le_exp_of_nonpos {L : ℝ} (hL : L ≤ 0) :
    hbGaussCDF L ≤ Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := by
  unfold hbGaussCDF
  have hdom : Integrable (fun s : ℝ => Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8)) volume := by
    have h0 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (Real.exp (-L ^ 2 / 8))
    have heq : (fun s : ℝ => Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * s ^ 2)) =
        fun s => Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) := by
      funext s; congr 2; ring
    rwa [heq] at h0
  have hpt : ∀ s ∈ Set.Iic L, Real.exp (-s ^ 2 / 4) ≤ Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) := by
    intro s hs
    rw [← Real.exp_add, Real.exp_le_exp]
    have hs2 : L ^ 2 ≤ s ^ 2 := by nlinarith [show s ≤ L from hs, hL]
    linarith
  have hle1 : (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4)) ≤
      ∫ s in Set.Iic L, Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) :=
    MeasureTheory.setIntegral_mono_on integrable_exp_neg_sq_div_four_mt.integrableOn
      hdom.integrableOn measurableSet_Iic hpt
  have hle2 : (∫ s in Set.Iic L, Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8)) ≤
      Real.exp (-L ^ 2 / 8) * (2 * Real.sqrt 2 * Real.sqrt Real.pi) := by
    have hfull := MeasureTheory.setIntegral_le_integral (s := Set.Iic L) hdom
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have heval : ∫ s : ℝ, Real.exp (-L ^ 2 / 8) * Real.exp (-s ^ 2 / 8) =
        Real.exp (-L ^ 2 / 8) * (2 * Real.sqrt 2 * Real.sqrt Real.pi) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have heq : (fun s : ℝ => Real.exp (-s ^ 2 / 8)) = fun s => Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
        ext s; congr 1; ring
      rw [heq, integral_gaussian (1 / 8 : ℝ), show Real.pi / (1 / 8 : ℝ) = (4 * 2) * Real.pi by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 * 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact hfull.trans_eq heval
  have hpos : 0 < 2 * Real.sqrt Real.pi := by positivity
  calc (1 / (2 * Real.sqrt Real.pi)) * (∫ s in Set.Iic L, Real.exp (-s ^ 2 / 4))
      ≤ (1 / (2 * Real.sqrt Real.pi)) * (Real.exp (-L ^ 2 / 8) * (2 * Real.sqrt 2 * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
    _ = Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := by field_simp [hpos.ne']

/-- Exact closed form `V0 1 t x = hbGaussCDF (log (t² / (4 π² x)))` for all `t > 0, x > 0`. -/
theorem V0_one_eq_hbGaussCDF {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    V0 1 t x = (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x))) : ℂ) := by
  let f : ℝ → ℂ := fun L =>
    (1 / ((2 * Real.pi : ℝ) : ℂ)) *
      ∫ v : ℝ,
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (v : ℂ) * Complex.I)
  have hV0_eq : V0 1 t x = f (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x))) := by
    unfold V0 f
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
    let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
    have h1 : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * ((x : ℂ) ^ (-w)) =
        Complex.exp (w * ((Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x)) : ℝ) : ℂ)) := by
      have htC : ((t / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      rw [Complex.cpow_def_of_ne_zero htC, Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add,
        ← Complex.ofReal_log (by positivity : 0 ≤ t / (2 * Real.pi)), ← Complex.ofReal_log hx.le]
      congr 1
      have hlog : Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x)) = 2 * Real.log (t / (2 * Real.pi)) - Real.log x := by
        have hrew : t ^ 2 / (4 * Real.pi ^ 2 * x) = (t / (2 * Real.pi)) ^ 2 / x := by field_simp; ring
        rw [hrew, Real.log_div (by positivity) hx.ne', Real.log_pow]
        push_cast; ring
      rw [hlog]; push_cast; ring
    change ((((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2) * ((x : ℂ) ^ (-w))) / w =
      Complex.exp (w * ((Real.log (t ^ 2 / (4 * Real.pi ^ 2 * x)) : ℝ) : ℂ) + w ^ 2) / w
    rw [mul_right_comm, h1, ← Complex.exp_add]
  have hf_deriv : ∀ L : ℝ, HasDerivAt f (((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-L ^ 2 / 4) : ℝ) : ℂ) L := by
    intro L
    let K : ℝ → ℝ → ℂ := fun y v =>
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        ((1 : ℂ) + (v : ℂ) * Complex.I)
    let K' : ℝ → ℝ → ℂ := fun y v =>
      Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)
    have hw_ne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
      have := congrArg Complex.re h; simp at this
    have hK_meas : ∀ᶠ y in 𝓝 L, AEStronglyMeasurable (K y) volume := Eventually.of_forall fun y => by
      have hc : Continuous (K y) := by
        dsimp [K]
        refine (Complex.continuous_exp.comp ?_).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hw_ne
        exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).add
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
      exact hc.aestronglyMeasurable
    have hK'_meas : AEStronglyMeasurable (K' L) volume := by
      have hc : Continuous (K' L) := by
        dsimp [K']
        refine Complex.continuous_exp.comp ?_
        exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).add
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
      exact hc.aestronglyMeasurable
    have hbound_int : Integrable (fun v : ℝ => Real.exp (|L| + 2) * Real.exp (-v ^ 2)) volume := by
      have h0 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp (|L| + 2))
      have heq : (fun v : ℝ => Real.exp (|L| + 2) * Real.exp (-(1 : ℝ) * v ^ 2)) =
          fun v => Real.exp (|L| + 2) * Real.exp (-v ^ 2) := by
        funext v; congr 2; ring
      rwa [heq] at h0
    have hK_int : Integrable (K L) volume := by
      refine hbound_int.mono' (hK_meas.self_of_nhds) (Eventually.of_forall fun v => ?_)
      dsimp [K]
      rw [norm_div, Complex.norm_exp]
      have hre : (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
          L + 1 - v ^ 2 := by simp [pow_two]; ring
      have hw : (1 : ℝ) ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * Complex.I)
      rw [hre]
      calc Real.exp (L + 1 - v ^ 2) / ‖(1 : ℂ) + (v : ℂ) * Complex.I‖
          ≤ Real.exp (L + 1 - v ^ 2) := div_le_self (Real.exp_pos _).le hw
        _ = Real.exp (L + 1) * Real.exp (-v ^ 2) := by rw [← Real.exp_add]; congr 1
        _ ≤ Real.exp (|L| + 2) * Real.exp (-v ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [le_abs_self L])) (Real.exp_pos _).le
    have hK'_bd : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball L 1, ‖K' y v‖ ≤ Real.exp (|L| + 2) * Real.exp (-v ^ 2) := by
      filter_upwards with v y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      dsimp [K']
      rw [Complex.norm_exp]
      have hre : (((1 : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
          y + 1 - v ^ 2 := by simp [pow_two]; ring
      rw [hre, show y + 1 - v ^ 2 = (y + 1) + (-v ^ 2) by ring, Real.exp_add]
      have hy_le : y ≤ |L| + 1 := by linarith [(abs_lt.mp hy).2, le_abs_self L]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    have hK_diff : ∀ᵐ v ∂volume, ∀ y ∈ Metric.ball L 1, HasDerivAt (fun u => K u v) (K' y v) y := by
      filter_upwards with v y _
      let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
      have h1 : HasDerivAt (fun u : ℝ => w * (u : ℂ) + w ^ 2) w y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul w).add_const (w ^ 2)
      have h2 := h1.cexp.div_const w
      exact h2.congr_deriv (mul_div_cancel_right₀ _ (hw_ne v))
    obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds L zero_lt_one) hK_meas hK_int hK'_meas hK'_bd hbound_int hK_diff
    have heval_int : ∫ v : ℝ, K' L v = (Real.sqrt Real.pi : ℂ) * Complex.exp (((-L ^ 2 / 4 : ℝ) : ℂ)) := by
      have hrew : (fun v : ℝ => K' L v) =
          fun v : ℝ => Complex.exp ((-1 : ℂ) * (v : ℂ) ^ 2 + (((L + 2 : ℝ) : ℂ) * Complex.I) * (v : ℂ) + ((L + 1 : ℝ) : ℂ)) := by
        ext v; dsimp [K']; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [hrew, integral_cexp_quadratic (by simp : (-1 : ℂ).re < 0)]
      have hsq : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        rw [neg_neg, div_one, Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow Real.pi_pos.le]
      rw [hsq]
      congr 2
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hd_all := hd_int.const_mul (1 / ((2 * Real.pi : ℝ) : ℂ))
    rw [heval_int] at hd_all
    refine hd_all.congr_deriv ?_
    have hsq_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi_eq : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [← Complex.ofReal_exp]; push_cast; rw [hpi_eq]
    field_simp [hsq_ne]
  have hdiff_const : ∀ L : ℝ, f L - (hbGaussCDF L : ℂ) = f 0 - (hbGaussCDF 0 : ℂ) := by
    have hzero : ∀ L : ℝ, deriv (fun y : ℝ => f y - (hbGaussCDF y : ℂ)) L = 0 := by
      intro L
      have hd1 := hf_deriv L
      have hd2 := (hasDerivAt_hbGaussCDF L).ofReal_comp
      simpa using (hd1.fun_sub hd2).deriv
    intro L
    exact is_const_of_deriv_eq_zero (fun y => ((hf_deriv y).fun_sub (hasDerivAt_hbGaussCDF y).ofReal_comp).differentiableAt)
      hzero L 0
  have htend_f : Tendsto f atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2)
    have hI0_int : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) volume := by
      have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      have heq : (fun v : ℝ => Real.exp (-(1 : ℝ) * v ^ 2)) = fun v => Real.exp (-v ^ 2) := by
        funext v; congr 1; ring
      rwa [heq] at h0
    have hf_le : ∀ L : ℝ, ‖f L‖ ≤ (Real.exp 1 * I0 / (2 * Real.pi)) * Real.exp L := by
      intro L
      dsimp [f]
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h1 : ‖∫ v : ℝ, Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) +
            ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          Real.exp (L + 1) * I0 := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        calc ∫ v : ℝ, ‖_‖
            ≤ ∫ v : ℝ, Real.exp (L + 1) * Real.exp (-v ^ 2) := by
              refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hI0_int.const_mul _) (Eventually.of_forall fun v => ?_)
              dsimp only
              rw [norm_div, Complex.norm_exp]
              have hre : (((1 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ) + ((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
                  L + 1 - v ^ 2 := by simp [pow_two]; ring
              have hw : (1 : ℝ) ≤ ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ := by
                simpa using Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * Complex.I)
              rw [hre]
              calc Real.exp (L + 1 - v ^ 2) / ‖(1 : ℂ) + (v : ℂ) * Complex.I‖
                  ≤ Real.exp (L + 1 - v ^ 2) := div_le_self (Real.exp_pos _).le hw
                _ = Real.exp (L + 1) * Real.exp (-v ^ 2) := by rw [← Real.exp_add]; congr 1
          _ = Real.exp (L + 1) * I0 := MeasureTheory.integral_const_mul _ _
      calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, _‖
          ≤ (1 / (2 * Real.pi)) * (Real.exp (L + 1) * I0) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.exp 1 * I0 / (2 * Real.pi)) * Real.exp L := by rw [Real.exp_add]; ring
    let K : ℝ := Real.exp 1 * I0 / (2 * Real.pi) + 1
    have hK : 0 < K := by
      have : 0 ≤ I0 := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp [K]; positivity
    refine ⟨Real.log (ε / (2 * K)), fun L hL => ?_⟩
    rw [dist_zero_right]
    have hexp_le : Real.exp L ≤ ε / (2 * K) := by
      calc Real.exp L ≤ Real.exp (Real.log (ε / (2 * K))) := Real.exp_le_exp.mpr hL
        _ = ε / (2 * K) := Real.exp_log (by positivity)
    calc ‖f L‖ ≤ (Real.exp 1 * I0 / (2 * Real.pi)) * Real.exp L := hf_le L
      _ ≤ K * (ε / (2 * K)) := mul_le_mul (by dsimp [K]; linarith) hexp_le (Real.exp_pos _).le hK.le
      _ = ε / 2 := by field_simp [hK.ne']
      _ < ε := by linarith
  have htend_g : Tendsto (fun L => (hbGaussCDF L : ℂ)) atBot (𝓝 0) := by
    have hR : Tendsto hbGaussCDF atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_atBot]
      let M : ℝ := max 1 (Real.sqrt (8 * Real.log (2 * Real.sqrt 2 / ε + 1)))
      refine ⟨-M, fun L hL => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbGaussCDF_bounds L).1]
      have hL0 : L ≤ 0 := by have : 1 ≤ M := le_max_left _ _; linarith
      have hLsq : 8 * Real.log (2 * Real.sqrt 2 / ε + 1) ≤ L ^ 2 := by
        have hMge : Real.sqrt (8 * Real.log (2 * Real.sqrt 2 / ε + 1)) ≤ M := le_max_right _ _
        have harg : 0 ≤ 8 * Real.log (2 * Real.sqrt 2 / ε + 1) := by
          have : 1 ≤ 2 * Real.sqrt 2 / ε + 1 := by linarith [show 0 < 2 * Real.sqrt 2 / ε by positivity]
          exact mul_nonneg (by norm_num) (Real.log_nonneg this)
        have hM2 : 8 * Real.log (2 * Real.sqrt 2 / ε + 1) ≤ M ^ 2 := by
          rw [← Real.sq_sqrt harg]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hMge 2
        have hLM : M ^ 2 ≤ L ^ 2 := by nlinarith [show 1 ≤ M from le_max_left _ _, hL]
        linarith
      calc hbGaussCDF L ≤ Real.sqrt 2 * Real.exp (-L ^ 2 / 8) := hbGaussCDF_le_exp_of_nonpos hL0
        _ ≤ Real.sqrt 2 * Real.exp (-Real.log (2 * Real.sqrt 2 / ε + 1)) := by
            gcongr; linarith
        _ = Real.sqrt 2 / (2 * Real.sqrt 2 / ε + 1) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
        _ < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have : 0 < Real.sqrt 2 := by positivity
            have hmul : ε * (2 * Real.sqrt 2 / ε + 1) = 2 * Real.sqrt 2 + ε := by field_simp [hε.ne']
            linarith
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hR
    simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
  have hconst_zero : f 0 - (hbGaussCDF 0 : ℂ) = 0 := by
    have ht := htend_f.sub htend_g
    rw [sub_self] at ht
    have hconst_tend : Tendsto (fun _ : ℝ => f 0 - (hbGaussCDF 0 : ℂ)) atBot (𝓝 (f 0 - (hbGaussCDF 0 : ℂ))) :=
      tendsto_const_nhds
    have heq_f : (fun L => f L - (hbGaussCDF L : ℂ)) = fun _ => f 0 - (hbGaussCDF 0 : ℂ) := funext hdiff_const
    rw [heq_f] at ht
    exact tendsto_nhds_unique hconst_tend ht
  have hall : ∀ L : ℝ, f L = (hbGaussCDF L : ℂ) := fun L => sub_eq_zero.mp ((hdiff_const L).trans hconst_zero)
  rw [hV0_eq, hall]

/-! ### Section 2: Ramanujan sum, `q = d * r` Dirichlet series shortcut, and Estermann coefficients -/

/-- Real-valued Ramanujan sum `c_q(h) = ∑_{d | gcd(q, h)} d * μ(q / d)` (with `0` for `q = 0`). -/
def ramanujanSumReal (q h : ℕ) : ℝ :=
  if q = 0 then 0 else
    ∑ d ∈ (Nat.gcd q h).divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)

/-- Complex-valued Ramanujan sum `c_q(h)`. -/
def ramanujanSum (q h : ℕ) : ℂ :=
  (ramanujanSumReal q h : ℂ)

lemma ramanujanSum_zero_left (h : ℕ) : ramanujanSum 0 h = 0 := by
  simp [ramanujanSum, ramanujanSumReal]

lemma ramanujanSumReal_eq_sum_divisors {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    ramanujanSumReal q h =
      ∑ d ∈ h.divisors, if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  unfold ramanujanSumReal
  simp only [hq0, ↓reduceIte]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hdq, hdh⟩, _⟩; exact ⟨⟨hdh, hh0⟩, hdq⟩
  · rintro ⟨⟨hdh, _⟩, hdq⟩; exact ⟨⟨hdq, hdh⟩, Nat.gcd_ne_zero_left hq0⟩

lemma abs_ramanujanSumReal_le {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) :
    |ramanujanSumReal q h| ≤ ∑ d ∈ h.divisors, if d ∣ q then (d : ℝ) else 0 := by
  rw [ramanujanSumReal_eq_sum_divisors hq hh]
  calc |∑ d ∈ h.divisors, if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0|
      ≤ ∑ d ∈ h.divisors, |if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ h.divisors, if d ∣ q then (d : ℝ) else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        split_ifs
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
          have hmu : |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q / d)
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        · simp

/-- Exact identity between the degenerate Kloosterman sum `S(0, B; q)` and the Ramanujan sum `c_q(|B|)`. -/
lemma kloostermanSum_zero_left_eq_ramanujanSum_natAbs (q : ℕ) [NeZero q] (B : ℤ) :
    kloostermanSum q 0 B = ramanujanSum q B.natAbs := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  have hinv_sum : kloostermanSum q 0 B =
      ∑ x : (ZMod q)ˣ, eC (((B : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) := by
    unfold kloostermanSum
    refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ fun x => ?_
    simp
  rw [hinv_sum]
  have hfilt : (∑ x : (ZMod q)ˣ, eC (((B : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ))) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod q).val) ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt _, ?_⟩
      have hu : IsUnit (((x : ZMod q).val : ℕ) : ZMod q) := by
        rw [ZMod.natCast_zmod_val]; exact x.isUnit
      exact (ZMod.isUnit_iff_coprime _ _).mp hu
    · intro x1 _ x2 _ heq; exact Units.ext ((ZMod.val_injective q) heq)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr.2
      exact ⟨hu.unit, Finset.mem_univ _, by simpa using ZMod.val_natCast_of_lt hr.1⟩
    · intro x _; rfl
  rw [hfilt]
  have hmob : ∀ r ∈ Finset.range q,
      (if Nat.Coprime r q then (1 : ℂ) else 0) =
        ∑ e ∈ (Nat.gcd r q).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) := by
    intro r _
    have hsum : (∑ e ∈ (Nat.gcd r q).divisors, (ArithmeticFunction.moebius e : ℤ)) =
        if Nat.gcd r q = 1 then 1 else 0 := by
      have hm := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd r q)
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hm
      rw [← hm, ← Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.moebius a)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := by
        have hmem := Nat.mem_divisorsAntidiagonal.mp hx
        intro hz; rw [hz, mul_zero] at hmem; exact hmem.2 hmem.1.symm
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
    simpa [Nat.Coprime] using (congrArg (fun z : ℤ => (z : ℂ)) hsum).symm
  have hexpand : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) =
      ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / e), eC (((B : ℝ) * (m : ℝ)) / ((q / e : ℕ) : ℝ)) := by
    have h1 : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) =
        ∑ r ∈ Finset.range q,
          (∑ e ∈ (Nat.gcd r q).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ)) *
            eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← hmob r hr]; split_ifs <;> simp
    rw [h1]
    have h2 : ∑ r ∈ Finset.range q,
          (∑ e ∈ (Nat.gcd r q).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ)) *
            eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) =
        ∑ r ∈ Finset.range q,
          ∑ e ∈ q.divisors,
            if e ∣ r then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
              eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨her, heq⟩, _⟩; exact ⟨⟨heq, hq0⟩, her⟩
      · rintro ⟨⟨heq, _⟩, her⟩; exact ⟨⟨her, heq⟩, Nat.gcd_ne_zero_right hq0⟩
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    refine Finset.sum_bij (fun r _ => r / e) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul he_pos).mpr (by rw [Nat.div_mul_cancel he_dvd]; exact hr.1)
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_filter] at hr1 hr2
      rw [← Nat.div_mul_cancel hr1.2, heq, Nat.div_mul_cancel hr2.2]
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨m * e, ?_, Nat.mul_div_cancel m he_pos⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_left e m⟩
      calc m * e < (q / e) * e := Nat.mul_lt_mul_of_pos_right hm he_pos
        _ = q := Nat.div_mul_cancel he_dvd
    · intro r hr
      rw [Finset.mem_filter] at hr
      congr 2
      have hqeq : ((q / e : ℕ) : ℝ) * (e : ℝ) = (q : ℝ) := by exact_mod_cast Nat.div_mul_cancel he_dvd
      have hreq : ((r / e : ℕ) : ℝ) * (e : ℝ) = (r : ℝ) := by exact_mod_cast Nat.div_mul_cancel hr.2
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      have hqeR : ((q / e : ℕ) : ℝ) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hqeq; exact hqR hqeq.symm
      field_simp [hqR, hqeR]
      rw [← hqeq, ← hreq]; ring
  rw [hexpand]
  have heval : ∀ e ∈ q.divisors,
      ∑ m ∈ Finset.range (q / e), eC (((B : ℝ) * (m : ℝ)) / ((q / e : ℕ) : ℝ)) =
        if (q / e) ∣ B.natAbs then ((q / e : ℕ) : ℂ) else 0 := by
    intro e he
    have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
    have hqe_pos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) (Nat.pos_of_mem_divisors he)
    set N : ℕ := q / e
    by_cases hdiv : N ∣ B.natAbs
    · simp only [hdiv, ↓reduceIte]
      have hN_dvd_B : (N : ℤ) ∣ B := Int.ofNat_dvd_left.mpr hdiv
      obtain ⟨k, hk⟩ := hN_dvd_B
      have hone : ∀ m ∈ Finset.range N, eC (((B : ℝ) * (m : ℝ)) / (N : ℝ)) = 1 := by
        intro m _
        have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hqe_pos.ne'
        have hBR : (B : ℝ) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
        have harg : ((B : ℝ) * (m : ℝ)) / (N : ℝ) = ((k * (m : ℤ) : ℤ) : ℝ) := by
          rw [hBR]; push_cast; field_simp [hNR]
        rw [harg, eC_int]
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · simp only [hdiv, ↓reduceIte]
      let w : ℂ := eC ((B : ℝ) / (N : ℝ))
      have hw_ne : w ≠ 1 := by
        intro hw1
        unfold w eC at hw1
        rw [Complex.exp_eq_one_iff] at hw1
        obtain ⟨k, hk⟩ := hw1
        have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hkeq : ((B : ℝ) / (N : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ hpi
          calc ((B : ℝ) / (N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * (Real.pi : ℂ) * (((B : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        have hkeqR : (B : ℝ) / (N : ℝ) = (k : ℝ) := by exact_mod_cast hkeq
        have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hqe_pos.ne'
        have hBint : B = k * (N : ℤ) := by exact_mod_cast (div_eq_iff hNR).mp hkeqR
        apply hdiv
        exact ⟨k.natAbs, by
          have := congrArg Int.natAbs hBint
          simpa [Int.natAbs_mul, mul_comm] using this⟩
      have hpow : ∀ m ∈ Finset.range N, eC (((B : ℝ) * (m : ℝ)) / (N : ℝ)) = w ^ m := by
        intro m _; unfold w eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hpow]
      have hmul := geom_sum_mul w N
      have hwN : w ^ N = 1 := by
        unfold w eC
        rw [← Complex.exp_nat_mul]
        have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hqe_pos.ne'
        have harg : (N : ℂ) * (2 * (Real.pi : ℂ) * (((B : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
            (B : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hNC]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I B
      rw [hwN, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw_ne)
  have hsum1 : ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / e), eC (((B : ℝ) * (m : ℝ)) / ((q / e : ℕ) : ℝ)) =
      ∑ e ∈ q.divisors.filter (fun e => (q / e) ∣ B.natAbs),
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((q / e : ℕ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [heval e he]; split_ifs <;> simp
  rw [hsum1]
  unfold ramanujanSum ramanujanSumReal
  simp only [hq0, ↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  refine Finset.sum_bij (fun e _ => q / e) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_gcd (Nat.div_dvd_of_dvd he.1.1) he.2, Nat.gcd_ne_zero_left hq0⟩
  · intro e1 he1 e2 he2 heq
    rw [Finset.mem_filter, Nat.mem_divisors] at he1 he2
    have h1 := Nat.div_div_self he1.1.1 hq0
    have h2 := Nat.div_div_self he2.1.1 hq0
    rw [← h1, heq, h2]
  · intro d hd
    rw [Nat.mem_divisors, Nat.dvd_gcd_iff] at hd
    refine ⟨q / d, ?_, Nat.div_div_self hd.1.1 hq0⟩
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.div_div_self hd.1.1 hq0]
    exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hq0⟩, hd.1.2⟩
  · intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Nat.div_div_self he.1.1 hq0, mul_comm]

lemma kloostermanSum_zero_left_eq_ramanujanSum (q : ℕ) [NeZero q] (h : ℕ) :
    kloostermanSum q 0 (h : ℤ) = ramanujanSum q h := by
  rw [kloostermanSum_zero_left_eq_ramanujanSum_natAbs]
  rfl

lemma kloostermanSum_zero_left_neg_eq_ramanujanSum (q : ℕ) [NeZero q] (h : ℕ) :
    kloostermanSum q 0 (-(h : ℤ)) = ramanujanSum q h := by
  rw [kloostermanSum_zero_left_eq_ramanujanSum_natAbs, Int.natAbs_neg]
  rfl

lemma kloostermanSum_zero_right_eq_ramanujanSum (q : ℕ) [NeZero q] (h : ℕ) :
    kloostermanSum q (h : ℤ) 0 = ramanujanSum q h := by
  have hswap : kloostermanSum q (h : ℤ) 0 = kloostermanSum q 0 (h : ℤ) := by
    unfold kloostermanSum
    refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ fun x => ?_
    simp [add_comm]
  rw [hswap, kloostermanSum_zero_left_eq_ramanujanSum]

/-! #### The `q = d * r` Dirichlet series shortcut -/

section LSeriesMoebius

private lemma summable_ramanujan_div_piece {d : ℕ} (hd : 1 ≤ d) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : ℕ =>
      if q = 0 then (0 : ℂ) else
        if d ∣ q then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) / (q : ℂ) ^ s else 0) ∧
    (∑' q : ℕ,
      if q = 0 then (0 : ℂ) else
        if d ∣ q then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) / (q : ℂ) ^ s else 0) =
      (d : ℂ) ^ (1 - s) / riemannZeta s := by
  have hd0 : d ≠ 0 := by omega
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  let f : ℕ → ℂ := fun q =>
    if q = 0 then (0 : ℂ) else
      if d ∣ q then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) / (q : ℂ) ^ s else 0
  let e : ℕ → ℕ := fun r => d * r
  have he_inj : Function.Injective e := fun r1 r2 h => Nat.eq_of_mul_eq_mul_left (by omega) h
  have hsupp : Function.support f ⊆ Set.range e := by
    intro q hq
    simp only [Function.mem_support, f] at hq
    split_ifs at hq with hq0 hdq
    · exact False.elim (hq rfl)
    · obtain ⟨r, hr⟩ := hdq
      exact ⟨r, hr.symm⟩
    · exact False.elim (hq rfl)
  have hcomp : ∀ r : ℕ, f (e r) = (d : ℂ) ^ (1 - s) * LSeries.term (fun n : ℕ => (μ n : ℂ)) s r := by
    intro r
    by_cases hr : r = 0
    · simp [f, e, hr, LSeries.term_zero]
    · have hdr0 : d * r ≠ 0 := Nat.mul_ne_zero hd0 hr
      have hdvd : d ∣ d * r := dvd_mul_right d r
      simp only [f, e, hdr0, ↓reduceIte, hdvd, Nat.mul_div_cancel_left r (by omega : 0 < d),
        LSeries.term_of_ne_zero hr]
      have hpow : ((d * r : ℕ) : ℂ) ^ s = (d : ℂ) ^ s * (r : ℂ) ^ s := by
        have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg r) s
        simpa only [Complex.ofReal_natCast, Nat.cast_mul] using h
      have h1s : (d : ℂ) ^ (1 - s) = (d : ℂ) / (d : ℂ) ^ s := by
        rw [Complex.cpow_sub _ _ hdC, Complex.cpow_one]
      rw [hpow, h1s]
      change (d : ℂ) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) / ((d : ℂ) ^ s * (r : ℂ) ^ s) =
        (d : ℂ) / (d : ℂ) ^ s * (((ArithmeticFunction.moebius r : ℤ) : ℂ) / (r : ℂ) ^ s)
      ring
  have hmu_sum : LSeriesSummable (fun n : ℕ => (μ n : ℂ)) s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hfe_sum : Summable (f ∘ e) := by
    have : f ∘ e = fun r => (d : ℂ) ^ (1 - s) * LSeries.term (fun n : ℕ => (μ n : ℂ)) s r := funext hcomp
    rw [this]
    exact hmu_sum.mul_left _
  have hzero_out : ∀ q ∉ Set.range e, f q = 0 := fun q hq =>
    Function.notMem_support.mp fun hm => hq (hsupp hm)
  have hf_sum : Summable f := (Function.Injective.summable_iff he_inj hzero_out).mp hfe_sum
  refine ⟨hf_sum, ?_⟩
  rw [← he_inj.tsum_eq hsupp]
  have htsum_eq : ∑' r : ℕ, f (e r) = (d : ℂ) ^ (1 - s) * LSeries (fun n : ℕ => (μ n : ℂ)) s := by
    simp_rw [hcomp]
    rw [tsum_mul_left]
    rfl
  rw [htsum_eq]
  have hinv := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hinv
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hLmu : LSeries (fun n : ℕ => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
    apply mul_left_cancel₀ hzeta_ne
    rw [hinv, mul_inv_cancel₀ hzeta_ne]
  rw [hLmu, div_eq_mul_inv]

theorem LSeriesSummable_ramanujanSum {h : ℕ} (hh : 1 ≤ h) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun q => ramanujanSum q h) s := by
  have hdecomp : (fun q => LSeries.term (fun q => ramanujanSum q h) s q) =
      fun q => ∑ d ∈ h.divisors,
        if q = 0 then (0 : ℂ) else
          if d ∣ q then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) / (q : ℂ) ^ s else 0 := by
    ext q
    by_cases hq : q = 0
    · simp [hq, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hq]
      unfold ramanujanSum
      rw [ramanujanSumReal_eq_sum_divisors (by omega) hh]
      simp only [hq, ↓reduceIte, Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
  change Summable (fun q => LSeries.term (fun q => ramanujanSum q h) s q)
  rw [hdecomp]
  exact summable_sum fun d hd => (summable_ramanujan_div_piece (Nat.pos_of_mem_divisors hd) hs).1

/-- Exact Dirichlet series of the Ramanujan sum for `1 < s.re` via the `q = d * r` shortcut:
`∑_{q ≥ 1} c_q(h) / q^s = (∑_{d | h} d^{1 - s}) / ζ(s)`. -/
theorem LSeries_ramanujanSum {h : ℕ} (hh : 1 ≤ h) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun q => ramanujanSum q h) s =
      (∑ d ∈ h.divisors, (d : ℂ) ^ (1 - s)) / riemannZeta s := by
  have hdecomp : (fun q => LSeries.term (fun q => ramanujanSum q h) s q) =
      fun q => ∑ d ∈ h.divisors,
        if q = 0 then (0 : ℂ) else
          if d ∣ q then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) / (q : ℂ) ^ s else 0 := by
    ext q
    by_cases hq : q = 0
    · simp [hq, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hq]
      unfold ramanujanSum
      rw [ramanujanSumReal_eq_sum_divisors (by omega) hh]
      simp only [hq, ↓reduceIte, Complex.ofReal_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
  unfold LSeries
  rw [hdecomp, Summable.tsum_finsetSum (fun d hd => (summable_ramanujan_div_piece (Nat.pos_of_mem_divisors hd) hs).1)]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun d hd => (summable_ramanujan_div_piece (Nat.pos_of_mem_divisors hd) hs).2

theorem tsum_ramanujanSum_div_cpow {h : ℕ} (hh : 1 ≤ h) {s : ℂ} (hs : 1 < s.re) :
    (∑' q : ℕ, if q = 0 then (0 : ℂ) else ramanujanSum q h / (q : ℂ) ^ s) =
      (∑ d ∈ h.divisors, (d : ℂ) ^ (1 - s)) / riemannZeta s := by
  have hterm : (fun q : ℕ => if q = 0 then (0 : ℂ) else ramanujanSum q h / (q : ℂ) ^ s) =
      fun q => LSeries.term (fun q => ramanujanSum q h) s q := by
    ext q; by_cases hq : q = 0 <;> simp [hq, LSeries.term]
  rw [hterm]
  exact LSeries_ramanujanSum hh hs

/-! #### Exact `s = 2` values and derivatives (`c_q(h)/q^2`, `c_q(h) log q / q^2`, `c_q(h) (log q)^2 / q^2`) -/

def sigmaNegOne (h : ℕ) : ℝ :=
  ∑ d ∈ h.divisors, (d : ℝ)⁻¹

def sigmaNegOneLog (h : ℕ) : ℝ :=
  ∑ d ∈ h.divisors, Real.log (d : ℝ) / (d : ℝ)

def sigmaNegOneLogSq (h : ℕ) : ℝ :=
  ∑ d ∈ h.divisors, (Real.log (d : ℝ)) ^ 2 / (d : ℝ)

def moebiusLogMoment (k : ℕ) : ℝ :=
  ∑' r : ℕ, if r = 0 then 0 else ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2

lemma summable_moebiusLogMoment (k : ℕ) :
    Summable (fun r : ℕ => if r = 0 then (0 : ℝ) else
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2) := by
  have hL : LSeriesSummable (LSeries.logMul^[k] (fun n : ℕ => (μ n : ℂ))) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul, ArithmeticFunction.abscissaOfAbsConv_moebius]
    change ((1 : ℝ) : EReal) < (((2 : ℂ).re : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]
    norm_num
  have hnorm : Summable (fun r : ℕ => ‖LSeries.term (LSeries.logMul^[k] (fun n : ℕ => (μ n : ℂ))) 2 r‖) := hL.norm
  refine Summable.of_norm_bounded hnorm fun r => ?_
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, LSeries.term_of_ne_zero hr]
    have hiter : ∀ m : ℕ, (LSeries.logMul^[m] (fun n : ℕ => (μ n : ℂ))) r = (Complex.log (r : ℂ)) ^ m * ((ArithmeticFunction.moebius r : ℤ) : ℂ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', LSeries.logMul, ih]
        ring
    rw [hiter k]
    have hlog : Complex.log (r : ℂ) = ((Real.log (r : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_log (Nat.cast_nonneg r)).symm
    have hpow2 : ((r : ℂ) ^ (2 : ℂ)) = (((r : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
    rw [hlog, hpow2]
    have hcast :
        (((Real.log (r : ℝ) : ℝ) : ℂ) ^ k * ((ArithmeticFunction.moebius r : ℤ) : ℂ)) / (((r : ℝ) ^ 2 : ℝ) : ℂ) =
        ((((ArithmeticFunction.moebius r : ℤ) : ℝ) * (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real]

lemma moebiusLogMoment_zero : moebiusLogMoment 0 = 6 / Real.pi ^ 2 := by
  have hinv := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two] at hinv
  have hpi : ((Real.pi : ℂ) ^ 2 / 6) ≠ 0 := by
    have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero 2 h1) (by norm_num)
  have hLmu : LSeries (fun n : ℕ => (μ n : ℂ)) 2 = (6 / (Real.pi : ℂ) ^ 2) := by
    apply mul_left_cancel₀ hpi
    rw [hinv]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hreal : (moebiusLogMoment 0 : ℂ) = LSeries (fun n : ℕ => (μ n : ℂ)) 2 := by
    unfold moebiusLogMoment LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun r => ?_
    by_cases hr : r = 0
    · simp [hr, LSeries.term_zero]
    · simp only [hr, ↓reduceIte, pow_zero, mul_one, LSeries.term_of_ne_zero hr]
      have hpow2 : ((r : ℂ) ^ (2 : ℂ)) = ((r : ℂ) ^ 2) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      rw [hpow2]
      push_cast; rfl
  rw [hLmu] at hreal
  have hreal' : (moebiusLogMoment 0 : ℂ) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [hreal]; push_cast; rfl
  exact Complex.ofReal_injective hreal'

lemma moebiusLogMoment_one_eq_deriv :
    (moebiusLogMoment 1 : ℂ) = deriv riemannZeta 2 / (riemannZeta 2) ^ 2 := by
  have hderiv := LSeries_deriv (f := (fun n : ℕ => (μ n : ℂ))) (s := 2) (by
    rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
    change ((1 : ℝ) : EReal) < (((2 : ℂ).re : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; norm_num)
  have heqOn : {s : ℂ | 1 < s.re}.EqOn (LSeries (fun n : ℕ => (μ n : ℂ))) (fun s => (riemannZeta s)⁻¹) := by
    intro s hs
    have hinv := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at hinv
    have hz := riemannZeta_ne_zero_of_one_lt_re hs
    apply mul_left_cancel₀ hz
    rw [hinv, mul_inv_cancel₀ hz]
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hd_eq : deriv (LSeries (fun n : ℕ => (μ n : ℂ))) 2 = deriv (fun s : ℂ => (riemannZeta s)⁻¹) 2 :=
    (heqOn.eventuallyEq_of_mem (hopen.mem_nhds hmem)).deriv_eq
  have hd_inv : HasDerivAt (fun s : ℂ => (riemannZeta s)⁻¹) (-deriv riemannZeta 2 / (riemannZeta 2) ^ 2) 2 := by
    have hdz : HasDerivAt riemannZeta (deriv riemannZeta 2) 2 :=
      (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
    exact hdz.inv (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hL1 : LSeries (LSeries.logMul (fun n : ℕ => (μ n : ℂ))) 2 = deriv riemannZeta 2 / (riemannZeta 2) ^ 2 := by
    rw [hd_eq, hd_inv.deriv, neg_div] at hderiv
    exact neg_inj.mp hderiv.symm
  rw [← hL1]
  unfold moebiusLogMoment LSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun r => ?_
  by_cases hr : r = 0
  · simp [hr, LSeries.term_zero]
  · simp only [hr, ↓reduceIte, pow_one, LSeries.term_of_ne_zero hr, LSeries.logMul]
    have hlog : Complex.log (r : ℂ) = ((Real.log (r : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_log (Nat.cast_nonneg r)).symm
    have hpow2 : ((r : ℂ) ^ (2 : ℂ)) = ((r : ℂ) ^ 2) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hlog, hpow2]; push_cast; ring

private lemma summable_ramanujan_log_piece {d k : ℕ} (hd : 1 ≤ d) :
    Summable (fun q : ℕ =>
      if q = 0 then (0 : ℝ) else
        if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ k / (q : ℝ) ^ 2
        else 0) ∧
    (∑' q : ℕ,
      if q = 0 then (0 : ℝ) else
        if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ k / (q : ℝ) ^ 2
        else 0) =
      (d : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (Real.log (d : ℝ)) ^ (k - j) * moebiusLogMoment j := by
  have hd0 : d ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  let f : ℕ → ℝ := fun q =>
    if q = 0 then 0 else
      if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ k / (q : ℝ) ^ 2
      else 0
  let e : ℕ → ℕ := fun r => d * r
  have he_inj : Function.Injective e := fun r1 r2 h => Nat.eq_of_mul_eq_mul_left (by omega) h
  have hsupp : Function.support f ⊆ Set.range e := by
    intro q hq
    simp only [Function.mem_support, f] at hq
    split_ifs at hq with hq0 hdq
    · exact False.elim (hq rfl)
    · obtain ⟨r, hr⟩ := hdq; exact ⟨r, hr.symm⟩
    · exact False.elim (hq rfl)
  have hcomp : ∀ r : ℕ, f (e r) =
      ∑ j ∈ Finset.range (k + 1),
        ((d : ℝ)⁻¹ * (k.choose j : ℝ) * (Real.log (d : ℝ)) ^ (k - j)) *
          (if r = 0 then 0 else ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (Real.log (r : ℝ)) ^ j / (r : ℝ) ^ 2) := by
    intro r
    by_cases hr : r = 0
    · simp [f, e, hr]
    · have hdr0 : d * r ≠ 0 := Nat.mul_ne_zero hd0 hr
      have hdvd : d ∣ d * r := dvd_mul_right d r
      have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
      simp only [f, e, hdr0, hr, ↓reduceIte, hdvd, Nat.mul_div_cancel_left r (by omega : 0 < d)]
      rw [Nat.cast_mul, Real.log_mul hdR hrR, add_comm (Real.log (d : ℝ)) (Real.log (r : ℝ)), add_pow]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hdR, hrR]
  have hfe_sum : Summable (f ∘ e) := by
    have : f ∘ e = fun r => ∑ j ∈ Finset.range (k + 1),
        ((d : ℝ)⁻¹ * (k.choose j : ℝ) * (Real.log (d : ℝ)) ^ (k - j)) *
          (if r = 0 then 0 else ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (Real.log (r : ℝ)) ^ j / (r : ℝ) ^ 2) :=
      funext hcomp
    rw [this]
    exact summable_sum fun j _ => (summable_moebiusLogMoment j).mul_left _
  have hzero_out : ∀ q ∉ Set.range e, f q = 0 := fun q hq =>
    Function.notMem_support.mp fun hm => hq (hsupp hm)
  have hf_sum : Summable f := (Function.Injective.summable_iff he_inj hzero_out).mp hfe_sum
  refine ⟨hf_sum, ?_⟩
  rw [← he_inj.tsum_eq hsupp]
  simp_rw [hcomp]
  rw [Summable.tsum_finsetSum (fun j _ => (summable_moebiusLogMoment j).mul_left _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left]
  unfold moebiusLogMoment
  ring

theorem tsum_ramanujanSumReal_div_sq {h : ℕ} (hh : 1 ≤ h) :
    (∑' q : ℕ, if q = 0 then (0 : ℝ) else ramanujanSumReal q h / (q : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * sigmaNegOne h := by
  have hdecomp : (fun q : ℕ => if q = 0 then (0 : ℝ) else ramanujanSumReal q h / (q : ℝ) ^ 2) =
      fun q => ∑ d ∈ h.divisors,
        if q = 0 then (0 : ℝ) else
          if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ 0 / (q : ℝ) ^ 2
          else 0 := by
    ext q
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte, pow_zero, mul_one]
      rw [ramanujanSumReal_eq_sum_divisors (by omega) hh, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
  rw [hdecomp, Summable.tsum_finsetSum (fun d hd => (summable_ramanujan_log_piece (k := 0) (Nat.pos_of_mem_divisors hd)).1)]
  unfold sigmaNegOne
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [(summable_ramanujan_log_piece (k := 0) (Nat.pos_of_mem_divisors hd)).2]
  simp [moebiusLogMoment_zero, mul_comm]

theorem tsum_ramanujanSumReal_log_div_sq {h : ℕ} (hh : 1 ≤ h) :
    (∑' q : ℕ, if q = 0 then (0 : ℝ) else ramanujanSumReal q h * Real.log (q : ℝ) / (q : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * sigmaNegOneLog h + moebiusLogMoment 1 * sigmaNegOne h := by
  have hdecomp : (fun q : ℕ => if q = 0 then (0 : ℝ) else ramanujanSumReal q h * Real.log (q : ℝ) / (q : ℝ) ^ 2) =
      fun q => ∑ d ∈ h.divisors,
        if q = 0 then (0 : ℝ) else
          if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ 1 / (q : ℝ) ^ 2
          else 0 := by
    ext q
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte, pow_one]
      rw [ramanujanSumReal_eq_sum_divisors (by omega) hh, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
  rw [hdecomp, Summable.tsum_finsetSum (fun d hd => (summable_ramanujan_log_piece (k := 1) (Nat.pos_of_mem_divisors hd)).1)]
  unfold sigmaNegOneLog sigmaNegOne
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [(summable_ramanujan_log_piece (k := 1) (Nat.pos_of_mem_divisors hd)).2]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    pow_one, pow_zero, one_mul, moebiusLogMoment_zero]
  ring

theorem tsum_ramanujanSumReal_log_sq_div_sq {h : ℕ} (hh : 1 ≤ h) :
    (∑' q : ℕ, if q = 0 then (0 : ℝ) else ramanujanSumReal q h * (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ^ 2) =
      (6 / Real.pi ^ 2) * sigmaNegOneLogSq h + 2 * moebiusLogMoment 1 * sigmaNegOneLog h +
        moebiusLogMoment 2 * sigmaNegOne h := by
  have hdecomp : (fun q : ℕ => if q = 0 then (0 : ℝ) else ramanujanSumReal q h * (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ^ 2) =
      fun q => ∑ d ∈ h.divisors,
        if q = 0 then (0 : ℝ) else
          if d ∣ q then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ^ 2
          else 0 := by
    ext q
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      rw [ramanujanSumReal_eq_sum_divisors (by omega) hh, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
  rw [hdecomp, Summable.tsum_finsetSum (fun d hd => (summable_ramanujan_log_piece (k := 2) (Nat.pos_of_mem_divisors hd)).1)]
  unfold sigmaNegOneLogSq sigmaNegOneLog sigmaNegOne
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [(summable_ramanujan_log_piece (k := 2) (Nat.pos_of_mem_divisors hd)).2]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [moebiusLogMoment_zero]
  ring

theorem deriv_LSeries_ramanujanSum_two {h : ℕ} (hh : 1 ≤ h) :
    deriv (LSeries (fun q => ramanujanSum q h)) 2 =
      -((∑' q : ℕ, if q = 0 then (0 : ℝ) else ramanujanSumReal q h * Real.log (q : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) := by
  have habs : LSeries.abscissaOfAbsConv (fun q => ramanujanSum q h) < ((2 : ℂ).re : EReal) := by
    have hle : LSeries.abscissaOfAbsConv (fun q => ramanujanSum q h) ≤ ((1 : ℝ) : EReal) := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun s hs => ?_
      have hs' : (1 : ℝ) < s := EReal.coe_lt_coe_iff.mp hs
      exact LSeriesSummable_ramanujanSum hh (by simpa using hs')
    have h12 : ((1 : ℝ) : EReal) < (((2 : ℂ).re : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
    exact lt_of_le_of_lt hle h12
  rw [LSeries_deriv habs]
  congr 1
  unfold LSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  by_cases hq : q = 0
  · simp [hq, LSeries.term_zero]
  · simp only [hq, ↓reduceIte, LSeries.term_of_ne_zero hq, LSeries.logMul, ramanujanSum]
    have hlog : Complex.log (q : ℂ) = ((Real.log (q : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_log (Nat.cast_nonneg q)).symm
    have hpow2 : ((q : ℂ) ^ (2 : ℂ)) = ((q : ℂ) ^ 2) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hlog, hpow2]; push_cast; ring

end LSeriesMoebius

/-! #### Exact Estermann `n = 0` main-term polynomial coefficients `estermannC2`, `estermannC1`, `estermannC0` -/

/-- `S_k(h) = ∑_{q ≥ 1} c_q(h) (log q)^k / q^2`. -/
def ramanujanLogSum (k h : ℕ) : ℝ :=
  ∑' q : ℕ, if q = 0 then 0 else ramanujanSumReal q h * (Real.log (q : ℝ)) ^ k / (q : ℝ) ^ 2

/-- Estermann quadratic density coefficients for `∑_{m} d(m) d(m+h) f(m)`:
`P_h(x) = ∑_{q ≥ 1} (c_q(h) / q^2) * (log x + 2 γ - 2 log q)^2 = c2(h)(log x)^2 + c1(h) log x + c0(h)`. -/
def estermannC2 (h : ℕ) : ℝ := ramanujanLogSum 0 h

def estermannC1 (h : ℕ) : ℝ :=
  4 * Real.eulerMascheroniConstant * ramanujanLogSum 0 h - 4 * ramanujanLogSum 1 h

def estermannC0 (h : ℕ) : ℝ :=
  4 * Real.eulerMascheroniConstant ^ 2 * ramanujanLogSum 0 h -
    8 * Real.eulerMascheroniConstant * ramanujanLogSum 1 h + 4 * ramanujanLogSum 2 h

lemma sigmaNegOne_bounds {h : ℕ} (_hh : 1 ≤ h) :
    0 ≤ sigmaNegOne h ∧ sigmaNegOne h ≤ (h.divisors.card : ℝ) := by
  unfold sigmaNegOne
  constructor
  · exact Finset.sum_nonneg fun d _ => by positivity
  · calc ∑ d ∈ h.divisors, (d : ℝ)⁻¹
        ≤ ∑ _d ∈ h.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd => by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
          exact inv_le_one_of_one_le₀ hd1
      _ = (h.divisors.card : ℝ) := by simp

lemma sigmaNegOneLog_bounds {h : ℕ} (hh : 1 ≤ h) :
    0 ≤ sigmaNegOneLog h ∧ sigmaNegOneLog h ≤ (h.divisors.card : ℝ) * Real.log (h : ℝ) := by
  unfold sigmaNegOneLog
  constructor
  · exact Finset.sum_nonneg fun d hd => by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      exact div_nonneg (Real.log_nonneg hd1) (by positivity)
  · calc ∑ d ∈ h.divisors, Real.log (d : ℝ) / (d : ℝ)
        ≤ ∑ _d ∈ h.divisors, Real.log (h : ℝ) := Finset.sum_le_sum fun d hd => by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
          have hdh : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          exact (div_le_self (Real.log_nonneg hd1) hd1).trans (Real.log_le_log (by positivity) hdh)
      _ = (h.divisors.card : ℝ) * Real.log (h : ℝ) := by simp

lemma sigmaNegOneLogSq_bounds {h : ℕ} (hh : 1 ≤ h) :
    0 ≤ sigmaNegOneLogSq h ∧ sigmaNegOneLogSq h ≤ (h.divisors.card : ℝ) * (Real.log (h : ℝ)) ^ 2 := by
  unfold sigmaNegOneLogSq
  constructor
  · exact Finset.sum_nonneg fun d _ => by positivity
  · calc ∑ d ∈ h.divisors, (Real.log (d : ℝ)) ^ 2 / (d : ℝ)
        ≤ ∑ _d ∈ h.divisors, (Real.log (h : ℝ)) ^ 2 := Finset.sum_le_sum fun d hd => by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
          have hdh : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          have hlog_le : Real.log (d : ℝ) ≤ Real.log (h : ℝ) := Real.log_le_log (by positivity) hdh
          exact (div_le_self (sq_nonneg _) hd1).trans (pow_le_pow_left₀ (Real.log_nonneg hd1) hlog_le 2)
      _ = (h.divisors.card : ℝ) * (Real.log (h : ℝ)) ^ 2 := by simp

lemma abs_estermannC_le :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h →
      |estermannC2 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |estermannC1 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |estermannC0 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by
  let M : ℝ := 6 / Real.pi ^ 2 + 2 * |moebiusLogMoment 1| + |moebiusLogMoment 2| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let G : ℝ := |Real.eulerMascheroniConstant| + 1
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨16 * G ^ 2 * M, by positivity, fun h hh => ?_⟩
  have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  have h1log : 1 ≤ 1 + Real.log (h : ℝ) := by linarith
  have hlog_le_sq : Real.log (h : ℝ) ≤ (1 + Real.log (h : ℝ)) ^ 2 := by nlinarith
  have hlog2_le_sq : (Real.log (h : ℝ)) ^ 2 ≤ (1 + Real.log (h : ℝ)) ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ (1 + Real.log (h : ℝ)) ^ 2 := by nlinarith
  have hd_nn : 0 ≤ (h.divisors.card : ℝ) := Nat.cast_nonneg _
  have hs0 := sigmaNegOne_bounds hh
  have hs1 := sigmaNegOneLog_bounds hh
  have hs2 := sigmaNegOneLogSq_bounds hh
  have hS0 : |ramanujanLogSum 0 h| ≤ M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by
    have heq : ramanujanLogSum 0 h = (6 / Real.pi ^ 2) * sigmaNegOne h := by
      unfold ramanujanLogSum
      simpa only [pow_zero, mul_one] using tsum_ramanujanSumReal_div_sq hh
    rw [heq, abs_of_nonneg (mul_nonneg (by positivity) hs0.1)]
    have h6 : 6 / Real.pi ^ 2 ≤ M := by dsimp [M]; linarith [abs_nonneg (moebiusLogMoment 1), abs_nonneg (moebiusLogMoment 2)]
    calc (6 / Real.pi ^ 2) * sigmaNegOne h
        ≤ M * (h.divisors.card : ℝ) := mul_le_mul h6 hs0.2 hs0.1 hM.le
      _ ≤ M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) h1_le_sq
  have hS1 : |ramanujanLogSum 1 h| ≤ M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by
    have heq : ramanujanLogSum 1 h = (6 / Real.pi ^ 2) * sigmaNegOneLog h + moebiusLogMoment 1 * sigmaNegOne h := by
      unfold ramanujanLogSum
      simpa only [pow_one] using tsum_ramanujanSumReal_log_div_sq hh
    rw [heq]
    have htri := abs_add_le ((6 / Real.pi ^ 2) * sigmaNegOneLog h) (moebiusLogMoment 1 * sigmaNegOne h)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 / Real.pi ^ 2),
      abs_of_nonneg hs1.1, abs_of_nonneg hs0.1] at htri
    have ha : (6 / Real.pi ^ 2) * sigmaNegOneLog h ≤ (6 / Real.pi ^ 2) * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hs1.2.trans (mul_le_mul_of_nonneg_left hlog_le_sq hd_nn)) (by positivity)
    have hb : |moebiusLogMoment 1| * sigmaNegOne h ≤ |moebiusLogMoment 1| * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hs0.2.trans (le_mul_of_one_le_right hd_nn h1_le_sq)) (abs_nonneg _)
    have hcoeff : 6 / Real.pi ^ 2 + |moebiusLogMoment 1| ≤ M := by
      dsimp [M]; linarith [abs_nonneg (moebiusLogMoment 1), abs_nonneg (moebiusLogMoment 2)]
    calc |6 / Real.pi ^ 2 * sigmaNegOneLog h + moebiusLogMoment 1 * sigmaNegOne h|
        ≤ (6 / Real.pi ^ 2 + |moebiusLogMoment 1|) * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) := by
          linarith only [htri, ha, hb]
      _ ≤ M * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by ring
  have hS2 : |ramanujanLogSum 2 h| ≤ M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by
    have heq : ramanujanLogSum 2 h = (6 / Real.pi ^ 2) * sigmaNegOneLogSq h +
        2 * moebiusLogMoment 1 * sigmaNegOneLog h + moebiusLogMoment 2 * sigmaNegOne h := by
      unfold ramanujanLogSum
      exact tsum_ramanujanSumReal_log_sq_div_sq hh
    rw [heq]
    have htri1 := abs_add_le
      ((6 / Real.pi ^ 2) * sigmaNegOneLogSq h + 2 * moebiusLogMoment 1 * sigmaNegOneLog h)
      (moebiusLogMoment 2 * sigmaNegOne h)
    have htri2 := abs_add_le
      ((6 / Real.pi ^ 2) * sigmaNegOneLogSq h)
      (2 * moebiusLogMoment 1 * sigmaNegOneLog h)
    have htri : |(6 / Real.pi ^ 2) * sigmaNegOneLogSq h + 2 * moebiusLogMoment 1 * sigmaNegOneLog h +
        moebiusLogMoment 2 * sigmaNegOne h| ≤
      (6 / Real.pi ^ 2) * sigmaNegOneLogSq h + 2 * |moebiusLogMoment 1| * sigmaNegOneLog h +
        |moebiusLogMoment 2| * sigmaNegOne h := by
      have ha' : |(6 / Real.pi ^ 2) * sigmaNegOneLogSq h| = (6 / Real.pi ^ 2) * sigmaNegOneLogSq h :=
        abs_of_nonneg (mul_nonneg (by positivity) hs2.1)
      have hb' : |2 * moebiusLogMoment 1 * sigmaNegOneLog h| = 2 * |moebiusLogMoment 1| * sigmaNegOneLog h := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hs1.1]
      have hc' : |moebiusLogMoment 2 * sigmaNegOne h| = |moebiusLogMoment 2| * sigmaNegOne h := by
        rw [abs_mul, abs_of_nonneg hs0.1]
      linarith only [htri1, htri2, ha', hb', hc']
    have ha : (6 / Real.pi ^ 2) * sigmaNegOneLogSq h ≤ (6 / Real.pi ^ 2) * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hs2.2.trans (mul_le_mul_of_nonneg_left hlog2_le_sq hd_nn)) (by positivity)
    have hb : 2 * |moebiusLogMoment 1| * sigmaNegOneLog h ≤ 2 * |moebiusLogMoment 1| * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hs1.2.trans (mul_le_mul_of_nonneg_left hlog_le_sq hd_nn)) (by positivity)
    have hc : |moebiusLogMoment 2| * sigmaNegOne h ≤ |moebiusLogMoment 2| * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hs0.2.trans (le_mul_of_one_le_right hd_nn h1_le_sq)) (abs_nonneg _)
    have hcoeff : 6 / Real.pi ^ 2 + 2 * |moebiusLogMoment 1| + |moebiusLogMoment 2| ≤ M := by
      dsimp [M]; linarith
    calc _ ≤ (6 / Real.pi ^ 2 + 2 * |moebiusLogMoment 1| + |moebiusLogMoment 2|) *
            ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) := by linarith only [htri, ha, hb, hc]
      _ ≤ M * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by ring
  set B : ℝ := M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2
  have hB : 0 ≤ B := by positivity
  have hG1 : 1 ≤ G := by dsimp [G]; linarith [abs_nonneg Real.eulerMascheroniConstant]
  have hγG : |Real.eulerMascheroniConstant| ≤ G := by dsimp [G]; linarith
  have hγ2G2 : Real.eulerMascheroniConstant ^ 2 ≤ G ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγG 2
  refine ⟨?_, ?_, ?_⟩
  · unfold estermannC2
    have h1 : 1 ≤ 16 * G ^ 2 := by nlinarith
    calc |ramanujanLogSum 0 h| ≤ B := hS0
      _ ≤ (16 * G ^ 2) * B := le_mul_of_one_le_left hB h1
      _ = 16 * G ^ 2 * M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by dsimp [B]; ring
  · unfold estermannC1
    have htri : |4 * Real.eulerMascheroniConstant * ramanujanLogSum 0 h - 4 * ramanujanLogSum 1 h| ≤
        4 * |Real.eulerMascheroniConstant| * |ramanujanLogSum 0 h| + 4 * |ramanujanLogSum 1 h| := by
      have := abs_sub (4 * Real.eulerMascheroniConstant * ramanujanLogSum 0 h) (4 * ramanujanLogSum 1 h)
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using this
    have h1 : 4 * |Real.eulerMascheroniConstant| * |ramanujanLogSum 0 h| ≤ 4 * G * B :=
      mul_le_mul (by linarith) hS0 (abs_nonneg _) (by positivity)
    have h2 : 4 * |ramanujanLogSum 1 h| ≤ 4 * B := by linarith
    have h3 : 4 * G + 4 ≤ 16 * G ^ 2 := by nlinarith
    calc _ ≤ (4 * G + 4) * B := by linarith only [htri, h1, h2]
      _ ≤ (16 * G ^ 2) * B := mul_le_mul_of_nonneg_right h3 hB
      _ = 16 * G ^ 2 * M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by dsimp [B]; ring
  · unfold estermannC0
    have htri : |4 * Real.eulerMascheroniConstant ^ 2 * ramanujanLogSum 0 h -
          8 * Real.eulerMascheroniConstant * ramanujanLogSum 1 h + 4 * ramanujanLogSum 2 h| ≤
        4 * Real.eulerMascheroniConstant ^ 2 * |ramanujanLogSum 0 h| +
          8 * |Real.eulerMascheroniConstant| * |ramanujanLogSum 1 h| + 4 * |ramanujanLogSum 2 h| := by
      have h1 := abs_add_le (4 * Real.eulerMascheroniConstant ^ 2 * ramanujanLogSum 0 h -
          8 * Real.eulerMascheroniConstant * ramanujanLogSum 1 h) (4 * ramanujanLogSum 2 h)
      have h2 := abs_sub (4 * Real.eulerMascheroniConstant ^ 2 * ramanujanLogSum 0 h)
          (8 * Real.eulerMascheroniConstant * ramanujanLogSum 1 h)
      have ha : |4 * Real.eulerMascheroniConstant ^ 2 * ramanujanLogSum 0 h| =
          4 * Real.eulerMascheroniConstant ^ 2 * |ramanujanLogSum 0 h| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have hb : |8 * Real.eulerMascheroniConstant * ramanujanLogSum 1 h| =
          8 * |Real.eulerMascheroniConstant| * |ramanujanLogSum 1 h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      have hc : |4 * ramanujanLogSum 2 h| = 4 * |ramanujanLogSum 2 h| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith only [h1, h2, ha, hb, hc]
    have ha : 4 * Real.eulerMascheroniConstant ^ 2 * |ramanujanLogSum 0 h| ≤ 4 * G ^ 2 * B :=
      mul_le_mul (by linarith) hS0 (abs_nonneg _) (by positivity)
    have hb : 8 * |Real.eulerMascheroniConstant| * |ramanujanLogSum 1 h| ≤ 8 * G * B :=
      mul_le_mul (by linarith) hS1 (abs_nonneg _) (by positivity)
    have hc : 4 * |ramanujanLogSum 2 h| ≤ 4 * B := by linarith
    have h3 : 4 * G ^ 2 + 8 * G + 4 ≤ 16 * G ^ 2 := by nlinarith
    calc _ ≤ (4 * G ^ 2 + 8 * G + 4) * B := by linarith only [htri, ha, hb, hc]
      _ ≤ (16 * G ^ 2) * B := mul_le_mul_of_nonneg_right h3 hB
      _ = 16 * G ^ 2 * M * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 := by dsimp [B]; ring


/-- Uniform `O(C / m)` decay of `hbGaussCDF (2 log (C / m))` for all `C > 0, m > 0`. -/
lemma hbGaussCDF_two_log_div_le {C m : ℝ} (hC : 0 < C) (hm : 0 < m) :
    hbGaussCDF (2 * Real.log (C / m)) ≤ 2 * Real.exp (1 / 2) * (C / m) := by
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hexp1 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  by_cases hle : m ≤ C
  · have h1 : 1 ≤ C / m := (one_le_div hm).mpr hle
    calc hbGaussCDF (2 * Real.log (C / m)) ≤ 1 := (hbGaussCDF_bounds _).2
      _ ≤ 2 * Real.exp (1 / 2) * (C / m) := by nlinarith
  · have hgt : C < m := lt_of_not_ge hle
    set u : ℝ := Real.log (m / C)
    have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hC).mpr hgt.le)
    have hlog_eq : 2 * Real.log (C / m) = -(2 * u) := by
      dsimp only [u]
      rw [Real.log_div hC.ne' hm.ne', Real.log_div hm.ne' hC.ne']; ring
    rw [hlog_eq]
    have h1 := hbGaussCDF_le_exp_of_nonpos (L := -(2 * u)) (by linarith)
    have h2 : Real.exp (-( -(2 * u)) ^ 2 / 8) ≤ Real.exp (1 / 2) * (C / m) := by
      have hexp_cm : C / m = Real.exp (-u) := by
        dsimp only [u]; rw [Real.exp_neg, Real.exp_log (div_pos hm hC), inv_div]
      rw [hexp_cm, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (u - 1)]
    calc hbGaussCDF (-(2 * u)) ≤ Real.sqrt 2 * Real.exp (-(-(2 * u)) ^ 2 / 8) := h1
      _ ≤ 2 * (Real.exp (1 / 2) * (C / m)) := mul_le_mul hsq2 h2 (Real.exp_pos _).le (by norm_num)
      _ = 2 * Real.exp (1 / 2) * (C / m) := by ring


end

end HeathBrown1979
