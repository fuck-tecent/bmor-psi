import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.GaussianKernel

open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators Interval FourierTransform

namespace AlpogeSameConductorSymZeroCountAux

noncomputable section

private lemma integral_complex_ofReal {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f))

def phiTest (A B T ξ : ℝ) : ℝ :=
  ((∫ t in (-A)..A, Real.cos (ξ * t)) + 2 * B * Real.cos (ξ * T)) * Real.exp (-bG * ξ ^ 2)

def W0 (z : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (ξ - bG * ξ ^ 2) * Real.cos (ξ * z)

def WTest (A B T y : ℝ) : ℝ :=
  (∫ t in (-A)..A, W0 (y - t)) + B * (W0 (y - T) + W0 (y + T))

lemma phiTest_even (A B T ξ : ℝ) : phiTest A B T (-ξ) = phiTest A B T ξ := by
  simp [phiTest, Real.cos_neg]

lemma phiTest_zero (A B T : ℝ) : phiTest A B T 0 = 2 * A + 2 * B := by
  simp [phiTest, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma abs_phiTest_le {A : ℝ} (_hA : 0 ≤ A) (B T : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    |phiTest A B T ξ| ≤ (2 / ξ + 2 * |B|) * Real.exp (-bG * ξ ^ 2) := by
  unfold phiTest
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hcos_int : ∫ t in (-A)..A, Real.cos (ξ * t) = 2 * Real.sin (ξ * A) / ξ := by
    have hd : ∀ t ∈ Set.uIcc (-A) A,
        HasDerivAt (fun u : ℝ => Real.sin (ξ * u) / ξ) (Real.cos (ξ * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => ξ * u) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
      refine (h1.sin.div_const ξ).congr_deriv ?_
      field_simp [hξ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    rw [mul_neg, Real.sin_neg]
    ring
  rw [hcos_int]
  have h1 : |2 * Real.sin (ξ * A) / ξ| ≤ 2 / ξ := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hξ]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.abs_sin_le_one (ξ * A)]) hξ.le
  have h2 : |2 * B * Real.cos (ξ * T)| ≤ 2 * |B| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.abs_cos_le_one (ξ * T), abs_nonneg B]
  exact (abs_add_le _ _).trans (by linarith)

lemma integrable_exp_abs_sub_bG_sq : Integrable (fun ξ : ℝ => Real.exp (|ξ| - bG * ξ ^ 2)) := by
  have h1 : Integrable (fun ξ : ℝ => Real.exp (-(bG / 2) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq (by unfold bG; norm_num)
  have hbound : ∀ ξ : ℝ, |ξ| - bG * ξ ^ 2 ≤ -(bG / 2) * ξ ^ 2 + 1 / (2 * bG) := fun ξ => by
    have hb2 : 0 < bG / 2 := by unfold bG; norm_num
    have hsq' : (bG / 2) * |ξ| ^ 2 - |ξ| + 1 / (2 * bG) = (bG / 2) * (|ξ| - 1 / bG) ^ 2 := by
      unfold bG; ring
    rw [sq_abs] at hsq'
    nlinarith [sq_nonneg (|ξ| - 1 / bG), hb2]
  refine (h1.const_mul (Real.exp (1 / (2 * bG)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, add_comm]
  exact Real.exp_le_exp.mpr (hbound ξ)

lemma integrable_poly_exp_sub_bG_sq (k : ℕ) :
    IntegrableOn (fun ξ : ℝ => ξ ^ k * Real.exp (ξ - bG * ξ ^ 2)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun ξ : ℝ => ξ ^ k * Real.exp (-(bG / 2) * ξ ^ 2)) (Set.Ioi 0) := by
    have hr := integrableOn_rpow_mul_exp_neg_mul_sq (b := bG / 2) (by unfold bG; norm_num)
      (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hr.congr_fun (fun ξ _ => by simp only [Real.rpow_natCast]) measurableSet_Ioi
  refine (h1.const_mul (Real.exp (1 / (2 * bG)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ hξ => ?_)
  have hξ0 : 0 ≤ ξ := le_of_lt hξ
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hξ0 k) (Real.exp_pos _).le)]
  have hbound : ξ - bG * ξ ^ 2 ≤ -(bG / 2) * ξ ^ 2 + 1 / (2 * bG) := by
    have hb2 : 0 < bG / 2 := by unfold bG; norm_num
    have : (bG / 2) * ξ ^ 2 - ξ + 1 / (2 * bG) = (bG / 2) * (ξ - 1 / bG) ^ 2 := by
      unfold bG; ring
    nlinarith [sq_nonneg (ξ - 1 / bG), hb2]
  have he : Real.exp (ξ - bG * ξ ^ 2) ≤ Real.exp (1 / (2 * bG)) * Real.exp (-(bG / 2) * ξ ^ 2) := by
    rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.mpr hbound
  calc ξ ^ k * Real.exp (ξ - bG * ξ ^ 2)
      ≤ ξ ^ k * (Real.exp (1 / (2 * bG)) * Real.exp (-(bG / 2) * ξ ^ 2)) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg hξ0 k)
    _ = Real.exp (1 / (2 * bG)) * (ξ ^ k * Real.exp (-(bG / 2) * ξ ^ 2)) := by ring

lemma tendsto_poly_exp_sub_bG_sq (k : ℕ) :
    Tendsto (fun ξ : ℝ => ξ ^ k * Real.exp (ξ - bG * ξ ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun ξ : ℝ => (ξ ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(bG / 2) * ξ ^ 2))
      atTop (𝓝 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) (bG / 2)
      (by unfold bG; norm_num)
    exact ht.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hdom : Tendsto (fun ξ : ℝ => Real.exp (1 / (2 * bG)) *
      ((ξ ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(bG / 2) * ξ ^ 2))) atTop (𝓝 0) := by
    simpa using hsq.const_mul (Real.exp (1 / (2 * bG)))
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hξ k) (Real.exp_pos _).le)]
  have hrpow : (ξ ^ 2) ^ ((k : ℝ) / 2) = ξ ^ k := by
    rw [← Real.rpow_natCast ξ 2, ← Real.rpow_mul hξ]
    have hmul : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  rw [hrpow]
  have hbound : ξ - bG * ξ ^ 2 ≤ -(bG / 2) * ξ ^ 2 + 1 / (2 * bG) := by
    have hb2 : 0 < bG / 2 := by unfold bG; norm_num
    have : (bG / 2) * ξ ^ 2 - ξ + 1 / (2 * bG) = (bG / 2) * (ξ - 1 / bG) ^ 2 := by
      unfold bG; ring
    nlinarith [sq_nonneg (ξ - 1 / bG), hb2]
  have he : Real.exp (ξ - bG * ξ ^ 2) ≤ Real.exp (1 / (2 * bG)) * Real.exp (-(bG / 2) * ξ ^ 2) := by
    rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.mpr hbound
  calc ξ ^ k * Real.exp (ξ - bG * ξ ^ 2)
      ≤ ξ ^ k * (Real.exp (1 / (2 * bG)) * Real.exp (-(bG / 2) * ξ ^ 2)) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg hξ k)
    _ = Real.exp (1 / (2 * bG)) * (ξ ^ k * Real.exp (-(bG / 2) * ξ ^ 2)) := by ring

lemma W0_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ, |W0 z| ≤ K / (1 + z ^ 2) := by
  let h0 : ℝ → ℝ := fun ξ => Real.exp (ξ - bG * ξ ^ 2)
  let h1 : ℝ → ℝ := fun ξ => (1 - 2 * bG * ξ) * h0 ξ
  let h2 : ℝ → ℝ := fun ξ => ((1 - 2 * bG * ξ) ^ 2 - 2 * bG) * h0 ξ
  have hh0_int : IntegrableOn h0 (Set.Ioi 0) := by
    simpa [h0] using integrable_poly_exp_sub_bG_sq 0
  have hh1_int : IntegrableOn h1 (Set.Ioi 0) := by
    have h0' := integrable_poly_exp_sub_bG_sq 0
    have h1' := integrable_poly_exp_sub_bG_sq 1
    exact (h0'.sub (h1'.const_mul (2 * bG))).congr_fun (fun ξ _ => by dsimp [h1, h0]; ring) measurableSet_Ioi
  have hh2_int : IntegrableOn h2 (Set.Ioi 0) := by
    have h0' := (integrable_poly_exp_sub_bG_sq 0).const_mul (1 - 2 * bG)
    have h1' := (integrable_poly_exp_sub_bG_sq 1).const_mul (4 * bG)
    have h2' := (integrable_poly_exp_sub_bG_sq 2).const_mul (4 * bG ^ 2)
    have hcomb : IntegrableOn
        (fun ξ : ℝ => (1 - 2 * bG) * (ξ ^ 0 * Real.exp (ξ - bG * ξ ^ 2)) -
          4 * bG * (ξ ^ 1 * Real.exp (ξ - bG * ξ ^ 2)) +
          4 * bG ^ 2 * (ξ ^ 2 * Real.exp (ξ - bG * ξ ^ 2))) (Set.Ioi 0) :=
      (h0'.sub h1').add h2'
    exact hcomb.congr_fun (fun ξ _ => by dsimp [h2, h0]; ring) measurableSet_Ioi
  let M0 : ℝ := (1 / Real.pi) * ∫ ξ in Set.Ioi (0 : ℝ), |h0 ξ|
  let M2 : ℝ := (1 / Real.pi) * (1 + ∫ ξ in Set.Ioi (0 : ℝ), |h2 ξ|)
  have hM0_nn : 0 ≤ M0 := mul_nonneg (by positivity)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
  have hM2_nn : 0 ≤ M2 := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _))
  refine ⟨M0 + M2, add_nonneg hM0_nn hM2_nn, fun z => ?_⟩
  have hM0_bd : |W0 z| ≤ M0 := by
    unfold W0
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcos_int : IntegrableOn (fun ξ : ℝ => |h0 ξ * Real.cos (ξ * z)|) (Set.Ioi 0) :=
      hh0_int.norm.mono' (Continuous.aestronglyMeasurable (by dsimp [h0]; fun_prop))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, Real.norm_eq_abs]
          nlinarith [Real.abs_cos_le_one (ξ * z), abs_nonneg (h0 ξ)]))
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    refine MeasureTheory.setIntegral_mono_on hcos_int hh0_int.norm measurableSet_Ioi fun ξ _ => ?_
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one (ξ * z), abs_nonneg (h0 ξ)]
  by_cases hz : z = 0
  · subst hz; simpa using hM0_bd.trans (by linarith)
  · have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    have hhd0 : ∀ ξ : ℝ, HasDerivAt h0 (h1 ξ) ξ := fun ξ => by
      dsimp [h0, h1]
      have hp : HasDerivAt (fun x : ℝ => x - bG * x ^ 2) (1 - 2 * bG * ξ) ξ := by
        have h := (hasDerivAt_id ξ).sub ((hasDerivAt_pow 2 ξ).const_mul bG)
        exact h.congr_deriv (by ring)
      simpa [mul_comm] using hp.exp
    have hhd1 : ∀ ξ : ℝ, HasDerivAt h1 (h2 ξ) ξ := fun ξ => by
      dsimp [h1, h2]
      have hl : HasDerivAt (fun x : ℝ => 1 - 2 * bG * x) (-(2 * bG)) ξ := by
        have h := (hasDerivAt_const ξ (1 : ℝ)).sub ((hasDerivAt_id ξ).const_mul (2 * bG))
        exact h.congr_deriv (by ring)
      exact (hl.mul (hhd0 ξ)).congr_deriv (by dsimp [h1]; ring)
    have hibp1 : ∫ ξ in Set.Ioi (0 : ℝ), h0 ξ * Real.cos (ξ * z) =
        -(1 / z) * ∫ ξ in Set.Ioi (0 : ℝ), h1 ξ * Real.sin (ξ * z) := by
      have hF : ∀ ξ ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun x : ℝ => h0 x * (Real.sin (x * z) / z))
            (h0 ξ * Real.cos (ξ * z) + h1 ξ * (Real.sin (ξ * z) / z)) ξ := fun ξ _ => by
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * z) / z) (Real.cos (ξ * z)) ξ := by
          have hm : HasDerivAt (fun x : ℝ => x * z) z ξ := by simpa using (hasDerivAt_id ξ).mul_const z
          refine (hm.sin.div_const z).congr_deriv ?_
          field_simp [hz]
        exact ((hhd0 ξ).mul hsin).congr_deriv (by ring)
      have hint_a : IntegrableOn (fun ξ : ℝ => h0 ξ * Real.cos (ξ * z)) (Set.Ioi 0) :=
        hh0_int.norm.mono' (Continuous.aestronglyMeasurable (by dsimp [h0]; fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            nlinarith [Real.abs_cos_le_one (ξ * z), abs_nonneg (h0 ξ)]))
      have hint_b : IntegrableOn (fun ξ : ℝ => h1 ξ * (Real.sin (ξ * z) / z)) (Set.Ioi 0) :=
        (hh1_int.norm.const_mul (1 / |z|)).mono' (Continuous.aestronglyMeasurable (by dsimp [h1, h0]; fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_div, Real.norm_eq_abs]
            have hsin : |Real.sin (ξ * z)| / |z| ≤ 1 / |z| :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg z)
            have := mul_le_mul_of_nonneg_left hsin (abs_nonneg (h1 ξ))
            linarith [show |h1 ξ| * (1 / |z|) = (1 / |z|) * |h1 ξ| by ring]))
      have hlim : Tendsto (fun x : ℝ => h0 x * (Real.sin (x * z) / z)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using (tendsto_poly_exp_sub_bG_sq 0).const_mul (1 / |z|))
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_div]
        have hsin : |Real.sin (x * z)| / |z| ≤ 1 / |z| :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg z)
        have h0nn : 0 ≤ h0 x := (Real.exp_pos _).le
        rw [abs_of_nonneg h0nn]
        calc h0 x * (|Real.sin (x * z)| / |z|) ≤ h0 x * (1 / |z|) :=
              mul_le_mul_of_nonneg_left hsin h0nn
          _ = |z|⁻¹ * Real.exp (x - bG * x ^ 2) := by dsimp [h0]; ring
      have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF (hint_a.add hint_b) hlim
      rw [MeasureTheory.integral_add hint_a hint_b] at hev
      simp only [zero_mul, Real.sin_zero, zero_div, mul_zero, sub_zero] at hev
      have hp : ∫ ξ in Set.Ioi (0 : ℝ), h1 ξ * (Real.sin (ξ * z) / z) =
          (1 / z) * ∫ ξ in Set.Ioi (0 : ℝ), h1 ξ * Real.sin (ξ * z) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ => by ring
      linarith
    have hibp2 : ∫ ξ in Set.Ioi (0 : ℝ), h1 ξ * Real.sin (ξ * z) =
        (1 / z) + (1 / z) * ∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z) := by
      have hF : ∀ ξ ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun x : ℝ => -(h1 x * (Real.cos (x * z) / z)))
            (h1 ξ * Real.sin (ξ * z) - h2 ξ * (Real.cos (ξ * z) / z)) ξ := fun ξ _ => by
        have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * z) / z) (-Real.sin (ξ * z)) ξ := by
          have hm : HasDerivAt (fun x : ℝ => x * z) z ξ := by simpa using (hasDerivAt_id ξ).mul_const z
          refine (hm.cos.div_const z).congr_deriv ?_
          field_simp [hz]
        exact (((hhd1 ξ).mul hcos).neg).congr_deriv (by ring)
      have hint_a : IntegrableOn (fun ξ : ℝ => h1 ξ * Real.sin (ξ * z)) (Set.Ioi 0) :=
        hh1_int.norm.mono' (Continuous.aestronglyMeasurable (by dsimp [h1, h0]; fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            nlinarith [Real.abs_sin_le_one (ξ * z), abs_nonneg (h1 ξ)]))
      have hint_b : IntegrableOn (fun ξ : ℝ => h2 ξ * (Real.cos (ξ * z) / z)) (Set.Ioi 0) :=
        (hh2_int.norm.const_mul (1 / |z|)).mono' (Continuous.aestronglyMeasurable (by dsimp [h2, h0]; fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_div, Real.norm_eq_abs]
            have hcos : |Real.cos (ξ * z)| / |z| ≤ 1 / |z| :=
              div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg z)
            have := mul_le_mul_of_nonneg_left hcos (abs_nonneg (h2 ξ))
            linarith [show |h2 ξ| * (1 / |z|) = (1 / |z|) * |h2 ξ| by ring]))
      have hlim : Tendsto (fun x : ℝ => -(h1 x * (Real.cos (x * z) / z))) atTop (𝓝 0) := by
        have h1lim : Tendsto (fun x : ℝ => |h1 x|) atTop (𝓝 0) := by
          have ht0 := tendsto_poly_exp_sub_bG_sq 0
          have ht1 := tendsto_poly_exp_sub_bG_sq 1
          have hsum : Tendsto (fun x : ℝ => (1 : ℝ) * (x ^ 0 * h0 x) + (2 * bG) * (x ^ 1 * h0 x))
              atTop (𝓝 0) := by
            simpa using (ht0.const_mul 1).add (ht1.const_mul (2 * bG))
          refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hsum
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
          dsimp [h1]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have htri : |1 - 2 * bG * x| ≤ 1 + 2 * bG * x := by
            rw [abs_le]; constructor <;> nlinarith [bG_pos]
          have hrew : (1 : ℝ) * (x ^ 0 * h0 x) + 2 * bG * (x ^ 1 * h0 x) = (1 + 2 * bG * x) * h0 x := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
        refine squeeze_zero_norm' ?_ (by simpa using h1lim.const_mul (1 / |z|))
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div]
        have hcos : |Real.cos (x * z)| / |z| ≤ 1 / |z| :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg z)
        calc |h1 x| * (|Real.cos (x * z)| / |z|) ≤ |h1 x| * (1 / |z|) :=
              mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
          _ = |z|⁻¹ * |h1 x| := by ring
      have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF (hint_a.sub hint_b) hlim
      rw [MeasureTheory.integral_sub hint_a hint_b] at hev
      have h10 : h1 0 = 1 := by simp [h1, h0]
      simp only [h10, zero_mul, Real.cos_zero, one_mul, sub_neg_eq_add, zero_add] at hev
      have hp : ∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * (Real.cos (ξ * z) / z) =
          (1 / z) * ∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ => by ring
      linarith
    have hW_eq : W0 z = -(1 / (Real.pi * z ^ 2)) *
        (1 + ∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z)) := by
      unfold W0
      change (1 / Real.pi) * ∫ ξ in Set.Ioi (0 : ℝ), h0 ξ * Real.cos (ξ * z) = _
      rw [hibp1, hibp2]
      field_simp [Real.pi_ne_zero, hz]
    have hM2_bd : |W0 z| ≤ M2 / z ^ 2 := by
      rw [hW_eq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (Real.pi * z ^ 2))]
      have h2_int : IntegrableOn (fun ξ : ℝ => |h2 ξ * Real.cos (ξ * z)|) (Set.Ioi 0) :=
        hh2_int.norm.mono' (Continuous.aestronglyMeasurable (by dsimp [h2, h0]; fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => by
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, Real.norm_eq_abs]
            nlinarith [Real.abs_cos_le_one (ξ * z), abs_nonneg (h2 ξ)]))
      have hint_abs : |∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z)| ≤
          ∫ ξ in Set.Ioi (0 : ℝ), |h2 ξ| := by
        refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
        refine MeasureTheory.setIntegral_mono_on h2_int hh2_int.norm measurableSet_Ioi fun ξ _ => ?_
        rw [abs_mul]
        nlinarith [Real.abs_cos_le_one (ξ * z), abs_nonneg (h2 ξ)]
      have htri : |1 + ∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z)| ≤
          1 + ∫ ξ in Set.Ioi (0 : ℝ), |h2 ξ| := by
        have := abs_add_le (1 : ℝ) (∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z))
        rw [abs_of_pos zero_lt_one] at this
        linarith
      calc (1 / (Real.pi * z ^ 2)) * |1 + ∫ ξ in Set.Ioi (0 : ℝ), h2 ξ * Real.cos (ξ * z)|
          ≤ (1 / (Real.pi * z ^ 2)) * (1 + ∫ ξ in Set.Ioi (0 : ℝ), |h2 ξ|) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = M2 / z ^ 2 := by dsimp [M2]; ring
    rw [le_div_iff₀ (by positivity : 0 < 1 + z ^ 2)]
    have h1 : |W0 z| * z ^ 2 ≤ M2 := (le_div_iff₀ hz2).mp hM2_bd
    nlinarith

lemma W0_eq_complex_integral (z : ℝ) :
    (W0 z : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ ξ : ℝ, (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * z) := by
  have hcos_int : Integrable (fun ξ : ℝ => Real.exp (|ξ| - bG * ξ ^ 2) * Real.cos (ξ * z)) :=
    integrable_exp_abs_sub_bG_sq.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        nlinarith [Real.abs_cos_le_one (ξ * z), Real.exp_pos (|ξ| - bG * ξ ^ 2)])
  have hsin_int : Integrable (fun ξ : ℝ => Real.exp (|ξ| - bG * ξ ^ 2) * Real.sin (ξ * z)) :=
    integrable_exp_abs_sub_bG_sq.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        nlinarith [Real.abs_sin_le_one (ξ * z), Real.exp_pos (|ξ| - bG * ξ ^ 2)])
  have hre : (∫ ξ : ℝ, (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * z)) =
      ((∫ ξ : ℝ, Real.exp (|ξ| - bG * ξ ^ 2) * Real.cos (ξ * z) : ℝ) : ℂ) := by
    have hsplit : (fun ξ : ℝ => (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * z)) =
        fun ξ : ℝ => ((Real.exp (|ξ| - bG * ξ ^ 2) * Real.cos (ξ * z) : ℝ) : ℂ) +
          ((Real.exp (|ξ| - bG * ξ ^ 2) * Real.sin (ξ * z) : ℝ) : ℂ) * I := by
      ext ξ
      rw [show I * (ξ : ℂ) * (z : ℂ) = ((ξ * z : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hc1 : Integrable (fun ξ : ℝ => ((Real.exp (|ξ| - bG * ξ ^ 2) * Real.cos (ξ * z) : ℝ) : ℂ)) :=
      hcos_int.ofReal
    have hs1 : Integrable (fun ξ : ℝ => ((Real.exp (|ξ| - bG * ξ ^ 2) * Real.sin (ξ * z) : ℝ) : ℂ) * I) :=
      hsin_int.ofReal.mul_const I
    rw [hsplit, MeasureTheory.integral_add hc1 hs1, MeasureTheory.integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
    have hodd : ∫ ξ : ℝ, Real.exp (|ξ| - bG * ξ ^ 2) * Real.sin (ξ * z) = 0 := by
      have hneg := Measure.integral_comp_mul_left
        (g := fun ξ : ℝ => Real.exp (|ξ| - bG * ξ ^ 2) * Real.sin (ξ * z)) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
      have heq : (fun ξ : ℝ => Real.exp (|ξ| - bG * (-ξ) ^ 2) * Real.sin (-ξ * z)) =
          fun ξ => -(Real.exp (|ξ| - bG * ξ ^ 2) * Real.sin (ξ * z)) := by
        ext ξ; rw [neg_sq, neg_mul, Real.sin_neg]; ring
      rw [heq, MeasureTheory.integral_neg] at hneg
      linarith
    simp [hodd]
  rw [hre]
  have heven : ∫ ξ : ℝ, Real.exp (|ξ| - bG * ξ ^ 2) * Real.cos (ξ * z) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (ξ - bG * ξ ^ 2) * Real.cos (ξ * z) := by
    have hc := integral_comp_abs (f := fun u : ℝ => Real.exp (u - bG * u ^ 2) * Real.cos (u * z))
    have heq : (fun ξ : ℝ => Real.exp (|ξ| - bG * |ξ| ^ 2) * Real.cos (|ξ| * z)) =
        fun ξ => Real.exp (|ξ| - bG * ξ ^ 2) * Real.cos (ξ * z) := by
      ext ξ
      rw [sq_abs]
      rcases le_or_gt 0 ξ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg]
    rw [heq] at hc
    exact hc
  rw [heven]
  unfold W0
  set J : ℝ := ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (ξ - bG * ξ ^ 2) * Real.cos (ξ * z)
  push_cast
  field_simp [Real.pi_ne_zero]

lemma continuous_W0 : Continuous W0 := by
  unfold W0
  refine continuous_const.mul ?_
  have hbd_int : IntegrableOn (fun ξ : ℝ => Real.exp (ξ - bG * ξ ^ 2)) (Set.Ioi 0) :=
    (integrable_poly_exp_sub_bG_sq 0).congr_fun (fun ξ _ => by simp) measurableSet_Ioi
  refine MeasureTheory.continuous_of_dominated
    (bound := fun ξ : ℝ => Real.exp (ξ - bG * ξ ^ 2)) ?_ ?_ hbd_int ?_
  · intro z; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro z
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_cos_le_one (ξ * z), Real.exp_pos (ξ - bG * ξ ^ 2)]
  · exact Eventually.of_forall fun ξ => by fun_prop

lemma integrable_W0 : Integrable W0 := by
  obtain ⟨K, hK, hbd⟩ := W0_decay
  refine (integrable_inv_one_add_sq.const_mul K).mono' continuous_W0.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  exact hbd z

lemma WTest_decay (A B T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, |WTest A B T y| ≤ K / (1 + y ^ 2) := by
  obtain ⟨K0, hK0, hbd0⟩ := W0_decay
  have hshift : ∀ c y : ℝ, |W0 (y - c)| ≤ (2 * K0 * (1 + c ^ 2)) / (1 + y ^ 2) := fun c y => by
    have hsq : 1 + y ^ 2 ≤ 2 * (1 + c ^ 2) * (1 + (y - c) ^ 2) := by
      have h1 : y ^ 2 ≤ 2 * (y - c) ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (y - 2 * c)]
      nlinarith [sq_nonneg c, sq_nonneg (y - c)]
    refine (hbd0 (y - c)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hK0]
  refine ⟨2 * |A| * (2 * K0 * (1 + A ^ 2)) + 2 * |B| * (2 * K0 * (1 + T ^ 2)), by positivity,
    fun y => ?_⟩
  unfold WTest
  have h1 : |∫ t in (-A)..A, W0 (y - t)| ≤ (2 * |A| * (2 * K0 * (1 + A ^ 2))) / (1 + y ^ 2) := by
    have hbd_t : ∀ t ∈ Set.uIoc (-A) A, ‖W0 (y - t)‖ ≤ (2 * K0 * (1 + A ^ 2)) / (1 + y ^ 2) := by
      intro t ht
      rw [Real.norm_eq_abs]
      have ht2 : t ^ 2 ≤ A ^ 2 := by
        rw [sq_le_sq]
        have hm : t ∈ Set.uIcc (-A) A := Set.uIoc_subset_uIcc ht
        by_cases hA : 0 ≤ A
        · rw [Set.uIcc_of_le (by linarith)] at hm
          rw [abs_of_nonneg hA]; exact abs_le.mpr hm
        · rw [Set.uIcc_of_ge (by linarith)] at hm
          rw [abs_of_neg (lt_of_not_ge hA)]
          exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      refine (hshift t y).trans ?_
      exact div_le_div_of_nonneg_right (by nlinarith [hK0]) (by positivity)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
    rw [Real.norm_eq_abs, show A - -A = 2 * A by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
    exact hi.trans_eq (by ring)
  have h2 : |B * (W0 (y - T) + W0 (y + T))| ≤ (2 * |B| * (2 * K0 * (1 + T ^ 2))) / (1 + y ^ 2) := by
    rw [abs_mul]
    have ha := hshift T y
    have hb : |W0 (y + T)| ≤ (2 * K0 * (1 + T ^ 2)) / (1 + y ^ 2) := by
      simpa [sub_neg_eq_add, neg_sq] using hshift (-T) y
    have hsum : |W0 (y - T) + W0 (y + T)| ≤ 2 * ((2 * K0 * (1 + T ^ 2)) / (1 + y ^ 2)) := by
      linarith [abs_add_le (W0 (y - T)) (W0 (y + T))]
    calc |B| * |W0 (y - T) + W0 (y + T)|
        ≤ |B| * (2 * ((2 * K0 * (1 + T ^ 2)) / (1 + y ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg B)
      _ = (2 * |B| * (2 * K0 * (1 + T ^ 2))) / (1 + y ^ 2) := by ring
  exact (abs_add_le _ _).trans (by rw [add_div]; linarith)

lemma continuous_WTest (A B T : ℝ) : Continuous (WTest A B T) := by
  unfold WTest
  have hprim : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, W0 v) :=
    intervalIntegral.continuous_primitive (fun u v => continuous_W0.intervalIntegrable u v) 0
  have h1 : Continuous (fun y : ℝ => ∫ t in (-A)..A, W0 (y - t)) := by
    have heq : (fun y : ℝ => ∫ t in (-A)..A, W0 (y - t)) =
        fun y => (∫ v in (0 : ℝ)..(y + A), W0 v) - (∫ v in (0 : ℝ)..(y - A), W0 v) := by
      ext y
      have hsh := intervalIntegral.integral_comp_sub_left W0 (a := -A) (b := A) y
      simp only [sub_neg_eq_add] at hsh
      rw [hsh]
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (continuous_W0.intervalIntegrable 0 (y - A))
        (continuous_W0.intervalIntegrable (y - A) (y + A))
      linarith
    rw [heq]
    exact (hprim.comp (continuous_id.add continuous_const)).sub
      (hprim.comp (continuous_id.sub continuous_const))
  exact h1.add (continuous_const.mul
    ((continuous_W0.comp (continuous_id.sub continuous_const)).add
     (continuous_W0.comp (continuous_id.add continuous_const))))

lemma integrable_WTest (A B T : ℝ) : Integrable (WTest A B T) := by
  obtain ⟨K, hK, hbd⟩ := WTest_decay A B T
  refine (integrable_inv_one_add_sq.const_mul K).mono' (continuous_WTest A B T).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  exact hbd y

private def fW0 (w : ℝ) : ℂ :=
  (Real.exp (|2 * Real.pi * w| - bG * (2 * Real.pi * w) ^ 2) : ℂ)

private lemma fW0_continuous : Continuous fW0 :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (((continuous_const.mul continuous_id).abs).sub
      (continuous_const.mul ((continuous_const.mul continuous_id).pow 2))))

private lemma fW0_integrable : Integrable fW0 := by
  have h1 := integrable_exp_abs_sub_bG_sq.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  exact Complex.ofRealCLM.integrable_comp h1

private lemma fourier_fW0 (y : ℝ) : 𝓕 fW0 y = (W0 y : ℂ) := by
  rw [Real.fourier_eq]
  have hch := Measure.integral_comp_mul_left
    (g := fun u : ℝ => (Real.exp (|u| - bG * u ^ 2) : ℂ) * Complex.exp (I * u * y))
    (-(2 * Real.pi))
  rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
    Complex.real_smul, Complex.ofReal_inv,
    show ((2 * Real.pi : ℝ) : ℂ)⁻¹ = 1 / (2 * Real.pi : ℂ) by push_cast; ring] at hch
  rw [W0_eq_complex_integral y, ← hch]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [fW0]
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have habs : |-(2 * Real.pi) * w| = |2 * Real.pi * w| := by rw [neg_mul, abs_neg]
  have hsq : (-(2 * Real.pi) * w) ^ 2 = (2 * Real.pi * w) ^ 2 := by ring
  rw [habs, hsq]
  congr 1
  congr 1
  push_cast; ring

lemma fourier_W0 (ξ : ℝ) :
    ∫ y : ℝ, (W0 y : ℂ) * Complex.exp (-I * ξ * y) = (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) := by
  have hfour_int : Integrable (𝓕 fW0) := by
    have hfun : 𝓕 fW0 = fun y => (W0 y : ℂ) := funext fourier_fW0
    rw [hfun]
    exact Complex.ofRealCLM.integrable_comp integrable_W0
  have hinv := fW0_continuous.fourierInv_fourier_eq fW0_integrable hfour_int
  have h1 := congrFun hinv (-(ξ / (2 * Real.pi)))
  have harg : 2 * Real.pi * (-(ξ / (2 * Real.pi))) = -ξ := by field_simp [Real.pi_ne_zero]
  have hfval : fW0 (-(ξ / (2 * Real.pi))) = (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) := by
    dsimp only [fW0]; rw [harg, abs_neg, neg_sq]
  rw [Real.fourierInv_eq, hfval] at h1
  rw [← h1]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [fourier_fW0 y, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  congr 1
  congr 1
  have hmul : 2 * Real.pi * (-(ξ / (2 * Real.pi)) * y) = -(ξ * y) := by
    field_simp [Real.pi_ne_zero]
  rw [hmul]
  push_cast
  ring

lemma fourier_WTest (A B T ξ : ℝ) :
    ∫ y : ℝ, (WTest A B T y : ℂ) * Complex.exp (-I * ξ * y) =
      ((Real.exp |ξ| * phiTest A B T ξ : ℝ) : ℂ) := by
  have hsh : ∀ c : ℝ, ∫ y : ℝ, (W0 (y - c) : ℂ) * Complex.exp (-I * ξ * y) =
      (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (-I * ξ * c) := fun c => by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => (W0 y : ℂ) * Complex.exp (-I * ξ * (y + c))) c
    have h2 : (fun y : ℝ => (W0 (y - c) : ℂ) * Complex.exp (-I * ξ * y)) =
        fun y => (W0 (y - c) : ℂ) * Complex.exp (-I * ξ * (((y - c : ℝ) : ℂ) + c)) := by
      ext y; congr 2; push_cast; ring
    rw [h2, h1]
    have h3 : (fun y : ℝ => (W0 y : ℂ) * Complex.exp (-I * ξ * (y + c))) =
        fun y => ((W0 y : ℂ) * Complex.exp (-I * ξ * y)) * Complex.exp (-I * ξ * c) := by
      ext y; rw [mul_add, Complex.exp_add]; ring
    rw [h3, MeasureTheory.integral_mul_const, fourier_W0]
  have hconv : ∫ y : ℝ, ((∫ t in (-A)..A, W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y) =
      (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) * ((∫ t in (-A)..A, Real.cos (ξ * t) : ℝ) : ℂ) := by
    have hprod_base : ∀ a b : ℝ, a ≤ b →
        ∫ y : ℝ, ((∫ t in a..b, W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y) =
          (Real.exp (|ξ| - bG * ξ ^ 2) : ℂ) * ∫ t in a..b, Complex.exp (-I * ξ * t) := by
      intro a b hab
      have hprod : Integrable (fun p : ℝ × ℝ => (W0 (p.1 - p.2) : ℂ) * Complex.exp (-I * ξ * p.1))
          (volume.prod (volume.restrict (Set.Ioc a b))) := by
        have hmeas : AEStronglyMeasurable
            (fun p : ℝ × ℝ => (W0 (p.1 - p.2) : ℂ) * Complex.exp (-I * ξ * p.1))
            (volume.prod (volume.restrict (Set.Ioc a b))) :=
          ((Complex.continuous_ofReal.comp (continuous_W0.comp (continuous_fst.sub continuous_snd))).mul
            (by fun_prop)).aestronglyMeasurable
        rw [MeasureTheory.integrable_prod_iff' hmeas]
        have hinner : ∀ t : ℝ, Integrable (fun y : ℝ => (W0 (y - t) : ℂ) * Complex.exp (-I * ξ * y)) :=
          fun t => (integrable_W0.comp_sub_right t).norm.mono'
            (Continuous.aestronglyMeasurable (by
              exact (Complex.continuous_ofReal.comp (continuous_W0.comp (continuous_id.sub continuous_const))).mul
                (by fun_prop))) (Eventually.of_forall fun y => by
              rw [norm_mul, Complex.norm_real, show -I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
        refine ⟨Eventually.of_forall hinner, ?_⟩
        have hconst : (fun t : ℝ => ∫ y : ℝ, ‖(W0 (y - t) : ℂ) * Complex.exp (-I * ξ * y)‖) =
            fun _ => ∫ y : ℝ, ‖W0 y‖ := by
          ext t
          have hnorm : (fun y : ℝ => ‖(W0 (y - t) : ℂ) * Complex.exp (-I * ξ * y)‖) =
              fun y => ‖W0 (y - t)‖ := by
            ext y
            rw [norm_mul, Complex.norm_real,
              show -I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hnorm]
          exact MeasureTheory.integral_sub_right_eq_self (fun y => ‖W0 y‖) t
        rw [hconst]
        exact integrableOn_const (by exact measure_Ioc_lt_top.ne)
      have hpull : (fun y : ℝ => ((∫ t in a..b, W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y)) =
          fun y => ∫ t in Set.Ioc a b, (W0 (y - t) : ℂ) * Complex.exp (-I * ξ * y) := by
        ext y
        rw [intervalIntegral.integral_of_le hab, ← integral_complex_ofReal, ← MeasureTheory.integral_mul_const]
      rw [hpull, MeasureTheory.integral_integral_swap hprod]
      simp_rw [hsh]
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hab]
    have hcexp_sym : ∀ c : ℝ, ∫ t in (-c)..c, Complex.exp (-I * ξ * t) =
        ((∫ t in (-c)..c, Real.cos (ξ * t) : ℝ) : ℂ) := fun c => by
      have hsp : (fun t : ℝ => Complex.exp (-I * ξ * t)) =
          fun t => ((Real.cos (ξ * t) : ℝ) : ℂ) - ((Real.sin (ξ * t) : ℝ) : ℂ) * I := by
        ext t
        rw [show -I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [hsp, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      have hodd : ∫ t in (-c)..c, Real.sin (ξ * t) = 0 := by
        have hc := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.sin (ξ * t)) (a := -c) (b := c)
        rw [neg_neg] at hc
        have heq : ∫ t in (-c)..c, Real.sin (ξ * -t) = -(∫ t in (-c)..c, Real.sin (ξ * t)) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun t _ => by rw [mul_neg, Real.sin_neg]
        linarith
      simp [hodd]
    by_cases hA : 0 ≤ A
    · rw [hprod_base (-A) A (by linarith), hcexp_sym A]
    · have hA' : A ≤ -A := by linarith
      have hsym1 : (fun y : ℝ => ((∫ t in (-A)..A, W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y)) =
          fun y => -(((∫ t in A..(-A), W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y)) := by
        ext y; rw [intervalIntegral.integral_symm A (-A)]; push_cast; ring
      rw [hsym1, MeasureTheory.integral_neg, hprod_base A (-A) hA',
        intervalIntegral.integral_symm (-A) A, hcexp_sym A]
      push_cast; ring
  unfold WTest
  have h1 : Integrable (fun y : ℝ => ((∫ t in (-A)..A, W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y)) := by
    have hdiff : (fun y : ℝ => ∫ t in (-A)..A, W0 (y - t)) =
        fun y => WTest A B T y - B * (W0 (y - T) + W0 (y + T)) := by
      ext y; unfold WTest; ring
    have hconv_W : Integrable (fun y : ℝ => ∫ t in (-A)..A, W0 (y - t)) := by
      rw [hdiff]
      exact (integrable_WTest A B T).sub
        (((integrable_W0.comp_sub_right T).add (integrable_W0.comp_add_right T)).const_mul B)
    have hconv_c : Continuous (fun y : ℝ => ∫ t in (-A)..A, W0 (y - t)) := by
      rw [hdiff]
      exact (continuous_WTest A B T).sub (continuous_const.mul
        ((continuous_W0.comp (continuous_id.sub continuous_const)).add
         (continuous_W0.comp (continuous_id.add continuous_const))))
    exact hconv_W.norm.mono' ((Complex.continuous_ofReal.comp hconv_c).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, show -I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have h2 : Integrable (fun y : ℝ => (W0 (y - T) : ℂ) * Complex.exp (-I * ξ * y)) :=
    (integrable_W0.comp_sub_right T).norm.mono'
      ((Complex.continuous_ofReal.comp (continuous_W0.comp (continuous_id.sub continuous_const))).mul
        (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, show -I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have h3 : Integrable (fun y : ℝ => (W0 (y + T) : ℂ) * Complex.exp (-I * ξ * y)) :=
    (integrable_W0.comp_add_right T).norm.mono'
      ((Complex.continuous_ofReal.comp (continuous_W0.comp (continuous_id.add continuous_const))).mul
        (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, show -I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hsplit : (fun y : ℝ => (((∫ t in (-A)..A, W0 (y - t)) + B * (W0 (y - T) + W0 (y + T)) : ℝ) : ℂ) *
      Complex.exp (-I * ξ * y)) =
      fun y => ((∫ t in (-A)..A, W0 (y - t) : ℝ) : ℂ) * Complex.exp (-I * ξ * y) +
        ((B : ℂ) * ((W0 (y - T) : ℂ) * Complex.exp (-I * ξ * y)) +
         (B : ℂ) * ((W0 (y + T) : ℂ) * Complex.exp (-I * ξ * y))) := by
    ext y; push_cast; ring
  have h23 : Integrable (fun y : ℝ =>
      (B : ℂ) * ((W0 (y - T) : ℂ) * Complex.exp (-I * ξ * y)) +
      (B : ℂ) * ((W0 (y + T) : ℂ) * Complex.exp (-I * ξ * y))) :=
    (h2.const_mul _).add (h3.const_mul _)
  rw [hsplit, MeasureTheory.integral_add h1 h23,
    MeasureTheory.integral_add (h2.const_mul _) (h3.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hconv, hsh T,
    show (fun y : ℝ => (W0 (y + T) : ℂ) * Complex.exp (-I * ξ * y)) =
      fun y => (W0 (y - -T) : ℂ) * Complex.exp (-I * ξ * y) by ext y; simp [sub_neg_eq_add],
    hsh (-T)]
  have hcos : Complex.exp (-I * ξ * T) + Complex.exp (-I * ξ * -T) = 2 * (Real.cos (ξ * T) : ℂ) := by
    rw [show -I * (ξ : ℂ) * (T : ℂ) = ((-(ξ * T) : ℝ) : ℂ) * I by push_cast; ring,
      show -I * (ξ : ℂ) * -(T : ℂ) = ((ξ * T : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos]
    ring
  unfold phiTest
  have hexp_sp : Real.exp (|ξ| - bG * ξ ^ 2) = Real.exp |ξ| * Real.exp (-bG * ξ ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring
  rw [hexp_sp]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_neg]
  linear_combination (Real.exp |ξ| : ℂ) * (Real.exp (-bG * ξ ^ 2) : ℂ) * (B : ℂ) * hcos

lemma continuous_lorentz {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Continuous (fun y : ℝ => c / (c ^ 2 + (y - x) ^ 2)) :=
  continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    fun y => (by positivity : (0 : ℝ) < c ^ 2 + (y - x) ^ 2).ne'

lemma integrable_lorentz {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (fun y : ℝ => c / (c ^ 2 + (y - x) ^ 2)) := by
  have h1 : Integrable (fun y : ℝ => (1 + ((1 / c) * (y - x)) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).comp_sub_right x
  refine (h1.const_mul (1 / c)).congr (Eventually.of_forall fun y => ?_)
  field_simp [hc.ne']

lemma cauchy_fourier {c : ℝ} (hc : 0 < c) (x ξ : ℝ) :
    (1 / (Real.pi : ℂ)) * ∫ y : ℝ, ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) =
      Complex.exp (I * ξ * x - (c * |ξ| : ℂ)) := by
  let f : ℝ → ℂ := fun u => (Real.exp (-c * |u|) : ℂ)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_int : Integrable f := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    have h2 : Integrable (fun u : ℝ => Real.exp (-c * |u|)) := by
      have hpos : IntegrableOn (fun u : ℝ => Real.exp (-c * |u|)) (Set.Ioi 0) :=
        h1.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
      have hneg : IntegrableOn (fun u : ℝ => Real.exp (-c * |u|)) (Set.Iic 0) := by
        have hm : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).measurableEmbedding
        have hpre : (fun u : ℝ => -u) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
          ext u; simp
        have hmap : IntegrableOn (fun u : ℝ => Real.exp (-c * |u|)) (Set.Iic 0) ↔
            IntegrableOn (fun u : ℝ => Real.exp (-c * |-u|)) (Set.Ici 0) := by
          conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
          rw [hm.integrableOn_map_iff, hpre]
          rfl
        rw [hmap, integrableOn_Ici_iff_integrableOn_Ioi]
        exact hpos.congr_fun (fun u _ => by rw [abs_neg]) measurableSet_Ioi
      have hun := hneg.union hpos
      rwa [Set.Iic_union_Ioi, MeasureTheory.integrableOn_univ] at hun
    exact Complex.ofRealCLM.integrable_comp h2
  have hfour_f : ∀ w : ℝ, 𝓕 f w = ((2 * c / (c ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_eq]
    have hinner_rew : (∫ v : ℝ, Real.fourierChar (-inner ℝ v w) • f v) =
        ∫ u : ℝ, Real.fourierChar (-(u * w)) • f u :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => by
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hinner_rew]
    have hsplit : (∫ u : ℝ, Real.fourierChar (-(u * w)) • f u) =
        (∫ u in Set.Iic (0 : ℝ), Real.fourierChar (-(u * w)) • f u) +
        (∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-(u * w)) • f u) := by
      have hint : Integrable (fun u : ℝ => Real.fourierChar (-(u * w)) • f u) :=
        hf_int.norm.mono' (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop))
          (Eventually.of_forall fun u => by
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul])
      rw [← Set.compl_Iic]
      exact (MeasureTheory.integral_add_compl measurableSet_Iic hint).symm
    have hIoi : ∀ α : ℝ,
        ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((-(c : ℂ) + (α : ℂ) * I) * (u : ℂ)) =
          1 / ((c : ℂ) - (α : ℂ) * I) := by
      intro α
      let z : ℂ := -(c : ℂ) + (α : ℂ) * I
      have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
      have hd : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (u : ℂ))) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
        exact (h1.cexp.div_const z).congr_deriv (by field_simp [hz0])
      have hint_z : IntegrableOn (fun u : ℝ => Complex.exp (z * (u : ℂ))) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
          (Continuous.aestronglyMeasurable (by fun_prop))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => by
            rw [Complex.norm_exp]; simp [z, Complex.mul_re]))
      have hlim : Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using (Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).div_const ‖z‖)
        filter_upwards with t
        rw [norm_div, Complex.norm_exp]; simp [z, Complex.mul_re]
      have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_z hlim
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub] at hev
      rw [hev]
      have hz0' : -(c : ℂ) + (α : ℂ) * I ≠ 0 := hz0
      have hne : (c : ℂ) - (α : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      dsimp [z]
      field_simp [hz0', hne]; ring
    have hpos : ∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-(u * w)) • f u =
        1 / ((c : ℂ) + (2 * Real.pi * w : ℂ) * I) := by
      have heq : ∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-(u * w)) • f u =
          ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((-(c : ℂ) + (-(2 * Real.pi * w) : ℝ) * I) * (u : ℂ)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        dsimp [f]
        rw [abs_of_pos hu, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [heq, hIoi (-(2 * Real.pi * w))]
      push_cast; ring_nf
    have hneg : ∫ u in Set.Iic (0 : ℝ), Real.fourierChar (-(u * w)) • f u =
        1 / ((c : ℂ) - (2 * Real.pi * w : ℂ) * I) := by
      have hc' := integral_comp_neg_Ioi 0 (fun u : ℝ => Real.fourierChar (-(u * w)) • f u)
      rw [neg_zero] at hc'
      rw [← hc']
      have heq : ∫ u in Set.Ioi (0 : ℝ), Real.fourierChar (-((-u) * w)) • f (-u) =
          ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((-(c : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) * (u : ℂ)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        dsimp [f]
        rw [abs_neg, abs_of_pos hu, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [heq, hIoi (2 * Real.pi * w)]
      push_cast; ring_nf
    rw [hsplit, hpos, hneg]
    have hd1 : (c : ℂ) - (2 * Real.pi * w : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hd2 : (c : ℂ) + (2 * Real.pi * w : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hd3 : (c : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 ≠ 0 := by
      have hr : (0 : ℝ) < c ^ 2 + (2 * Real.pi * w) ^ 2 := by positivity
      exact_mod_cast hr.ne'
    push_cast
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    linear_combination 2 * (c : ℂ) * (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 * Complex.I_sq
  have hfour_int : Integrable (𝓕 f) := by
    have hfun : 𝓕 f = fun w => ((2 * c / (c ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := funext hfour_f
    rw [hfun]
    have h1 : Integrable (fun w : ℝ => (1 + ((2 * Real.pi / c) * w) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity)
    have h2 : Integrable (fun w : ℝ => (2 / c) * (1 + ((2 * Real.pi / c) * w) ^ 2)⁻¹) :=
      h1.const_mul (2 / c)
    refine (Complex.ofRealCLM.integrable_comp h2).congr (Eventually.of_forall fun w => ?_)
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
    congr 1
    field_simp [hc.ne']
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hfour_int
  have hat := congrFun hinv ξ
  rw [Real.fourierInv_eq] at hat
  simp_rw [hfour_f] at hat
  dsimp [f] at hat
  have hch := Measure.integral_comp_mul_left
    (g := fun y : ℝ => ((2 * c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)), Complex.real_smul,
    Complex.ofReal_inv] at hch
  have hhat2 : (∫ v : ℝ, Real.fourierChar (inner ℝ v ξ) • ((2 * c / (c ^ 2 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, ((2 * c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) := by
    rw [← hch]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    congr 1; congr 1; push_cast; ring
  have hat' : (∫ v : ℝ, Real.fourierChar (inner ℝ v ξ) • ((2 * c / (c ^ 2 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) =
      (Real.exp (-c * |ξ|) : ℂ) := by
    simpa [RCLike.inner_apply, conj_trivial] using hat
  rw [hhat2] at hat'
  have hbase : (1 / (Real.pi : ℂ)) * ∫ y : ℝ, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) =
      (Real.exp (-c * |ξ|) : ℂ) := by
    have h2pull : (∫ y : ℝ, ((2 * c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) =
        2 * ∫ y : ℝ, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
    rw [h2pull] at hat'
    rw [← hat']
    set J : ℂ := ∫ y : ℝ, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)
    push_cast
    field_simp [Real.pi_ne_zero]
  have hsh := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * (y + x))) x
  have hrew : (fun y : ℝ => ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) =
      fun y => ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * (((y - x : ℝ) : ℂ) + x)) := by
    ext y; congr 2; push_cast; ring
  rw [hrew, hsh]
  have hfac : (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * (y + x))) =
      fun y => (((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) * Complex.exp (I * ξ * x) := by
    ext y; rw [mul_add, Complex.exp_add]; ring
  rw [hfac, MeasureTheory.integral_mul_const, ← mul_assoc, hbase,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma gaussK_eq_invFourier (x : ℝ) :
    (gaussK x : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ ξ : ℝ, (Real.exp (-bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x) := by
  have hb : (-(bG : ℂ)).re < 0 := by simp [bG_pos]
  have hq := integral_cexp_quadratic hb (I * (x : ℂ)) 0
  have hrew : (fun ξ : ℝ => (Real.exp (-bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x)) =
      fun ξ : ℝ => Complex.exp ((-(bG : ℂ)) * (ξ : ℂ) ^ 2 + (I * (x : ℂ)) * (ξ : ℂ) + 0) := by
    ext ξ; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrew, hq]
  have h1 : ((Real.pi : ℂ) / -(-(bG : ℂ))) ^ (1 / 2 : ℂ) =
      ((8 * Real.sqrt Real.pi / 3 : ℝ) : ℂ) := by
    rw [neg_neg, show (Real.pi : ℂ) / (bG : ℂ) = ((64 * Real.pi / 9 : ℝ) : ℂ) by
      unfold bG; push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show 64 * Real.pi / 9 = (8 / 3 : ℝ) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h2 : (0 : ℂ) - (I * (x : ℂ)) ^ 2 / (4 * -(bG : ℂ)) = ((-aG * x ^ 2 : ℝ) : ℂ) := by
    unfold aG bG
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rw [h1, h2, ← Complex.ofReal_exp]
  unfold gaussK
  have hp0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  push_cast
  rw [hpi]
  field_simp [hp0]
  norm_num

lemma re_ofReal_mul_cexp_I (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (I * (θ : ℂ))).re = r * Real.cos θ := by
  rw [mul_comm I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]

lemma poisson_W0_eq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (1 / Real.pi) * ∫ y : ℝ, W0 y * (c / (c ^ 2 + (y - x) ^ 2)) =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp ((1 - c) * |ξ| - bG * ξ ^ 2) * Real.cos (ξ * x) := by
  have hc_int := integrable_lorentz hc x
  have hc_cont := continuous_lorentz hc x
  have hprod : Integrable (fun p : ℝ × ℝ =>
      ((Real.exp (|p.2| - bG * p.2 ^ 2) : ℝ) : ℂ) * Complex.exp (I * p.2 * p.1) *
        ((c / (c ^ 2 + (p.1 - x) ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((Real.exp (|p.2| - bG * p.2 ^ 2) : ℝ) : ℂ) * Complex.exp (I * p.2 * p.1) *
          ((c / (c ^ 2 + (p.1 - x) ^ 2) : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)).mul
        (Complex.continuous_ofReal.comp (hc_cont.comp continuous_fst))
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (c / (c ^ 2 + (p.1 - x) ^ 2)) * Real.exp (|p.2| - bG * p.2 ^ 2)) (volume.prod volume) :=
      hc_int.mul_prod integrable_exp_abs_sub_bG_sq
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ c / (c ^ 2 + (p.1 - x) ^ 2)),
      show I * (p.2 : ℂ) * (p.1 : ℂ) = ((p.2 * p.1 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  have hcx : (((1 / Real.pi) * ∫ y : ℝ, W0 y * (c / (c ^ 2 + (y - x) ^ 2)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ξ : ℝ, (Real.exp ((1 - c) * |ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x) := by
    obtain ⟨K0, hK0, hbd0⟩ := W0_decay
    have hint_l : Integrable (fun y : ℝ => W0 y * (c / (c ^ 2 + (y - x) ^ 2))) :=
      (hc_int.const_mul K0).mono' (continuous_W0.mul hc_cont).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < c / (c ^ 2 + (y - x) ^ 2))]
          have hW : |W0 y| ≤ K0 := (hbd0 y).trans (div_le_self hK0 (by nlinarith [sq_nonneg y]))
          nlinarith [show 0 < c / (c ^ 2 + (y - x) ^ 2) by positivity])
    have hlhs : (((1 / Real.pi) * ∫ y : ℝ, W0 y * (c / (c ^ 2 + (y - x) ^ 2)) : ℝ) : ℂ) =
        (1 / (Real.pi : ℂ)) * ∫ y : ℝ, (W0 y : ℂ) * ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      simp [Complex.ofReal_div]
    rw [hlhs]
    have hrew : (fun y : ℝ => (W0 y : ℂ) * ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ)) =
        fun y : ℝ => (1 / (2 * Real.pi : ℂ)) *
          ∫ ξ : ℝ, ((Real.exp (|ξ| - bG * ξ ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) *
            ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) := by
      ext y
      rw [W0_eq_complex_integral y, mul_assoc, ← MeasureTheory.integral_mul_const]
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hprod]
    have hinner : ∀ ξ : ℝ,
        (1 / (Real.pi : ℂ)) *
          ∫ y : ℝ, ((Real.exp (|ξ| - bG * ξ ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) *
            ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) =
          (Real.exp ((1 - c) * |ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x) := by
      intro ξ
      have hp : (fun y : ℝ => ((Real.exp (|ξ| - bG * ξ ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y) *
          ((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ)) =
          fun y => ((Real.exp (|ξ| - bG * ξ ^ 2) : ℝ) : ℂ) *
            (((c / (c ^ 2 + (y - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * y)) := by
        ext y; ring
      rw [hp, MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (1 / (Real.pi : ℂ)), mul_assoc,
        cauchy_fourier hc x ξ,
        show Complex.exp (I * ξ * x - (c * |ξ| : ℂ)) =
          (Real.exp (-c * |ξ|) : ℂ) * Complex.exp (I * ξ * x) by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
        ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    rw [← mul_assoc, mul_comm (1 / (Real.pi : ℂ)), mul_assoc, ← MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall hinner)
  have hre_rhs := congrArg Complex.re hcx
  simp only [Complex.ofReal_re] at hre_rhs
  rw [hre_rhs]
  have hint_c : Integrable (fun ξ : ℝ => Real.exp ((1 - c) * |ξ| - bG * ξ ^ 2)) := by
    have h1 : Integrable (fun ξ : ℝ => Real.exp (-(bG / 2) * ξ ^ 2)) :=
      integrable_exp_neg_mul_sq (by unfold bG; norm_num)
    refine (h1.const_mul (Real.exp ((1 - c) ^ 2 / (2 * bG)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, add_comm]
    apply Real.exp_le_exp.mpr
    have hb2 : 0 < bG / 2 := by unfold bG; norm_num
    have hsq : 0 ≤ (bG / 2) * (|ξ| - (1 - c) / bG) ^ 2 := mul_nonneg hb2.le (sq_nonneg _)
    have hexp : (bG / 2) * (|ξ| - (1 - c) / bG) ^ 2 =
        (bG / 2) * ξ ^ 2 - (1 - c) * |ξ| + (1 - c) ^ 2 / (2 * bG) := by
      have hb0 : bG ≠ 0 := bG_pos.ne'
      rw [sub_sq, sq_abs]; field_simp [hb0]
    linarith
  have hint_cx : Integrable (fun ξ : ℝ =>
      (Real.exp ((1 - c) * |ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x)) :=
    hint_c.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [show (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; ring,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_cx]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.reCLM_apply]
  rw [show I * (ξ : ℂ) * (x : ℂ) = I * ((ξ * x : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul_cexp_I]

lemma poisson_W0_one (x : ℝ) :
    (1 / Real.pi) * ∫ y : ℝ, W0 y * (1 / (1 + (y - x) ^ 2)) = gaussK x := by
  have h := poisson_W0_eq (c := 1) zero_lt_one x
  simp only [one_pow, sub_self, zero_mul, zero_sub] at h
  rw [h]
  have h2 := congrArg Complex.re (gaussK_eq_invFourier x)
  simp only [Complex.ofReal_re] at h2
  rw [h2]
  have hint_cx : Integrable (fun ξ : ℝ => (Real.exp (-bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x)) :=
    (integrable_exp_neg_mul_sq bG_pos).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [show (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; ring,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_cx]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.reCLM_apply]
  rw [show I * (ξ : ℂ) * (x : ℂ) = I * ((ξ * x : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul_cexp_I]
  ring_nf

lemma poisson_gaussK_eq {c0 : ℝ} (hc0 : 0 < c0) (x : ℝ) :
    (1 / Real.pi) * ∫ t : ℝ, gaussK t * (c0 / (c0 ^ 2 + (t - x) ^ 2)) =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (-c0 * |ξ| - bG * ξ ^ 2) * Real.cos (ξ * x) := by
  have hc_int := integrable_lorentz hc0 x
  have hc_cont := continuous_lorentz hc0 x
  have hprod : Integrable (fun p : ℝ × ℝ =>
      ((Real.exp (-bG * p.2 ^ 2) : ℝ) : ℂ) * Complex.exp (I * p.2 * p.1) *
        ((c0 / (c0 ^ 2 + (p.1 - x) ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((Real.exp (-bG * p.2 ^ 2) : ℝ) : ℂ) * Complex.exp (I * p.2 * p.1) *
          ((c0 / (c0 ^ 2 + (p.1 - x) ^ 2) : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)).mul
        (Complex.continuous_ofReal.comp (hc_cont.comp continuous_fst))
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (c0 / (c0 ^ 2 + (p.1 - x) ^ 2)) * Real.exp (-bG * p.2 ^ 2)) (volume.prod volume) :=
      hc_int.mul_prod (integrable_exp_neg_mul_sq bG_pos)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ c0 / (c0 ^ 2 + (p.1 - x) ^ 2)),
      show I * (p.2 : ℂ) * (p.1 : ℂ) = ((p.2 * p.1 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  have hint_l : Integrable (fun t : ℝ => gaussK t * (c0 / (c0 ^ 2 + (t - x) ^ 2))) := by
    obtain ⟨K, hK, hbd⟩ := gaussK_mul_sq_bound
    exact (hc_int.const_mul K).mono' (continuous_gaussK.mul hc_cont).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (by positivity))]
        have hG : gaussK t ≤ K := (hbd t).trans (div_le_self hK (by nlinarith [sq_nonneg t]))
        nlinarith [show 0 < c0 / (c0 ^ 2 + (t - x) ^ 2) by positivity])
  have hcx : (((1 / Real.pi) * ∫ t : ℝ, gaussK t * (c0 / (c0 ^ 2 + (t - x) ^ 2)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ξ : ℝ, (Real.exp (-c0 * |ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x) := by
    have hlhs : (((1 / Real.pi) * ∫ t : ℝ, gaussK t * (c0 / (c0 ^ 2 + (t - x) ^ 2)) : ℝ) : ℂ) =
        (1 / (Real.pi : ℂ)) * ∫ t : ℝ, (gaussK t : ℂ) * ((c0 / (c0 ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      simp [Complex.ofReal_div]
    rw [hlhs]
    have hrew : (fun t : ℝ => (gaussK t : ℂ) * ((c0 / (c0 ^ 2 + (t - x) ^ 2) : ℝ) : ℂ)) =
        fun t : ℝ => (1 / (2 * Real.pi : ℂ)) *
          ∫ ξ : ℝ, ((Real.exp (-bG * ξ ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * t) *
            ((c0 / (c0 ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) := by
      ext t; rw [gaussK_eq_invFourier t, mul_assoc, ← MeasureTheory.integral_mul_const]
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hprod,
      ← mul_assoc, mul_comm (1 / (Real.pi : ℂ)), mul_assoc, ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hp : (fun t : ℝ => ((Real.exp (-bG * ξ ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * t) *
        ((c0 / (c0 ^ 2 + (t - x) ^ 2) : ℝ) : ℂ)) =
        fun t => ((Real.exp (-bG * ξ ^ 2) : ℝ) : ℂ) *
          (((c0 / (c0 ^ 2 + (t - x) ^ 2) : ℝ) : ℂ) * Complex.exp (I * ξ * t)) := by
      ext t; ring
    rw [hp, MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (1 / (Real.pi : ℂ)), mul_assoc,
      cauchy_fourier hc0 x ξ,
      show Complex.exp (I * ξ * x - (c0 * |ξ| : ℂ)) =
        (Real.exp (-c0 * |ξ|) : ℂ) * Complex.exp (I * ξ * x) by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hre := congrArg Complex.re hcx
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hint_cx : Integrable (fun ξ : ℝ => (Real.exp (-c0 * |ξ| - bG * ξ ^ 2) : ℂ) * Complex.exp (I * ξ * x)) :=
    (integrable_exp_neg_mul_sq bG_pos).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ]))
  rw [show (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; ring,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_cx]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.reCLM_apply]
  rw [show I * (ξ : ℂ) * (x : ℂ) = I * ((ξ * x : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul_cexp_I]

lemma poisson_W0_shift_eq_gaussK {c0 : ℝ} (hc0 : 0 < c0) (x : ℝ) :
    (1 / Real.pi) * ∫ y : ℝ, W0 y * ((c0 + 1) / ((c0 + 1) ^ 2 + (y - x) ^ 2)) =
      (1 / Real.pi) * ∫ t : ℝ, gaussK t * (c0 / (c0 ^ 2 + (t - x) ^ 2)) := by
  rw [poisson_W0_eq (by linarith : 0 < c0 + 1) x, poisson_gaussK_eq hc0 x]
  congr 2; ext ξ; congr 2; ring

lemma poisson_WTest_one {A : ℝ} (hA : 0 ≤ A) (B T x : ℝ) :
    (1 / Real.pi) * ∫ y : ℝ, WTest A B T y * (1 / (1 + (y - x) ^ 2)) = gTest A B T x := by
  have hc_int : Integrable (fun y : ℝ => 1 / (1 + (y - x) ^ 2)) := by
    simpa [one_pow] using integrable_lorentz zero_lt_one x
  have hc_cont : Continuous (fun y : ℝ => 1 / (1 + (y - x) ^ 2)) := by
    simpa [one_pow] using continuous_lorentz zero_lt_one x
  have hsh : ∀ c : ℝ,
      (1 / Real.pi) * ∫ y : ℝ, W0 (y - c) * (1 / (1 + (y - x) ^ 2)) = gaussK (x - c) := fun c => by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => W0 y * (1 / (1 + (y - (x - c)) ^ 2))) c
    have h2 : (fun y : ℝ => W0 (y - c) * (1 / (1 + (y - x) ^ 2))) =
        fun y => W0 (y - c) * (1 / (1 + ((y - c) - (x - c)) ^ 2)) := by
      ext y; congr 3; ring
    rw [h2, h1, poisson_W0_one]
  obtain ⟨K0, hK0, hbd0⟩ := W0_decay
  have hint_c : ∀ c : ℝ, Integrable (fun y : ℝ => W0 (y - c) * (1 / (1 + (y - x) ^ 2))) := fun c =>
    (hc_int.const_mul K0).mono'
      ((continuous_W0.comp (continuous_id.sub continuous_const)).mul hc_cont).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + (y - x) ^ 2))]
        have hW : |W0 (y - c)| ≤ K0 := (hbd0 _).trans (div_le_self hK0 (by nlinarith [sq_nonneg (y - c)]))
        nlinarith [show 0 < 1 / (1 + (y - x) ^ 2) by positivity])
  have hprod : Integrable (fun p : ℝ × ℝ => W0 (p.1 - p.2) * (1 / (1 + (p.1 - x) ^ 2)))
      (volume.prod (volume.restrict (Set.Ioc (-A) A))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => K0 * (1 / (1 + (p.1 - x) ^ 2)) * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Ioc (-A) A))) :=
      (hc_int.const_mul K0).mul_prod (integrableOn_const (by exact measure_Ioc_lt_top.ne))
    refine hdom.mono'
      ((continuous_W0.comp (continuous_fst.sub continuous_snd)).mul
        (hc_cont.comp continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + (p.1 - x) ^ 2)), mul_one]
        have hW : |W0 (p.1 - p.2)| ≤ K0 := (hbd0 _).trans (div_le_self hK0 (by nlinarith [sq_nonneg (p.1 - p.2)]))
        nlinarith [show 0 < 1 / (1 + (p.1 - x) ^ 2) by positivity])
  have hconv : (1 / Real.pi) * ∫ y : ℝ, (∫ t in (-A)..A, W0 (y - t)) * (1 / (1 + (y - x) ^ 2)) =
      ∫ t in (-A)..A, gaussK (x - t) := by
    have hrew : (∫ y : ℝ, (∫ t in (-A)..A, W0 (y - t)) * (1 / (1 + (y - x) ^ 2))) =
        ∫ y : ℝ, ∫ t in Set.Ioc (-A) A, W0 (y - t) * (1 / (1 + (y - x) ^ 2)) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), MeasureTheory.integral_mul_const])
    rw [hrew, MeasureTheory.integral_integral_swap hprod, ← MeasureTheory.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => hsh t
  have hconv_int : Integrable (fun y : ℝ => (∫ t in (-A)..A, W0 (y - t)) * (1 / (1 + (y - x) ^ 2))) :=
    hprod.integral_prod_left.congr (Eventually.of_forall fun y => by
      change (∫ t in Set.Ioc (-A) A, W0 (y - t) * (1 / (1 + (y - x) ^ 2))) =
        (∫ t in (-A)..A, W0 (y - t)) * (1 / (1 + (y - x) ^ 2))
      rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), MeasureTheory.integral_mul_const])
  unfold WTest gTest
  have hsp : (fun y : ℝ => ((∫ t in (-A)..A, W0 (y - t)) + B * (W0 (y - T) + W0 (y + T))) *
      (1 / (1 + (y - x) ^ 2))) =
      fun y => (∫ t in (-A)..A, W0 (y - t)) * (1 / (1 + (y - x) ^ 2)) +
        (B * (W0 (y - T) * (1 / (1 + (y - x) ^ 2))) + B * (W0 (y - -T) * (1 / (1 + (y - x) ^ 2)))) := by
    ext y; simp only [sub_neg_eq_add]; ring
  have hBsum : Integrable (fun y : ℝ =>
      B * (W0 (y - T) * (1 / (1 + (y - x) ^ 2))) + B * (W0 (y - -T) * (1 / (1 + (y - x) ^ 2)))) :=
    ((hint_c T).const_mul B).add ((hint_c (-T)).const_mul B)
  rw [hsp, MeasureTheory.integral_add hconv_int hBsum,
    MeasureTheory.integral_add ((hint_c T).const_mul B) ((hint_c (-T)).const_mul B),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, mul_add, mul_add,
    hconv, ← mul_assoc, mul_comm (1 / Real.pi) B, mul_assoc, hsh T,
    ← mul_assoc, mul_comm (1 / Real.pi) B, mul_assoc, hsh (-T)]
  simp only [sub_neg_eq_add]; ring

lemma poisson_WTest_shift_eq_gTest {A : ℝ} (hA : 0 ≤ A) (B T : ℝ) {c0 : ℝ} (hc0 : 0 < c0) :
    (1 / Real.pi) * ∫ y : ℝ, WTest A B T y * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) =
      (1 / Real.pi) * ∫ t : ℝ, gTest A B T t * (c0 / (c0 ^ 2 + t ^ 2)) := by
  have hc1 : 0 < c0 + 1 := by linarith
  have hL_int : ∀ {c : ℝ}, 0 < c → Integrable (fun y : ℝ => c / (c ^ 2 + y ^ 2)) := fun {c} hc => by
    simpa using integrable_lorentz hc 0
  have hL_cont : ∀ {c : ℝ}, 0 < c → Continuous (fun y : ℝ => c / (c ^ 2 + y ^ 2)) := fun {c} hc => by
    simpa using continuous_lorentz hc 0
  have hsh : ∀ s : ℝ,
      (1 / Real.pi) * ∫ y : ℝ, W0 (y - s) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) =
        (1 / Real.pi) * ∫ t : ℝ, gaussK (t - s) * (c0 / (c0 ^ 2 + t ^ 2)) := fun s => by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => W0 y * ((c0 + 1) / ((c0 + 1) ^ 2 + (y - (-s)) ^ 2))) s
    have h2 : (fun y : ℝ => W0 (y - s) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) =
        fun y => W0 (y - s) * ((c0 + 1) / ((c0 + 1) ^ 2 + ((y - s) - (-s)) ^ 2)) := by
      ext y; congr 3; ring
    have h3 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => gaussK t * (c0 / (c0 ^ 2 + (t - (-s)) ^ 2))) s
    have h4 : (fun t : ℝ => gaussK (t - s) * (c0 / (c0 ^ 2 + t ^ 2))) =
        fun t => gaussK (t - s) * (c0 / (c0 ^ 2 + ((t - s) - (-s)) ^ 2)) := by
      ext t; congr 3; ring
    rw [h2, h1, h4, h3, poisson_W0_shift_eq_gaussK hc0 (-s)]
  obtain ⟨K0, hK0, hbd0⟩ := W0_decay
  obtain ⟨KG, hKG, hbdG⟩ := gaussK_mul_sq_bound
  have hint_W : ∀ s : ℝ, Integrable (fun y : ℝ => W0 (y - s) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) := fun s =>
    ((hL_int hc1).const_mul K0).mono'
      ((continuous_W0.comp (continuous_id.sub continuous_const)).mul (hL_cont hc1)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))]
        have hW : |W0 (y - s)| ≤ K0 := (hbd0 _).trans (div_le_self hK0 (by nlinarith [sq_nonneg (y - s)]))
        nlinarith [show 0 < (c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2) by positivity])
  have hint_G : ∀ s : ℝ, Integrable (fun t : ℝ => gaussK (t - s) * (c0 / (c0 ^ 2 + t ^ 2))) := fun s =>
    ((hL_int hc0).const_mul KG).mono'
      ((continuous_gaussK.comp (continuous_id.sub continuous_const)).mul (hL_cont hc0)).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (by positivity))]
        have hG : gaussK (t - s) ≤ KG := (hbdG _).trans (div_le_self hKG (by nlinarith [sq_nonneg (t - s)]))
        nlinarith [show 0 < c0 / (c0 ^ 2 + t ^ 2) by positivity])
  have hprodW : Integrable (fun p : ℝ × ℝ => W0 (p.1 - p.2) * ((c0 + 1) / ((c0 + 1) ^ 2 + p.1 ^ 2)))
      (volume.prod (volume.restrict (Set.Ioc (-A) A))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => K0 * ((c0 + 1) / ((c0 + 1) ^ 2 + p.1 ^ 2)) * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Ioc (-A) A))) :=
      ((hL_int hc1).const_mul K0).mul_prod (integrableOn_const (by exact measure_Ioc_lt_top.ne))
    refine hdom.mono'
      ((continuous_W0.comp (continuous_fst.sub continuous_snd)).mul
        ((hL_cont hc1).comp continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (c0 + 1) / ((c0 + 1) ^ 2 + p.1 ^ 2)), mul_one]
        have hW : |W0 (p.1 - p.2)| ≤ K0 := (hbd0 _).trans (div_le_self hK0 (by nlinarith [sq_nonneg (p.1 - p.2)]))
        nlinarith [show 0 < (c0 + 1) / ((c0 + 1) ^ 2 + p.1 ^ 2) by positivity])
  have hprodG : Integrable (fun p : ℝ × ℝ => gaussK (p.1 - p.2) * (c0 / (c0 ^ 2 + p.1 ^ 2)))
      (volume.prod (volume.restrict (Set.Ioc (-A) A))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => KG * (c0 / (c0 ^ 2 + p.1 ^ 2)) * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Ioc (-A) A))) :=
      ((hL_int hc0).const_mul KG).mul_prod (integrableOn_const (by exact measure_Ioc_lt_top.ne))
    refine hdom.mono'
      ((continuous_gaussK.comp (continuous_fst.sub continuous_snd)).mul
        ((hL_cont hc0).comp continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (gaussK_nonneg _) (by positivity)), mul_one]
        have hG : gaussK (p.1 - p.2) ≤ KG := (hbdG _).trans (div_le_self hKG (by nlinarith [sq_nonneg (p.1 - p.2)]))
        nlinarith [show 0 < c0 / (c0 ^ 2 + p.1 ^ 2) by positivity])
  have hconv : (1 / Real.pi) * ∫ y : ℝ, (∫ s in (-A)..A, W0 (y - s)) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) =
      (1 / Real.pi) * ∫ t : ℝ, (∫ s in (-A)..A, gaussK (t - s)) * (c0 / (c0 ^ 2 + t ^ 2)) := by
    have hrW : (∫ y : ℝ, (∫ s in (-A)..A, W0 (y - s)) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) =
        ∫ y : ℝ, ∫ s in Set.Ioc (-A) A, W0 (y - s) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), MeasureTheory.integral_mul_const])
    have hrG : (∫ t : ℝ, (∫ s in (-A)..A, gaussK (t - s)) * (c0 / (c0 ^ 2 + t ^ 2))) =
        ∫ t : ℝ, ∫ s in Set.Ioc (-A) A, gaussK (t - s) * (c0 / (c0 ^ 2 + t ^ 2)) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), MeasureTheory.integral_mul_const])
    rw [hrW, hrG]
    rw [MeasureTheory.integral_integral_swap hprodW]
    conv_rhs => rw [MeasureTheory.integral_integral_swap hprodG]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ => hsh s
  have hconvW_int : Integrable (fun y : ℝ => (∫ s in (-A)..A, W0 (y - s)) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) :=
    hprodW.integral_prod_left.congr (Eventually.of_forall fun y => by
      change (∫ s in Set.Ioc (-A) A, W0 (y - s) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) =
        (∫ s in (-A)..A, W0 (y - s)) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))
      rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), MeasureTheory.integral_mul_const])
  have hconvG_int : Integrable (fun t : ℝ => (∫ s in (-A)..A, gaussK (t - s)) * (c0 / (c0 ^ 2 + t ^ 2))) :=
    hprodG.integral_prod_left.congr (Eventually.of_forall fun t => by
      change (∫ s in Set.Ioc (-A) A, gaussK (t - s) * (c0 / (c0 ^ 2 + t ^ 2))) =
        (∫ s in (-A)..A, gaussK (t - s)) * (c0 / (c0 ^ 2 + t ^ 2))
      rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), MeasureTheory.integral_mul_const])
  unfold WTest gTest
  have hspW : (fun y : ℝ => ((∫ s in (-A)..A, W0 (y - s)) + B * (W0 (y - T) + W0 (y + T))) *
      ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) =
      fun y => (∫ s in (-A)..A, W0 (y - s)) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)) +
        (B * (W0 (y - T) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) +
         B * (W0 (y - -T) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)))) := by
    ext y; simp only [sub_neg_eq_add]; ring
  have hspG : (fun t : ℝ => ((∫ s in (-A)..A, gaussK (t - s)) + B * (gaussK (t - T) + gaussK (t + T))) *
      (c0 / (c0 ^ 2 + t ^ 2))) =
      fun t => (∫ s in (-A)..A, gaussK (t - s)) * (c0 / (c0 ^ 2 + t ^ 2)) +
        (B * (gaussK (t - T) * (c0 / (c0 ^ 2 + t ^ 2))) +
         B * (gaussK (t - -T) * (c0 / (c0 ^ 2 + t ^ 2)))) := by
    ext t; simp only [sub_neg_eq_add]; ring
  have hBW : Integrable (fun y : ℝ =>
      B * (W0 (y - T) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2))) +
      B * (W0 (y - -T) * ((c0 + 1) / ((c0 + 1) ^ 2 + y ^ 2)))) :=
    ((hint_W T).const_mul B).add ((hint_W (-T)).const_mul B)
  have hBG : Integrable (fun t : ℝ =>
      B * (gaussK (t - T) * (c0 / (c0 ^ 2 + t ^ 2))) +
      B * (gaussK (t - -T) * (c0 / (c0 ^ 2 + t ^ 2)))) :=
    ((hint_G T).const_mul B).add ((hint_G (-T)).const_mul B)
  rw [hspW, hspG,
    MeasureTheory.integral_add hconvW_int hBW,
    MeasureTheory.integral_add ((hint_W T).const_mul B) ((hint_W (-T)).const_mul B),
    MeasureTheory.integral_add hconvG_int hBG,
    MeasureTheory.integral_add ((hint_G T).const_mul B) ((hint_G (-T)).const_mul B),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    mul_add, mul_add, mul_add, mul_add, hconv]
  have hT1 := congrArg (fun u => B * u) (hsh T)
  have hT2 := congrArg (fun u => B * u) (hsh (-T))
  linarith

lemma integral_WTest (A B T : ℝ) :
    ∫ y : ℝ, WTest A B T y = 2 * A + 2 * B := by
  have h := congrArg Complex.re (fourier_WTest A B T 0)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, abs_zero,
    Real.exp_zero, one_mul, phiTest_zero, Complex.ofReal_re] at h
  rw [integral_complex_ofReal] at h
  simpa using h

end

end AlpogeSameConductorSymZeroCountAux
