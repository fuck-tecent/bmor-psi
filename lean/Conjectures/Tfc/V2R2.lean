import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TfcV2R2Aux

open MeasureTheory Set
open scoped Pointwise

private lemma integral_scale_addHaar {N : ℕ} {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin N), g y ∂volume =
      r ^ N * ∫ u : EuclideanSpace ℝ (Fin N), g (r • u) ∂volume := by
  let X := EuclideanSpace ℝ (Fin N)
  have hdim : Module.finrank ℝ X = N := by simp [X]
  have hmap : Measure.map (fun y : X => r⁻¹ • y) (volume : Measure X) =
      ENNReal.ofReal (r ^ N) • (volume : Measure X) := by
    have h1 := Measure.map_addHaar_smul (volume : Measure X) (inv_ne_zero hr.ne')
    rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hr N)] at h1
    exact h1
  have hme : MeasurableEmbedding (fun y : X => r⁻¹ • y) :=
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne') (α := X)).measurableEmbedding
  have hint : ∫ u : X, g (r • u) ∂(Measure.map (fun y : X => r⁻¹ • y) volume) =
      ∫ y : X, g (r • (r⁻¹ • y)) ∂volume :=
    hme.integral_map _
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint
  have hcan : (fun y : X => g (r • (r⁻¹ • y))) = g := by
    funext y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hcan] at hint
  exact hint.symm

private lemma rpow_sub_one_lip {s r : ℝ} (hs : s < 0) (hr1 : (1 : ℝ) / 2 ≤ r) (hr2 : r ≤ 3 / 2) :
    |r ^ s - 1| ≤ (-s) * ((1 : ℝ) / 2) ^ (s - 1) * |r - 1| := by
  have hconv : Convex ℝ (Icc ((1 : ℝ) / 2) (3 / 2)) := convex_Icc _ _
  have hderiv : ∀ x ∈ Icc ((1 : ℝ) / 2) (3 / 2),
      HasDerivWithinAt (fun t : ℝ => t ^ s) (s * x ^ (s - 1)) (Icc ((1 : ℝ) / 2) (3 / 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx0)).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc ((1 : ℝ) / 2) (3 / 2),
      ‖s * x ^ (s - 1)‖ ≤ (-s) * ((1 : ℝ) / 2) ^ (s - 1) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hs,
        abs_of_pos (Real.rpow_pos_of_pos hxpos _)]
    have hpow : x ^ (s - 1) ≤ ((1 : ℝ) / 2) ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (show (1 : ℝ) ∈ Icc ((1 : ℝ) / 2) (3 / 2) by norm_num) ⟨hr1, hr2⟩
  simpa only [Real.one_rpow, Real.norm_eq_abs] using hmvt

end TfcV2R2Aux

open MeasureTheory Set
open scoped Pointwise

set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.V2R2 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let k := fun z : X => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))
      ∀ (β B : ℝ) (f : ℕ → X → ℝ) (j₀ : ℕ), (N : ℝ) < β → 0 < B →
        (∀ j ≥ j₀, Measurable (f j) ∧ ∀ y, 0 ≤ f j y ∧ f j y ≤ B * (1+‖y‖)^(-β)) →
        let err := fun j (x : X) =>
          |‖x‖^((N : ℝ)-α) * MeasureTheory.integral μ (fun y => k (x-y) * f j y)
            - A * MeasureTheory.integral μ (f j)|
        (∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), j₀ ≤ j → ∀ K : ℝ, 1 ≤ K → ∀ x : X, 2*K < ‖x‖ →
          err j x ≤ C * (K/‖x‖ + K^((N : ℝ)-β) + ‖x‖^((N : ℝ)-β))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ (j : ℕ), j₀ ≤ j → ∀ x : X, T ≤ ‖x‖ → err j x < ε)) := by
  intro N α hN hα hαN X μ A k β B f j₀ hβ hB hf err
  have hA_pos : 0 < A := by
    dsimp only [A]
    have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have h4 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hk_nonneg : ∀ z : X, 0 ≤ k z := by
    intro z; dsimp only [k]; split_ifs
    · exact le_rfl
    · positivity
  have hk_meas : Measurable k := by
    have heq : k = fun z : X => if z = 0 then (0 : ℝ) else
        A * Real.exp (Real.log ‖z‖ * (α - (N : ℝ))) := by
      funext z; dsimp only [k]; split_ifs with hz
      · rfl
      · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((Real.measurable_log.comp continuous_norm.measurable).mul measurable_const)))
  have hdim : Module.finrank ℝ X = N := by simp [X]
  have hNontriv : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; exact hN)
  have hk_loc : LocallyIntegrable k μ := by
    refine locallyIntegrable_of_norm_le_rpow (C := A) (α := (N : ℝ) - α)
      (by rw [hdim]; exact hN) (by rw [hdim]; linarith)
      (Filter.Eventually.of_forall fun z => ?_) hk_meas.aestronglyMeasurable
    dsimp only [k]
    split_ifs with hz
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < A * ‖z‖ ^ (α - (N : ℝ)))]
      have hexp : -((N : ℝ) - α) = α - (N : ℝ) := by ring
      rw [hexp]
  have henv_int : Integrable (fun y : X => (1 + ‖y‖) ^ (-β)) μ := by
    change Integrable (fun y : X => (1 + ‖y‖) ^ (-β)) (volume : Measure X)
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure X)) (f := fun r : ℝ => (1 + r) ^ (-β))]
    rw [hdim]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · have hcont : ContinuousOn (fun r : ℝ => r ^ (N - 1) • (1 + r) ^ (-β)) (Icc (0 : ℝ) 1) := by
        refine (continuous_pow (N - 1)).continuousOn.smul ?_
        refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
        intro r hr; left; linarith [hr.1]
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hdom : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 - β)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have hmeas_r : AEStronglyMeasurable (fun r : ℝ => r ^ (N - 1) • (1 + r) ^ (-β))
          (volume.restrict (Ioi 1)) := by
        refine ((continuous_pow (N - 1)).continuousOn.smul ?_).aestronglyMeasurable measurableSet_Ioi
        refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
        intro r hr; left; have : (1 : ℝ) < r := hr; linarith
      refine hdom.mono' hmeas_r ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 < r := hr
      have hr0 : 0 < r := by linarith
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hle : (1 + r) ^ (-β) ≤ r ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
      calc
        r ^ (N - 1) * (1 + r) ^ (-β) ≤ r ^ (N - 1) * r ^ (-β) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = r ^ ((N - 1 : ℕ) : ℝ) * r ^ (-β) := by rw [Real.rpow_natCast]
        _ = r ^ (((N - 1 : ℕ) : ℝ) + (-β)) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ ((N : ℝ) - 1 - β) := by
            congr 1
            rw [Nat.cast_sub hN, Nat.cast_one]
            ring
  have htail_int : Integrable (fun y : X => if 1 < ‖y‖ then ‖y‖ ^ (-β) else 0) μ := by
    have hmeas_t : Measurable (fun y : X => if 1 < ‖y‖ then ‖y‖ ^ (-β) else 0) := by
      have heq : (fun y : X => if 1 < ‖y‖ then ‖y‖ ^ (-β) else 0) =
          fun y : X => if 1 < ‖y‖ then Real.exp (Real.log ‖y‖ * (-β)) else 0 := by
        funext y; split_ifs with hy
        · rw [Real.rpow_def_of_pos (by linarith)]
        · rfl
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
        (Real.continuous_exp.measurable.comp
          ((Real.measurable_log.comp continuous_norm.measurable).mul measurable_const))
        measurable_const
    refine (henv_int.const_mul ((2 : ℝ) ^ β)).mono' hmeas_t.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    split_ifs with hy
    · have hy0 : 0 < ‖y‖ := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hle : (1 + ‖y‖) ^ (-β) ≥ (2 * ‖y‖) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hy0.le] at hle
      have h2can : (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 : ℝ) ^ β)
      calc
        ‖y‖ ^ (-β) = (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) * ‖y‖ ^ (-β) := by rw [h2can, one_mul]
        _ = (2 : ℝ) ^ β * ((2 : ℝ) ^ (-β) * ‖y‖ ^ (-β)) := by ring
        _ ≤ (2 : ℝ) ^ β * (1 + ‖y‖) ^ (-β) := hmul
    · rw [norm_zero]; positivity
  have hloc_int : Integrable (fun z : X => if ‖z‖ < (1 : ℝ) / 2 then k z else 0) μ := by
    have h1 : IntegrableOn k (Metric.ball (0 : X) ((1 : ℝ) / 2)) μ :=
      (hk_loc.integrableOn_isCompact (isCompact_closedBall (0 : X) ((1 : ℝ) / 2))).mono_set
        Metric.ball_subset_closedBall
    have h2 := h1.integrable_indicator Metric.isOpen_ball.measurableSet
    have heq : (Metric.ball (0 : X) ((1 : ℝ) / 2)).indicator k =
        fun z : X => if ‖z‖ < (1 : ℝ) / 2 then k z else 0 := by
      funext z; simp [Set.indicator, Metric.mem_ball, dist_zero_right]
    rwa [heq] at h2
  let I_env : ℝ := ∫ y : X, (1 + ‖y‖) ^ (-β) ∂μ
  let I_tail : ℝ := ∫ y : X, (if 1 < ‖y‖ then ‖y‖ ^ (-β) else 0) ∂μ
  let I_loc : ℝ := ∫ z : X, (if ‖z‖ < (1 : ℝ) / 2 then k z else 0) ∂μ
  let V_half : ℝ := (μ (Metric.ball (0 : X) ((1 : ℝ) / 2))).toReal
  have hI_env_nn : 0 ≤ I_env := integral_nonneg fun _ => by positivity
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun _ => by split_ifs <;> positivity
  have hI_loc_nn : 0 ≤ I_loc := by
    refine integral_nonneg fun z => ?_
    split_ifs
    · exact hk_nonneg z
    · exact le_rfl
  have hV_half_nn : 0 ≤ V_half := ENNReal.toReal_nonneg
  let M_mvt : ℝ := ((N : ℝ) - α) * ((1 : ℝ) / 2) ^ (α - (N : ℝ) - 1)
  have hM_nn : 0 ≤ M_mvt := mul_nonneg (by linarith) (by positivity)
  let C1 : ℝ := A * M_mvt * B * I_env
  let C2 : ℝ := A * ((2 : ℝ) ^ ((N : ℝ) - α) + 1) * B * I_tail
  let C3 : ℝ := B * (2 : ℝ) ^ β * (I_loc + A * V_half)
  let C : ℝ := 1 + C1 + C2 + C3
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hC3_nn : 0 ≤ C3 := by dsimp only [C3]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hmain_bd : ∀ (j : ℕ), j₀ ≤ j → ∀ K : ℝ, 1 ≤ K → ∀ x : X, 2 * K < ‖x‖ →
      err j x ≤ C * (K / ‖x‖ + K ^ ((N : ℝ) - β) + ‖x‖ ^ ((N : ℝ) - β)) := by
    intro j hj K hK x hx
    have hK_pos : 0 < K := by linarith
    have hx_pos : 0 < ‖x‖ := by linarith
    have hfj_int : Integrable (f j) μ := by
      refine (henv_int.const_mul B).mono' (hf j hj).1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ((hf j hj).2 y).1]
      exact ((hf j hj).2 y).2
    have htailK_int : Integrable (fun y : X => if K < ‖y‖ then ‖y‖ ^ (-β) else 0) μ := by
      have h1 : Integrable (fun y : X => (if 1 < ‖K⁻¹ • y‖ then ‖K⁻¹ • y‖ ^ (-β) else 0)) μ := by
        have hmap := Measure.map_addHaar_smul μ (inv_ne_zero hK_pos.ne')
        have hme := (Homeomorph.smulOfNeZero K⁻¹ (inv_ne_zero hK_pos.ne') (α := X)).measurableEmbedding
        have hi : Integrable (fun u : X => if 1 < ‖u‖ then ‖u‖ ^ (-β) else 0)
            (Measure.map (fun y : X => K⁻¹ • y) μ) := by
          rw [hmap]
          exact htail_int.smul_measure ENNReal.ofReal_ne_top
        exact (hme.integrable_map_iff.mp hi)
      refine (h1.const_mul (K ^ (-β))).congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos)]
      have hiff : 1 < K⁻¹ * ‖y‖ ↔ K < ‖y‖ := by
        rw [inv_mul_eq_div, one_lt_div hK_pos]
      by_cases hy : K < ‖y‖
      · rw [if_pos (hiff.mpr hy), if_pos hy, Real.mul_rpow (inv_pos.mpr hK_pos).le (norm_nonneg y),
            Real.inv_rpow hK_pos.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hK_pos _).ne', one_mul]
      · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy, mul_zero]
    have htailK_val : ∫ y : X, (if K < ‖y‖ then ‖y‖ ^ (-β) else 0) ∂μ = K ^ ((N : ℝ) - β) * I_tail := by
      rw [TfcV2R2Aux.integral_scale_addHaar hK_pos]
      have hfun : (fun u : X => if K < ‖K • u‖ then ‖K • u‖ ^ (-β) else 0) =
          fun u : X => K ^ (-β) * (if 1 < ‖u‖ then ‖u‖ ^ (-β) else 0) := by
        funext u
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hK_pos]
        have hiff : K < K * ‖u‖ ↔ 1 < ‖u‖ := by
          constructor
          · intro h; nlinarith
          · intro h; nlinarith
        by_cases hu : 1 < ‖u‖
        · rw [if_pos (hiff.mpr hu), if_pos hu, Real.mul_rpow hK_pos.le (norm_nonneg u)]
        · rw [if_neg (fun h => hu (hiff.mp h)), if_neg hu, mul_zero]
      rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast K N, ← Real.rpow_add hK_pos]
      rfl
    have hball_k_int : Integrable (fun y : X => if ‖x - y‖ < ‖x‖ / 2 then k (x - y) else 0) μ := by
      have h1 : IntegrableOn k (Metric.ball (0 : X) (‖x‖ / 2)) μ :=
        (hk_loc.integrableOn_isCompact (isCompact_closedBall (0 : X) (‖x‖ / 2))).mono_set
          Metric.ball_subset_closedBall
      have h2 := (h1.integrable_indicator Metric.isOpen_ball.measurableSet).comp_sub_left x
      have heq : (fun y : X => (Metric.ball (0 : X) (‖x‖ / 2)).indicator k (x - y)) =
          fun y : X => if ‖x - y‖ < ‖x‖ / 2 then k (x - y) else 0 := by
        funext y; simp [Set.indicator, Metric.mem_ball, dist_zero_right]
      rwa [heq] at h2
    have hball_k_val : ∫ y : X, (if ‖x - y‖ < ‖x‖ / 2 then k (x - y) else 0) ∂μ = ‖x‖ ^ α * I_loc := by
      rw [MeasureTheory.integral_sub_left_eq_self (fun z : X => if ‖z‖ < ‖x‖ / 2 then k z else 0) μ x,
          TfcV2R2Aux.integral_scale_addHaar hx_pos]
      have hfun : (fun u : X => if ‖‖x‖ • u‖ < ‖x‖ / 2 then k (‖x‖ • u) else 0) =
          fun u : X => ‖x‖ ^ (α - (N : ℝ)) * (if ‖u‖ < (1 : ℝ) / 2 then k u else 0) := by
        funext u
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos]
        have hiff : ‖x‖ * ‖u‖ < ‖x‖ / 2 ↔ ‖u‖ < (1 : ℝ) / 2 := by
          constructor
          · intro h; nlinarith
          · intro h; nlinarith
        by_cases hu : ‖u‖ < (1 : ℝ) / 2
        · rw [if_pos (hiff.mpr hu), if_pos hu]
          dsimp only [k]
          by_cases hu0 : u = 0
          · subst hu0; simp
          · have hsu0 : ‖x‖ • u ≠ 0 := smul_ne_zero hx_pos.ne' hu0
            rw [if_neg hsu0, if_neg hu0, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos,
                Real.mul_rpow hx_pos.le (norm_nonneg u)]
            ring
        · rw [if_neg (fun h => hu (hiff.mp h)), if_neg hu, mul_zero]
      rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast ‖x‖ N, ← Real.rpow_add hx_pos]
      have hexp : (N : ℝ) + (α - (N : ℝ)) = α := by ring
      rw [hexp]
    have hball_1_int : Integrable (fun y : X => if ‖x - y‖ < ‖x‖ / 2 then (1 : ℝ) else 0) μ := by
      have h1 : Integrable ((Metric.ball (0 : X) (‖x‖ / 2)).indicator (fun _ : X => (1 : ℝ))) μ := by
        rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact integrableOn_const (hs := measure_ball_lt_top.ne)
      have h2 := h1.comp_sub_left x
      have heq : (fun y : X => (Metric.ball (0 : X) (‖x‖ / 2)).indicator (fun _ => (1 : ℝ)) (x - y)) =
          fun y : X => if ‖x - y‖ < ‖x‖ / 2 then (1 : ℝ) else 0 := by
        funext y; simp [Set.indicator, Metric.mem_ball, dist_zero_right]
      rwa [heq] at h2
    have hball_1_val : ∫ y : X, (if ‖x - y‖ < ‖x‖ / 2 then (1 : ℝ) else 0) ∂μ = ‖x‖ ^ N * V_half := by
      rw [MeasureTheory.integral_sub_left_eq_self (fun z : X => if ‖z‖ < ‖x‖ / 2 then (1 : ℝ) else 0) μ x]
      have heq : (fun z : X => if ‖z‖ < ‖x‖ / 2 then (1 : ℝ) else 0) =
          (Metric.ball (0 : X) (‖x‖ / 2)).indicator (fun _ => (1 : ℝ)) := by
        funext z; simp [Set.indicator, Metric.mem_ball, dist_zero_right]
      rw [heq, integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
      have hset : Metric.ball (0 : X) (‖x‖ / 2) = ‖x‖ • Metric.ball (0 : X) ((1 : ℝ) / 2) := by
        ext z
        simp only [Metric.mem_ball, dist_zero_right, mem_smul_set]
        constructor
        · intro hz
          refine ⟨‖x‖⁻¹ • z, ?_, by rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_eq_div,
              div_lt_iff₀ hx_pos]
          linarith
        · rintro ⟨u, hu, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos]
          nlinarith
      rw [hset, measureReal_def, Measure.addHaar_smul_of_nonneg μ hx_pos.le, hdim,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hkf_int : Integrable (fun y : X => k (x - y) * f j y) μ := by
      let dom : X → ℝ := fun y =>
        B * (if ‖x - y‖ < ‖x‖ / 2 then k (x - y) else 0) +
        (A * (‖x‖ / 2) ^ (α - (N : ℝ))) * f j y
      have hdom_int : Integrable dom μ :=
        (hball_k_int.const_mul B).add (hfj_int.const_mul _)
      have hmeas_kf : Measurable (fun y : X => k (x - y) * f j y) :=
        (hk_meas.comp (measurable_const.sub measurable_id)).mul (hf j hj).1
      refine hdom_int.mono' hmeas_kf.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      have hfy_nn : 0 ≤ f j y := ((hf j hj).2 y).1
      have hfy_le_B : f j y ≤ B := by
        have h1 : (1 + ‖y‖) ^ (-β) ≤ 1 := by
          have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
        exact (((hf j hj).2 y).2).trans (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk_nonneg _) hfy_nn)]
      dsimp only [dom]
      by_cases hxy : ‖x - y‖ < ‖x‖ / 2
      · rw [if_pos hxy]
        have h1 : k (x - y) * f j y ≤ B * k (x - y) := by
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left hfy_le_B (hk_nonneg _)
        have h2 : 0 ≤ A * (‖x‖ / 2) ^ (α - (N : ℝ)) * f j y := by positivity
        linarith
      · push Not at hxy
        rw [if_neg (not_lt.mpr hxy), mul_zero, zero_add]
        have hxy0 : x - y ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hxy; linarith
        have hk_le : k (x - y) ≤ A * (‖x‖ / 2) ^ (α - (N : ℝ)) := by
          dsimp only [k]
          rw [if_neg hxy0]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)) hA_pos.le
        exact mul_le_mul_of_nonneg_right hk_le hfy_nn
    have herr_rew : ‖x‖ ^ ((N : ℝ) - α) * ∫ y : X, k (x - y) * f j y ∂μ - A * ∫ y : X, f j y ∂μ =
        ∫ y : X, (‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A) * f j y ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hkf_int.const_mul _) (hfj_int.const_mul _)]
      congr 1; funext y; ring
    have hdiff_int : Integrable (fun y : X => (‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A) * f j y) μ := by
      have h1 := (hkf_int.const_mul (‖x‖ ^ ((N : ℝ) - α))).sub (hfj_int.const_mul A)
      exact h1.congr (Filter.Eventually.of_forall fun y => by
        change ‖x‖ ^ ((N : ℝ) - α) * (k (x - y) * f j y) - A * f j y = _
        ring)
    let g1 : X → ℝ := fun y => (A * M_mvt * B * (K / ‖x‖)) * (1 + ‖y‖) ^ (-β)
    let g2 : X → ℝ := fun y => (A * ((2 : ℝ) ^ ((N : ℝ) - α) + 1) * B) * (if K < ‖y‖ then ‖y‖ ^ (-β) else 0)
    let g3 : X → ℝ := fun y =>
      (B * (2 : ℝ) ^ β * ‖x‖ ^ (-β)) *
        (‖x‖ ^ ((N : ℝ) - α) * (if ‖x - y‖ < ‖x‖ / 2 then k (x - y) else 0) +
         A * (if ‖x - y‖ < ‖x‖ / 2 then (1 : ℝ) else 0))
    have hg1_int : Integrable g1 μ := henv_int.const_mul _
    have hg2_int : Integrable g2 μ := htailK_int.const_mul _
    have hg3_int : Integrable g3 μ :=
      ((hball_k_int.const_mul _).add (hball_1_int.const_mul _)).const_mul _
    have hg1_nn : ∀ y : X, 0 ≤ g1 y := fun y => by dsimp only [g1]; positivity
    have hg2_nn : ∀ y : X, 0 ≤ g2 y := fun y => by dsimp only [g2]; split_ifs <;> positivity
    have hg3_nn : ∀ y : X, 0 ≤ g3 y := fun y => by
      dsimp only [g3]
      refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg hA_pos.le ?_))
      · split_ifs <;> [exact hk_nonneg _; exact le_rfl]
      · split_ifs <;> norm_num
    have hpt : ∀ y : X, ‖(‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A) * f j y‖ ≤ g1 y + g2 y + g3 y := by
      intro y
      have hfy_nn : 0 ≤ f j y := ((hf j hj).2 y).1
      have hfy_bd : f j y ≤ B * (1 + ‖y‖) ^ (-β) := ((hf j hj).2 y).2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfy_nn]
      by_cases hyK : ‖y‖ ≤ K
      · have hxy_lo : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
          linarith
        have hxy_hi : ‖x - y‖ ≤ 3 * ‖x‖ / 2 := by
          have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          linarith
        have hxy0 : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hxy_lo; linarith
        let r : ℝ := ‖x - y‖ / ‖x‖
        have hr1 : (1 : ℝ) / 2 ≤ r := by dsimp only [r]; rw [div_le_div_iff₀ (by norm_num) hx_pos]; linarith
        have hr2 : r ≤ 3 / 2 := by dsimp only [r]; rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith
        have hr_sub : |r - 1| ≤ K / ‖x‖ := by
          have hrew : r - 1 = (‖x - y‖ - ‖x‖) / ‖x‖ := by dsimp only [r]; field_simp [hx_pos.ne']
          rw [hrew, abs_div, abs_of_pos hx_pos]
          exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le (x - y) x).trans (by simpa [sub_sub_cancel_left, norm_neg] using hyK)) hx_pos.le
        have hk_eq : ‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A = A * (r ^ (α - (N : ℝ)) - 1) := by
          dsimp only [k, r]
          rw [if_neg hxy0, Real.div_rpow (norm_nonneg _) hx_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hx_pos.le]
          have hexp : -(α - (N : ℝ)) = (N : ℝ) - α := by ring
          rw [hexp]
          ring
        have hlip : |r ^ (α - (N : ℝ)) - 1| ≤ M_mvt * (K / ‖x‖) := by
          have h1 := TfcV2R2Aux.rpow_sub_one_lip (s := α - (N : ℝ)) (by linarith) hr1 hr2
          have h2 : -(α - (N : ℝ)) * ((1 : ℝ) / 2) ^ (α - (N : ℝ) - 1) = M_mvt := by
            dsimp only [M_mvt]; ring
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hr_sub hM_nn)
        have h1 : |‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A| * f j y ≤ g1 y := by
          rw [hk_eq, abs_mul, abs_of_pos hA_pos]
          dsimp only [g1]
          calc
            A * |r ^ (α - (N : ℝ)) - 1| * f j y
                ≤ A * (M_mvt * (K / ‖x‖)) * (B * (1 + ‖y‖) ^ (-β)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hlip hA_pos.le) hfy_bd hfy_nn
                    (by positivity)
            _ = A * M_mvt * B * (K / ‖x‖) * (1 + ‖y‖) ^ (-β) := by ring
        linarith [hg2_nn y, hg3_nn y]
      · push Not at hyK
        by_cases hxy : ‖x - y‖ < ‖x‖ / 2
        · have hy_hi : ‖x‖ / 2 < ‖y‖ := by
            have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
            linarith
          have hfy_x : f j y ≤ B * (2 : ℝ) ^ β * ‖x‖ ^ (-β) := by
            have h1 : (1 + ‖y‖) ^ (-β) ≤ (‖x‖ / 2) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
            have h2 : (‖x‖ / 2) ^ (-β) = (2 : ℝ) ^ β * ‖x‖ ^ (-β) := by
              rw [Real.div_rpow hx_pos.le (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
            calc
              f j y ≤ B * (1 + ‖y‖) ^ (-β) := hfy_bd
              _ ≤ B * ((2 : ℝ) ^ β * ‖x‖ ^ (-β)) := by
                    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hB.le
              _ = B * (2 : ℝ) ^ β * ‖x‖ ^ (-β) := by ring
          have hker_tri : |‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A| ≤
              ‖x‖ ^ ((N : ℝ) - α) * k (x - y) + A := by
            have htri := abs_sub (‖x‖ ^ ((N : ℝ) - α) * k (x - y)) A
            rw [abs_of_nonneg (mul_nonneg (by positivity) (hk_nonneg _)), abs_of_pos hA_pos] at htri
            exact htri
          have h3 : |‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A| * f j y ≤ g3 y := by
            dsimp only [g3]
            rw [if_pos hxy, if_pos hxy, mul_one, mul_comm (B * (2 : ℝ) ^ β * ‖x‖ ^ (-β))]
            exact mul_le_mul hker_tri hfy_x hfy_nn (by positivity)
          linarith [hg1_nn y, hg2_nn y]
        · push Not at hxy
          have hxy0 : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hxy; linarith
          have hk_ub : ‖x‖ ^ ((N : ℝ) - α) * k (x - y) ≤ A * (2 : ℝ) ^ ((N : ℝ) - α) := by
            dsimp only [k]
            rw [if_neg hxy0]
            have h1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖x‖ / 2) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
            have h2 : (‖x‖ / 2) ^ (α - (N : ℝ)) = ‖x‖ ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - α) := by
              rw [Real.div_rpow hx_pos.le (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; ring
            have hcan : ‖x‖ ^ ((N : ℝ) - α) * ‖x‖ ^ (α - (N : ℝ)) = 1 := by
              rw [← Real.rpow_add hx_pos]; simp
            calc
              ‖x‖ ^ ((N : ℝ) - α) * (A * ‖x - y‖ ^ (α - (N : ℝ)))
                  ≤ ‖x‖ ^ ((N : ℝ) - α) * (A * (‖x‖ ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - α))) := by
                    rw [← h2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA_pos.le) (by positivity)
              _ = A * (‖x‖ ^ ((N : ℝ) - α) * ‖x‖ ^ (α - (N : ℝ))) * (2 : ℝ) ^ ((N : ℝ) - α) := by ring
              _ = A * (2 : ℝ) ^ ((N : ℝ) - α) := by rw [hcan, mul_one]
          have hker_tri : |‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A| ≤
              A * ((2 : ℝ) ^ ((N : ℝ) - α) + 1) := by
            have htri := abs_sub (‖x‖ ^ ((N : ℝ) - α) * k (x - y)) A
            rw [abs_of_nonneg (mul_nonneg (by positivity) (hk_nonneg _)), abs_of_pos hA_pos] at htri
            linarith
          have hfy_y : f j y ≤ B * ‖y‖ ^ (-β) := by
            have h1 : (1 + ‖y‖) ^ (-β) ≤ ‖y‖ ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
            exact hfy_bd.trans (mul_le_mul_of_nonneg_left h1 hB.le)
          have h2 : |‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A| * f j y ≤ g2 y := by
            dsimp only [g2]
            rw [if_pos hyK]
            calc
              |‖x‖ ^ ((N : ℝ) - α) * k (x - y) - A| * f j y
                  ≤ (A * ((2 : ℝ) ^ ((N : ℝ) - α) + 1)) * (B * ‖y‖ ^ (-β)) :=
                    mul_le_mul hker_tri hfy_y hfy_nn (by positivity)
              _ = A * ((2 : ℝ) ^ ((N : ℝ) - α) + 1) * B * ‖y‖ ^ (-β) := by ring
          linarith [hg1_nn y, hg3_nn y]
    have hint_g1 : ∫ y : X, g1 y ∂μ = C1 * (K / ‖x‖) := by
      dsimp only [g1, C1, I_env]; rw [integral_const_mul]; ring
    have hint_g2 : ∫ y : X, g2 y ∂μ = C2 * K ^ ((N : ℝ) - β) := by
      dsimp only [g2, C2]; rw [integral_const_mul, htailK_val]; ring
    have hint_g3 : ∫ y : X, g3 y ∂μ = C3 * ‖x‖ ^ ((N : ℝ) - β) := by
      dsimp only [g3, C3]
      rw [integral_const_mul, integral_add (hball_k_int.const_mul _) (hball_1_int.const_mul _),
          integral_const_mul, integral_const_mul, hball_k_val, hball_1_val]
      have hxN : ‖x‖ ^ ((N : ℝ) - α) * ‖x‖ ^ α = ‖x‖ ^ (N : ℝ) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hx_comb : ‖x‖ ^ (-β) * ‖x‖ ^ (N : ℝ) = ‖x‖ ^ ((N : ℝ) - β) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hx_nat : ‖x‖ ^ N = ‖x‖ ^ (N : ℝ) := (Real.rpow_natCast ‖x‖ N).symm
      calc
        B * (2 : ℝ) ^ β * ‖x‖ ^ (-β) * (‖x‖ ^ ((N : ℝ) - α) * (‖x‖ ^ α * I_loc) + A * (‖x‖ ^ N * V_half))
            = B * (2 : ℝ) ^ β * (‖x‖ ^ (-β) * ‖x‖ ^ (N : ℝ)) * (I_loc + A * V_half) := by
              rw [← mul_assoc (‖x‖ ^ ((N : ℝ) - α)), hxN, hx_nat]; ring
        _ = B * (2 : ℝ) ^ β * (I_loc + A * V_half) * ‖x‖ ^ ((N : ℝ) - β) := by
              rw [hx_comb]; ring
    have herr_le : err j x ≤ ∫ y : X, (g1 y + g2 y + g3 y) ∂μ := by
      dsimp only [err]
      rw [herr_rew]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hdiff_int.norm ((hg1_int.add hg2_int).add hg3_int) hpt)
    have hsum_int : ∫ y : X, (g1 y + g2 y + g3 y) ∂μ =
        C1 * (K / ‖x‖) + C2 * K ^ ((N : ℝ) - β) + C3 * ‖x‖ ^ ((N : ℝ) - β) := by
      have h12 : Integrable (fun y : X => g1 y + g2 y) μ := hg1_int.add hg2_int
      rw [integral_add h12 hg3_int, integral_add hg1_int hg2_int,
          hint_g1, hint_g2, hint_g3]
    rw [hsum_int] at herr_le
    have hK_div_nn : 0 ≤ K / ‖x‖ := by positivity
    have hK_pow_nn : 0 ≤ K ^ ((N : ℝ) - β) := by positivity
    have hx_pow_nn : 0 ≤ ‖x‖ ^ ((N : ℝ) - β) := by positivity
    have hC1_le : C1 ≤ C := by dsimp only [C]; linarith
    have hC2_le : C2 ≤ C := by dsimp only [C]; linarith
    have hC3_le : C3 ≤ C := by dsimp only [C]; linarith
    have h1 : C1 * (K / ‖x‖) ≤ C * (K / ‖x‖) := mul_le_mul_of_nonneg_right hC1_le hK_div_nn
    have h2 : C2 * K ^ ((N : ℝ) - β) ≤ C * K ^ ((N : ℝ) - β) := mul_le_mul_of_nonneg_right hC2_le hK_pow_nn
    have h3 : C3 * ‖x‖ ^ ((N : ℝ) - β) ≤ C * ‖x‖ ^ ((N : ℝ) - β) := mul_le_mul_of_nonneg_right hC3_le hx_pow_nn
    linarith
  refine ⟨⟨C, hC_pos, hmain_bd⟩, fun ε hε => ?_⟩
  have hβN : 0 < β - (N : ℝ) := by linarith
  let K : ℝ := max 1 ((3 * C / ε) ^ (1 / (β - (N : ℝ))) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hK_gt : (3 * C / ε) ^ (1 / (β - (N : ℝ))) < K := by
    have hle := le_max_right (1 : ℝ) ((3 * C / ε) ^ (1 / (β - (N : ℝ))) + 1)
    linarith
  have hK_pow : C * K ^ ((N : ℝ) - β) < ε / 3 := by
    have h1 : 3 * C / ε < K ^ (β - (N : ℝ)) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hK_gt hβN
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβN.ne', Real.rpow_one] at hpow
      exact hpow
    have h2 : K ^ ((N : ℝ) - β) = (K ^ (β - (N : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hK_pos.le]; congr 1; ring
    rw [h2, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hK_pos _)]
    have h3 : 3 * C < ε * K ^ (β - (N : ℝ)) := by
      rw [div_lt_iff₀ hε] at h1
      linarith
    linarith
  let T : ℝ := max (2 * K + 1) (3 * C * K / ε + 1)
  refine ⟨T, fun j hj x hxT => ?_⟩
  have h2K : 2 * K < ‖x‖ := by
    have h1 := le_max_left (2 * K + 1) (3 * C * K / ε + 1)
    linarith
  have hx_gt_K : K ≤ ‖x‖ := by linarith
  have hKx : C * (K / ‖x‖) < ε / 3 := by
    have h1 : 3 * C * K / ε < ‖x‖ := by
      have hle := le_max_right (2 * K + 1) (3 * C * K / ε + 1)
      linarith
    have hx0 : 0 < ‖x‖ := by linarith
    rw [div_lt_iff₀ hε] at h1
    rw [mul_div_assoc', div_lt_iff₀ hx0]
    linarith
  have hx_pow : C * ‖x‖ ^ ((N : ℝ) - β) ≤ C * K ^ ((N : ℝ) - β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hK_pos hx_gt_K (by linarith)) hC_pos.le
  have hbd := hmain_bd j hj K hK1 x h2K
  linarith
