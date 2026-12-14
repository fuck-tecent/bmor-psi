import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace TfcTf128Aux

abbrev X3 := EuclideanSpace ℝ (Fin 3)

def velSource (f : ℝ → ℝ) (C U : ℝ) : ℝ :=
  C * ∫ v : X3, f (‖v‖ ^ (2 : ℕ) / 2 - U)

lemma f_nonneg_of_spec {f : ℝ → ℝ} (hf_pos : ∀ e < 0, 0 < f e) (hf_zero : ∀ e, 0 ≤ e → f e = 0)
    (e : ℝ) : 0 ≤ f e := by
  by_cases he : e < 0
  · exact (hf_pos e he).le
  · rw [hf_zero e (not_lt.mp he)]

lemma velSource_eq_zero_of_nonpos {f : ℝ → ℝ} {C U : ℝ}
    (hf_zero : ∀ e, 0 ≤ e → f e = 0) (hU : U ≤ 0) :
    velSource f C U = 0 := by
  unfold velSource
  have h0 : (fun v : X3 => f (‖v‖ ^ (2 : ℕ) / 2 - U)) = fun _ => 0 := by
    ext v
    exact hf_zero _ (by nlinarith [sq_nonneg ‖v‖])
  rw [h0, integral_zero, mul_zero]

lemma continuous_velSource {f : ℝ → ℝ} {C : ℝ} (hf_cont : Continuous f)
    (hf_zero : ∀ e, 0 ≤ e → f e = 0) :
    Continuous (velSource f C) := by
  unfold velSource
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun U₀ => ?_)
  let M_U : ℝ := max (U₀ + 1) 1
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := Real.sqrt (2 * M_U) + 1
  have hR_pos : 0 < R := by positivity
  let lo : ℝ := -(M_U)
  let hi : ℝ := R ^ (2 : ℕ) / 2 + |U₀| + 1
  have hcont_Icc : ContinuousOn f (Set.Icc lo hi) := hf_cont.continuousOn
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_Icc with ⟨B, hB⟩
  let bound : X3 → ℝ := (Metric.ball (0 : X3) R).indicator (fun _ => max B 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun U => ?_
    exact (hf_cont.comp (((continuous_norm.pow 2).div_const 2).sub continuous_const)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds U₀ zero_lt_one] with U hU
    have hU_abs : |U - U₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hU
    have hU_lt : U < U₀ + 1 := (abs_lt.mp hU_abs).2 |> fun h => by linarith
    have hU_gt : U₀ - 1 < U := (abs_lt.mp hU_abs).1 |> fun h => by linarith
    refine ae_of_all _ fun v => ?_
    by_cases hv : v ∈ Metric.ball (0 : X3) R
    · have hv_lt : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have harg_mem : ‖v‖ ^ (2 : ℕ) / 2 - U ∈ Set.Icc lo hi := by
        constructor
        · dsimp only [lo, M_U]
          have h1 : U ≤ max (U₀ + 1) 1 := le_trans hU_lt.le (le_max_left _ _)
          nlinarith [sq_nonneg ‖v‖]
        · dsimp only [hi]
          have h2 : ‖v‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by nlinarith [norm_nonneg v]
          have h3 : -U ≤ |U₀| + 1 := by linarith [neg_abs_le U₀]
          linarith
      have hbnd := hB (‖v‖ ^ (2 : ℕ) / 2 - U) harg_mem
      dsimp only [bound]
      rw [Set.indicator_of_mem hv]
      exact le_trans hbnd (le_max_left B 0)
    · have hv_ge : R ≤ ‖v‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hv
      have hsq : 2 * M_U ≤ ‖v‖ ^ (2 : ℕ) := by
        have h1 : Real.sqrt (2 * M_U) ≤ ‖v‖ := by linarith
        have h2 : Real.sqrt (2 * M_U) ^ (2 : ℕ) ≤ ‖v‖ ^ (2 : ℕ) := by
          nlinarith [Real.sqrt_nonneg (2 * M_U)]
        rwa [Real.sq_sqrt (by positivity)] at h2
      have harg_nn : 0 ≤ ‖v‖ ^ (2 : ℕ) / 2 - U := by
        have h1 : U ≤ M_U := le_trans hU_lt.le (le_max_left _ _)
        linarith
      rw [hf_zero _ harg_nn, norm_zero]
      dsimp only [bound]
      rw [Set.indicator_of_notMem hv]
  · refine ae_of_all _ fun v => ?_
    exact (hf_cont.comp (continuous_const.sub continuous_id)).continuousAt

def c3Const : ℝ :=
  3 * (volume : Measure X3).real (Metric.ball (0 : X3) 1)

lemma c3Const_pos : 0 < c3Const := by
  unfold c3Const
  have h1 : (0 : ℝ) < (volume : Measure X3).real (Metric.ball (0 : X3) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : X3) zero_lt_one).ne'
      measure_ball_lt_top.ne
  positivity

lemma velSource_eq_radial {f : ℝ → ℝ} {C U : ℝ} (hf_zero : ∀ e, 0 ≤ e → f e = 0) (hU : 0 < U) :
    velSource f C U =
      (C * c3Const * Real.sqrt 2) * ∫ s in Set.Ioo (0 : ℝ) U, Real.sqrt (U - s) * f (-s) := by
  have hpolar : ∫ v : X3, f (‖v‖ ^ (2 : ℕ) / 2 - U) =
      c3Const * ∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) * f (r ^ (2 : ℕ) / 2 - U) := by
    have h := integral_fun_norm_addHaar (μ := (volume : Measure X3)) (fun r : ℝ => f (r ^ (2 : ℕ) / 2 - U))
    have hdim : Module.finrank ℝ X3 = 3 := finrank_euclideanSpace_fin
    rw [hdim] at h
    simpa [c3Const, smul_eq_mul, nsmul_eq_mul, mul_assoc] using h
  -- Restrict Ioi 0 to Ioo 0 (sqrt (2 * U)) since f vanishes outside
  have hR_pos : 0 < Real.sqrt (2 * U) := Real.sqrt_pos.mpr (by positivity)
  have hcut : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) * f (r ^ (2 : ℕ) / 2 - U) =
      ∫ r in Set.Ioo (0 : ℝ) (Real.sqrt (2 * U)), r ^ (2 : ℕ) * f (r ^ (2 : ℕ) / 2 - U) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; ext r
    by_cases hr0 : 0 < r
    · by_cases hr1 : r < Real.sqrt (2 * U)
      · have hmem : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt (2 * U)) := ⟨hr0, hr1⟩
        rw [Set.indicator_of_mem hr0, Set.indicator_of_mem hmem]
      · have hnmem : r ∉ Set.Ioo (0 : ℝ) (Real.sqrt (2 * U)) := fun h => hr1 h.2
        rw [Set.indicator_of_mem hr0, Set.indicator_of_notMem hnmem]
        have hge : Real.sqrt (2 * U) ≤ r := not_lt.mp hr1
        have hsq : 2 * U ≤ r ^ (2 : ℕ) := by
          have : Real.sqrt (2 * U) ^ (2 : ℕ) ≤ r ^ (2 : ℕ) := by nlinarith [Real.sqrt_nonneg (2 * U)]
          rwa [Real.sq_sqrt (by positivity)] at this
        rw [hf_zero _ (by linarith), mul_zero]
    · have hnmem : r ∉ Set.Ioo (0 : ℝ) (Real.sqrt (2 * U)) := fun h => hr0 h.1
      rw [Set.indicator_of_notMem hr0, Set.indicator_of_notMem hnmem]
  -- Change of variables ψ(s) = sqrt (2 * (U - s)) from Ioo 0 U onto Ioo 0 (sqrt (2 * U))
  let ψ : ℝ → ℝ := fun s => Real.sqrt (2 * (U - s))
  let ψ' : ℝ → ℝ := fun s => -(Real.sqrt (2 * (U - s)))⁻¹
  have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) U, HasDerivWithinAt ψ (ψ' s) (Set.Ioo (0 : ℝ) U) s := by
    intro s hs
    have hpos : 0 < 2 * (U - s) := by linarith [hs.2]
    have harg : HasDerivAt (fun t : ℝ => 2 * (U - t)) (-2) s := by
      have := ((hasDerivAt_const s U).sub (hasDerivAt_id s)).const_mul 2
      refine this.congr_deriv ?_; ring
    have hsq := harg.sqrt hpos.ne'
    refine (hsq.congr_deriv ?_).hasDerivWithinAt
    dsimp only [ψ']
    have hne : Real.sqrt (2 * (U - s)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  have hψ_inj : Set.InjOn ψ (Set.Ioo (0 : ℝ) U) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : 0 ≤ 2 * (U - s₁) := by linarith [hs₁.2]
    have h2 : 0 ≤ 2 * (U - s₂) := by linarith [hs₂.2]
    have hsq : Real.sqrt (2 * (U - s₁)) ^ (2 : ℕ) = Real.sqrt (2 * (U - s₂)) ^ (2 : ℕ) :=
      congr_arg (fun z : ℝ => z ^ (2 : ℕ)) heq
    rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
    linarith
  have hψ_img : ψ '' Set.Ioo (0 : ℝ) U = Set.Ioo (0 : ℝ) (Real.sqrt (2 * U)) := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Real.sqrt_pos.mpr (by linarith [hs.2]), Real.sqrt_lt_sqrt (by linarith [hs.2]) (by linarith [hs.1])⟩
    · rintro ⟨hr0, hr1⟩
      have hsq : r ^ (2 : ℕ) < 2 * U := by
        have : r ^ (2 : ℕ) < Real.sqrt (2 * U) ^ (2 : ℕ) := by nlinarith [Real.sqrt_nonneg (2 * U)]
        rwa [Real.sq_sqrt (by positivity)] at this
      refine ⟨U - r ^ (2 : ℕ) / 2, ⟨by linarith, by nlinarith⟩, ?_⟩
      dsimp only [ψ]
      rw [show 2 * (U - (U - r ^ (2 : ℕ) / 2)) = r ^ (2 : ℕ) by ring, Real.sqrt_sq hr0.le]
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj
    (fun r : ℝ => r ^ (2 : ℕ) * f (r ^ (2 : ℕ) / 2 - U))
  rw [hψ_img] at hchange
  unfold velSource
  calc C * ∫ v : X3, f (‖v‖ ^ (2 : ℕ) / 2 - U)
      = C * (c3Const * ∫ s in Set.Ioo (0 : ℝ) U,
          |ψ' s| • (ψ s ^ (2 : ℕ) * f (ψ s ^ (2 : ℕ) / 2 - U))) := by
        rw [hpolar, hcut, hchange]
    _ = C * (c3Const * ∫ s in Set.Ioo (0 : ℝ) U, Real.sqrt 2 * (Real.sqrt (U - s) * f (-s))) := by
        congr 2
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hpos : 0 < U - s := by linarith [hs.2]
        have hpos2 : 0 < 2 * (U - s) := by linarith
        dsimp only [ψ, ψ']
        rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos2)),
          Real.sq_sqrt hpos2.le, show 2 * (U - s) / 2 - U = -s by ring]
        have hsq_eq : (Real.sqrt (2 * (U - s)))⁻¹ * (2 * (U - s)) = Real.sqrt 2 * Real.sqrt (U - s) := by
          have hne : Real.sqrt (2 * (U - s)) ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
          rw [Real.sqrt_mul zero_le_two, ← Real.sqrt_mul zero_le_two]
          field_simp [hne]
          rw [Real.sq_sqrt hpos2.le]
        calc (Real.sqrt (2 * (U - s)))⁻¹ * (2 * (U - s) * f (-s))
            = ((Real.sqrt (2 * (U - s)))⁻¹ * (2 * (U - s))) * f (-s) := by ring
          _ = (Real.sqrt 2 * Real.sqrt (U - s)) * f (-s) := by rw [hsq_eq]
          _ = Real.sqrt 2 * (Real.sqrt (U - s) * f (-s)) := by ring
    _ = (C * c3Const * Real.sqrt 2) * ∫ s in Set.Ioo (0 : ℝ) U, Real.sqrt (U - s) * f (-s) := by
        rw [integral_const_mul]; ring

lemma velSource_pos_of_pos {f : ℝ → ℝ} {C U : ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ e < 0, 0 < f e) (hf_zero : ∀ e, 0 ≤ e → f e = 0) (hC : 0 < C) (hU : 0 < U) :
    0 < velSource f C U := by
  rw [velSource_eq_radial hf_zero hU]
  have hK : 0 < C * c3Const * Real.sqrt 2 := by
    have hc3 := c3Const_pos
    positivity
  refine mul_pos hK ?_
  have hint : IntegrableOn (fun s : ℝ => Real.sqrt (U - s) * f (-s)) (Set.Ioo (0 : ℝ) U) volume := by
    have hc : ContinuousOn (fun s : ℝ => Real.sqrt (U - s) * f (-s)) (Set.Icc (0 : ℝ) U) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        (hf_cont.comp continuous_neg)).continuousOn
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Set.Ioo (0 : ℝ) U ⊆ Function.support (fun s : ℝ => Real.sqrt (U - s) * f (-s)) := by
      intro s hs
      have h1 : 0 < Real.sqrt (U - s) := Real.sqrt_pos.mpr (by linarith [hs.2])
      have h2 : 0 < f (-s) := hf_pos (-s) (by linarith [hs.1])
      exact (mul_pos h1 h2).ne'
    have hinter : Function.support (fun s : ℝ => Real.sqrt (U - s) * f (-s)) ∩ Set.Ioo (0 : ℝ) U =
        Set.Ioo (0 : ℝ) U := Set.inter_eq_right.mpr hsub
    rw [hinter, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.sqrt_nonneg _) (f_nonneg_of_spec hf_pos hf_zero (-s))

lemma ftc_inv_sqrt {a b s : ℝ} (hs : s ≤ a) (hab : a < b) :
    ∫ t in Set.Ioo a b, (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2 : ℝ)) = Real.sqrt (b - s) - Real.sqrt (a - s) := by
  let F : ℝ → ℝ := fun t => Real.sqrt (t - s)
  let F' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (F' t) t := by
    intro t ht
    have hpos : 0 < t - s := by linarith [ht.1]
    have hd := ((hasDerivAt_id t).sub (hasDerivAt_const t s)).sqrt hpos.ne'
    refine hd.congr_deriv ?_
    dsimp only [F', Pi.sub_apply, id_eq]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]
    ring
  have hint : IntervalIntegrable F' volume a b := by
    have h0 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (a - s) (b - s) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hshift : IntervalIntegrable (fun t : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume a b := by
      simpa [sub_eq_add_neg] using h0.comp_add_right (-s)
    exact hshift.const_mul (1 / 2 : ℝ)
  have hF_cont : Continuous F := Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv hint
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
  exact hftc

lemma velSource_radial_increment {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ e < 0, 0 < f e) (hf_zero : ∀ e, 0 ≤ e → f e = 0)
    {a b : ℝ} (_ha : 0 < a) (hab : a < b) :
    let H : ℝ → ℝ := fun U => ∫ s in Set.Ioo (0 : ℝ) U, Real.sqrt (U - s) * f (-s)
    let H' : ℝ → ℝ := fun U => ∫ s in Set.Ioo (0 : ℝ) U, (1 / 2 : ℝ) * (U - s) ^ (-(1 / 2 : ℝ)) * f (-s)
    IntegrableOn H' (Set.Ioo a b) volume ∧ ∫ t in Set.Ioo a b, H' t = H b - H a := by
  intro H H'
  have hf_nn : ∀ e : ℝ, 0 ≤ f e := f_nonneg_of_spec hf_pos hf_zero
  -- Define nonnegative kernel K(t, s) = 1_{s < t} * (1/2) * (t - s)^(-1/2) * f(-s) on Ioo a b × Ioo 0 b
  let K : ℝ × ℝ → ℝ := fun p =>
    if p.2 < p.1 then (1 / 2 : ℝ) * (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * f (-p.2) else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_snd measurable_fst
    · have h1 : Measurable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 - p.2) ^ (-(1 / 2 : ℝ))) :=
        ((measurable_fst.sub measurable_snd).pow_const (-(1 / 2 : ℝ))).const_mul (1 / 2 : ℝ)
      have h2 : Measurable (fun p : ℝ × ℝ => f (-p.2)) :=
        hf_cont.measurable.comp measurable_snd.neg
      exact h1.mul h2
  have hK_nn : ∀ p : ℝ × ℝ, 0 ≤ K p := fun p => by
    dsimp only [K]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (hf_nn _)
    · exact le_rfl
  -- Bound f(-s) on [0, b]
  have hf_cont_Icc : ContinuousOn (fun s : ℝ => f (-s)) (Set.Icc (0 : ℝ) b) :=
    (hf_cont.comp continuous_neg).continuousOn
  rcases isCompact_Icc.exists_bound_of_continuousOn hf_cont_Icc with ⟨M, hM⟩
  have hM_nn : ∀ s ∈ Set.Icc (0 : ℝ) b, f (-s) ≤ max M 0 := fun s hs => by
    have h1 := hM s hs
    rw [Real.norm_of_nonneg (hf_nn (-s))] at h1
    exact le_trans h1 (le_max_left M 0)
  -- For each s ∈ (0, b), compute ∫ t in Ioo a b, K (t, s) = (sqrt (b - s) - sqrt (max a s - s)) * f (-s)
  have hinner_t : ∀ s ∈ Set.Ioo (0 : ℝ) b,
      IntegrableOn (fun t : ℝ => K (t, s)) (Set.Ioo a b) volume ∧
      ∫ t in Set.Ioo a b, K (t, s) = (Real.sqrt (b - s) - Real.sqrt (max a s - s)) * f (-s) := by
    intro s hs
    have hlt_b : max a s < b := max_lt hab hs.2
    have hcut : Set.EqOn (fun t : ℝ => K (t, s))
        ((Set.Ioo (max a s) b).indicator (fun t => (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2 : ℝ)) * f (-s)))
        (Set.Ioo a b) := by
      intro t ht
      dsimp only [K]
      by_cases hst : s < t
      · have hmem : t ∈ Set.Ioo (max a s) b := ⟨max_lt ht.1 hst, ht.2⟩
        simp only [hst, ↓reduceIte, Set.indicator_of_mem hmem]
      · have hnmem : t ∉ Set.Ioo (max a s) b := fun h => hst (lt_of_le_of_lt (le_max_right a s) h.1)
        simp only [hst, ↓reduceIte, Set.indicator_of_notMem hnmem]
    have hint_sub : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2 : ℝ)) * f (-s))
        (Set.Ioo (max a s) b) volume := by
      have h0 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (max a s - s) (b - s) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hshift : IntervalIntegrable (fun t : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume (max a s) b := by
        simpa [sub_eq_add_neg] using h0.comp_add_right (-s)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt_b.le] at hshift
      exact (hshift.const_mul (1 / 2 : ℝ)).mul_const (f (-s))
    have hsub_set : Set.Ioo (max a s) b ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_le_of_lt (le_max_left a s) ht.1, ht.2⟩
    have hint_K : IntegrableOn (fun t : ℝ => K (t, s)) (Set.Ioo a b) volume := by
      have hind : IntegrableOn ((Set.Ioo (max a s) b).indicator
          (fun t => (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2 : ℝ)) * f (-s))) (Set.Ioo a b) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub_set]
        exact hint_sub
      exact hind.congr_fun hcut.symm measurableSet_Ioo
    refine ⟨hint_K, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcut, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right hsub_set, integral_mul_const, ftc_inv_sqrt (le_max_right a s) hlt_b]
  -- Prove K is integrable on (Ioo a b) ×ˢ (Ioo 0 b) via Tonelli (lintegral_prod_symm)
  have hK_int : Integrable K ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo (0 : ℝ) b))) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hK_nn)]
    rw [lintegral_prod_symm (fun p => ENNReal.ofReal (K p))
      (ENNReal.measurable_ofReal.comp hK_meas).aemeasurable]
    have hbound_s : ∀ s ∈ Set.Ioo (0 : ℝ) b,
        ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (K (t, s)) ∂volume ≤ ENNReal.ofReal (Real.sqrt b * max M 0) := by
      intro s hs
      have ⟨hint_K, heq_K⟩ := hinner_t s hs
      rw [← ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ fun t => hK_nn (t, s)), heq_K]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq_le : Real.sqrt (b - s) - Real.sqrt (max a s - s) ≤ Real.sqrt b := by
        have h1 : Real.sqrt (b - s) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith [hs.1])
        linarith [Real.sqrt_nonneg (max a s - s)]
      have hf_le : f (-s) ≤ max M 0 := hM_nn s (Set.Ioo_subset_Icc_self hs)
      have hdiff_nn : 0 ≤ Real.sqrt (b - s) - Real.sqrt (max a s - s) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [max_lt hab hs.2]))
      exact mul_le_mul hsq_le hf_le (hf_nn (-s)) (Real.sqrt_nonneg b)
    calc ∫⁻ s in Set.Ioo (0 : ℝ) b, ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (K (t, s)) ∂volume ∂volume
        ≤ ∫⁻ _s in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (Real.sqrt b * max M 0) ∂volume :=
          setLIntegral_mono_ae (measurable_const.aemeasurable) (ae_of_all _ hbound_s)
      _ = ENNReal.ofReal (Real.sqrt b * max M 0) * volume (Set.Ioo (0 : ℝ) b) := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  -- For each t ∈ Ioo a b, ∫ s in Ioo 0 b, K (t, s) = H' t
  have hinner_s : ∀ t ∈ Set.Ioo a b, ∫ s in Set.Ioo (0 : ℝ) b, K (t, s) = H' t := by
    intro t ht
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) b := fun s hs => ⟨hs.1, lt_trans hs.2 ht.2⟩
    have hcut : Set.EqOn (fun s : ℝ => K (t, s))
        ((Set.Ioo (0 : ℝ) t).indicator (fun s => (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2 : ℝ)) * f (-s)))
        (Set.Ioo (0 : ℝ) b) := by
      intro s hs
      dsimp only [K]
      by_cases hst : s < t
      · have hmem : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs.1, hst⟩
        simp only [hst, ↓reduceIte, Set.indicator_of_mem hmem]
      · have hnmem : s ∉ Set.Ioo (0 : ℝ) t := fun h => hst h.2
        simp only [hst, ↓reduceIte, Set.indicator_of_notMem hnmem]
    rw [setIntegral_congr_fun measurableSet_Ioo hcut, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right hsub]
  -- Apply Fubini!
  have hint_H' : IntegrableOn H' (Set.Ioo a b) volume :=
    IntegrableOn.congr_fun hK_int.integral_prod_left hinner_s measurableSet_Ioo
  refine ⟨hint_H', ?_⟩
  have hfub := integral_prod_symm K hK_int
  rw [integral_prod K hK_int] at hfub
  -- LHS of hfub = ∫ t in Ioo a b, H' t; RHS of hfub = ∫ s in Ioo 0 b, (sqrt (b - s) - sqrt (max a s - s)) * f (-s)
  have hlhs : ∫ t in Set.Ioo a b, ∫ s in Set.Ioo (0 : ℝ) b, K (t, s) = ∫ t in Set.Ioo a b, H' t :=
    setIntegral_congr_fun measurableSet_Ioo hinner_s
  have hrhs : ∫ s in Set.Ioo (0 : ℝ) b, ∫ t in Set.Ioo a b, K (t, s) = H b - H a := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => (hinner_t s hs).2]
    have h1_int : IntegrableOn (fun s : ℝ => Real.sqrt (b - s) * f (-s)) (Set.Ioo (0 : ℝ) b) volume :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
        (hf_cont.comp continuous_neg)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have h2_int : IntegrableOn (fun s : ℝ => Real.sqrt (max a s - s) * f (-s)) (Set.Ioo (0 : ℝ) b) volume :=
      ((Real.continuous_sqrt.comp ((continuous_const.max continuous_id).sub continuous_id)).mul
        (hf_cont.comp continuous_neg)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsplit : Set.EqOn (fun s : ℝ => (Real.sqrt (b - s) - Real.sqrt (max a s - s)) * f (-s))
        (fun s => Real.sqrt (b - s) * f (-s) - Real.sqrt (max a s - s) * f (-s)) (Set.Ioo (0 : ℝ) b) :=
      fun s _ => sub_mul _ _ _
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_sub h1_int h2_int]
    congr 1
    -- Show ∫ s in Ioo 0 b, sqrt (max a s - s) * f (-s) = H a
    have hsub_a : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (0 : ℝ) b := fun s hs => ⟨hs.1, lt_trans hs.2 hab⟩
    have hcut_a : Set.EqOn (fun s : ℝ => Real.sqrt (max a s - s) * f (-s))
        ((Set.Ioo (0 : ℝ) a).indicator (fun s => Real.sqrt (a - s) * f (-s))) (Set.Ioo (0 : ℝ) b) := by
      intro s hs
      by_cases hsa : s < a
      · have hmem : s ∈ Set.Ioo (0 : ℝ) a := ⟨hs.1, hsa⟩
        rw [Set.indicator_of_mem hmem]; dsimp only
        rw [max_eq_left hsa.le]
      · have hnmem : s ∉ Set.Ioo (0 : ℝ) a := fun h => hsa h.2
        rw [Set.indicator_of_notMem hnmem]; dsimp only
        rw [max_eq_right (not_lt.mp hsa), sub_self, Real.sqrt_zero, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcut_a, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right hsub_a]
  rw [← hlhs, ← hrhs]
  exact hfub

lemma velSource_midpoint_strictConvex {f : ℝ → ℝ} {C U₁ U₃ : ℝ}
    (hf_cont : Continuous f) (hf_anti : StrictAntiOn f (Set.Iio 0))
    (hf_pos : ∀ e < 0, 0 < f e) (hf_zero : ∀ e, 0 ≤ e → f e = 0)
    (hC : 0 < C) (hU₁ : 0 < U₁) (hU : U₁ < U₃) :
    velSource f C ((U₁ + U₃) / 2) < (velSource f C U₁ + velSource f C U₃) / 2 := by
  let U₂ : ℝ := (U₁ + U₃) / 2
  let δ : ℝ := U₂ - U₁
  have hδ : 0 < δ := by dsimp [δ, U₂]; linarith
  have hU₁₂ : U₁ < U₂ := by dsimp [U₂]; linarith
  have hU₂₃ : U₂ < U₃ := by dsimp [U₂]; linarith
  have hU₂_pos : 0 < U₂ := lt_trans hU₁ hU₁₂
  have hU₃_pos : 0 < U₃ := lt_trans hU₂_pos hU₂₃
  let H : ℝ → ℝ := fun U => ∫ s in Set.Ioo (0 : ℝ) U, Real.sqrt (U - s) * f (-s)
  let H' : ℝ → ℝ := fun U => ∫ s in Set.Ioo (0 : ℝ) U, (1 / 2 : ℝ) * (U - s) ^ (-(1 / 2 : ℝ)) * f (-s)
  have ⟨hint1, hinc1⟩ := velSource_radial_increment hf_cont hf_pos hf_zero hU₁ hU₁₂
  have ⟨hint2, hinc2⟩ := velSource_radial_increment hf_cont hf_pos hf_zero hU₂_pos hU₂₃
  -- Shift the second integral from Ioo U₂ U₃ to Ioo U₁ U₂
  have hshift_eq : ∫ t in Set.Ioo U₂ U₃, H' t = ∫ t in Set.Ioo U₁ U₂, H' (t + δ) := by
    have hcomp := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => (Set.Ioo U₂ U₃).indicator H' t) δ
    rw [integral_indicator measurableSet_Ioo] at hcomp
    have hpre : (fun t : ℝ => (Set.Ioo U₂ U₃).indicator H' (t + δ)) =
        (Set.Ioo U₁ U₂).indicator (fun t => H' (t + δ)) := by
      ext t
      by_cases ht : t ∈ Set.Ioo U₁ U₂
      · have ht' : t + δ ∈ Set.Ioo U₂ U₃ := ⟨by dsimp [δ, U₂] at *; linarith [ht.1], by dsimp [δ, U₂] at *; linarith [ht.2]⟩
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
      · have ht' : t + δ ∉ Set.Ioo U₂ U₃ := fun h => ht ⟨by dsimp [δ, U₂] at *; linarith [h.1], by dsimp [δ, U₂] at *; linarith [h.2]⟩
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    rw [hpre, integral_indicator measurableSet_Ioo] at hcomp
    exact hcomp.symm
  have hint2_shift : IntegrableOn (fun t : ℝ => H' (t + δ)) (Set.Ioo U₁ U₂) volume := by
    have h1 := (hint2.integrable_indicator measurableSet_Ioo).comp_add_right δ
    have hpre : (fun t : ℝ => (Set.Ioo U₂ U₃).indicator H' (t + δ)) =
        (Set.Ioo U₁ U₂).indicator (fun t => H' (t + δ)) := by
      ext t
      by_cases ht : t ∈ Set.Ioo U₁ U₂
      · have ht' : t + δ ∈ Set.Ioo U₂ U₃ := ⟨by dsimp [δ, U₂] at *; linarith [ht.1], by dsimp [δ, U₂] at *; linarith [ht.2]⟩
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
      · have ht' : t + δ ∉ Set.Ioo U₂ U₃ := fun h => ht ⟨by dsimp [δ, U₂] at *; linarith [h.1], by dsimp [δ, U₂] at *; linarith [h.2]⟩
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    rw [hpre, integrable_indicator_iff measurableSet_Ioo] at h1
    exact h1
  -- Show H' t < H' (t + δ) for every t ∈ Ioo U₁ U₂
  have hH'_lt : ∀ t ∈ Set.Ioo U₁ U₂, H' t < H' (t + δ) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hU₁ ht.1
    have hrew : ∀ U : ℝ, 0 < U → H' U = ∫ w in Set.Ioo (0 : ℝ) U, (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - U) := by
      intro U hU0
      have hcomp := integral_sub_left_eq_self
        (fun s : ℝ => (Set.Ioo (0 : ℝ) U).indicator (fun r => (1 / 2 : ℝ) * (U - r) ^ (-(1 / 2 : ℝ)) * f (-r)) s) volume U
      rw [integral_indicator measurableSet_Ioo] at hcomp
      have hpre : (fun w : ℝ => (Set.Ioo (0 : ℝ) U).indicator
            (fun r => (1 / 2 : ℝ) * (U - r) ^ (-(1 / 2 : ℝ)) * f (-r)) (U - w)) =
          (Set.Ioo (0 : ℝ) U).indicator (fun w => (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - U)) := by
        ext w
        by_cases hw : w ∈ Set.Ioo (0 : ℝ) U
        · have hw' : U - w ∈ Set.Ioo (0 : ℝ) U := ⟨by linarith [hw.2], by linarith [hw.1]⟩
          rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw]
          congr 2 <;> ring
        · have hw' : U - w ∉ Set.Ioo (0 : ℝ) U := fun h => hw ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw]
      rw [hpre, integral_indicator measurableSet_Ioo] at hcomp
      exact hcomp.symm
    have hint_w : ∀ U : ℝ, 0 < U →
        IntegrableOn (fun w : ℝ => (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - U)) (Set.Ioo (0 : ℝ) U) volume := by
      intro U hU0
      have h0 : IntegrableOn (fun w : ℝ => w ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) U) volume := by
        have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := U) (r := -(1 / 2 : ℝ)) (by norm_num)
        rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hU0.le] at hi
      have hcont : ContinuousOn (fun w : ℝ => f (w - U)) (Set.Icc (0 : ℝ) U) :=
        (hf_cont.comp (continuous_id.sub continuous_const)).continuousOn
      rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M, hM⟩
      refine (h0.const_mul ((1 / 2 : ℝ) * max M 0)).mono' ?_ ?_
      · have h1 : Measurable (fun w : ℝ => (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ))) :=
          (measurable_id.pow_const (-(1 / 2 : ℝ))).const_mul (1 / 2 : ℝ)
        have h2 : Measurable (fun w : ℝ => f (w - U)) :=
          hf_cont.measurable.comp (measurable_id.sub measurable_const)
        exact (h1.mul h2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hw0 : 0 < w := hw.1
        have hb : |f (w - U)| ≤ max M 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hM w (Set.Ioo_subset_Icc_self hw)) (le_max_left M 0)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (Real.rpow_pos_of_pos hw0 _)]
        have hpos : 0 ≤ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg hw0.le _)
        calc (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * |f (w - U)|
            ≤ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * max M 0 := mul_le_mul_of_nonneg_left hb hpos
          _ = (1 / 2 : ℝ) * max M 0 * w ^ (-(1 / 2 : ℝ)) := by ring
    rw [hrew t ht_pos, hrew (t + δ) (by linarith)]
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) (t + δ) := fun w hw => ⟨hw.1, by linarith [hw.2]⟩
    have hmono_dom : ∫ w in Set.Ioo (0 : ℝ) t, (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - (t + δ)) ≤
        ∫ w in Set.Ioo (0 : ℝ) (t + δ), (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - (t + δ)) := by
      refine setIntegral_mono_set (hint_w (t + δ) (by linarith)) ?_ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hw.1.le _))
        (f_nonneg_of_spec hf_pos hf_zero _)
    have hstrict_sub : ∫ w in Set.Ioo (0 : ℝ) t, (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - t) <
        ∫ w in Set.Ioo (0 : ℝ) t, (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - (t + δ)) := by
      have hdiff_int : IntegrableOn (fun w : ℝ =>
          (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - (t + δ)) -
          (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - t)) (Set.Ioo (0 : ℝ) t) volume :=
        ((hint_w (t + δ) (by linarith)).mono_set hsub).sub (hint_w t ht_pos)
      have hpos_int : 0 < ∫ w in Set.Ioo (0 : ℝ) t,
          ((1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - (t + δ)) -
            (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - t)) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff_int]
        · have hsupp : Set.Ioo (0 : ℝ) t ⊆ Function.support (fun w : ℝ =>
              (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - (t + δ)) -
              (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * f (w - t)) := by
            intro w hw
            have hlt : f (w - t) < f (w - (t + δ)) :=
              hf_anti (show w - (t + δ) < 0 by linarith [hw.2, hδ]) (show w - t < 0 by linarith [hw.2])
                (show w - (t + δ) < w - t by linarith [hδ])
            have hfac : 0 < (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) :=
              mul_pos (by norm_num) (Real.rpow_pos_of_pos hw.1 _)
            exact (sub_pos.mpr (mul_lt_mul_of_pos_left hlt hfac)).ne'
          rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
          have hlt : f (w - t) < f (w - (t + δ)) :=
            hf_anti (show w - (t + δ) < 0 by linarith [hw.2, hδ]) (show w - t < 0 by linarith [hw.2])
              (show w - (t + δ) < w - t by linarith [hδ])
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hlt.le
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hw.1.le _)))
      rw [integral_sub ((hint_w (t + δ) (by linarith)).mono_set hsub) (hint_w t ht_pos)] at hpos_int
      linarith
    exact lt_of_lt_of_le hstrict_sub hmono_dom
  -- Integrate H'(t + δ) - H'(t) > 0 on Ioo U₁ U₂
  have hdiff_int_H' : IntegrableOn (fun t : ℝ => H' (t + δ) - H' t) (Set.Ioo U₁ U₂) volume :=
    hint2_shift.sub hint1
  have hdiff_pos : 0 < ∫ t in Set.Ioo U₁ U₂, (H' (t + δ) - H' t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff_int_H']
    · have hsupp : Set.Ioo U₁ U₂ ⊆ Function.support (fun t : ℝ => H' (t + δ) - H' t) := fun t ht =>
        (sub_pos.mpr (hH'_lt t ht)).ne'
      rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact sub_nonneg.mpr (hH'_lt t ht).le
  rw [integral_sub hint2_shift hint1, ← hshift_eq, hinc2, hinc1] at hdiff_pos
  have hH_mid : H U₂ < (H U₁ + H U₃) / 2 := by linarith
  have hK : 0 < C * c3Const * Real.sqrt 2 := by
    have hc3 := c3Const_pos
    positivity
  rw [velSource_eq_radial hf_zero hU₂_pos, velSource_eq_radial hf_zero hU₁, velSource_eq_radial hf_zero hU₃_pos]
  change (C * c3Const * Real.sqrt 2) * H U₂ < ((C * c3Const * Real.sqrt 2) * H U₁ + (C * c3Const * Real.sqrt 2) * H U₃) / 2
  nlinarith

end TfcTf128Aux
end
