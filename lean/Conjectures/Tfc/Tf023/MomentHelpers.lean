import Mathlib
import Conjectures.Tfc.Tf023.LimitData

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

/-! ### Helper 1: Exact Ratio of Bubble Moments via Dilation Differentiation -/

set_option maxHeartbeats 700000 in
lemma bubble_moment_ratio {N : ℕ} {a₀ s : ℝ}
    (hN : 1 ≤ N) (ha₀ : 0 < a₀) (hs : (N : ℝ) / 2 < s) :
    0 < (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)) ∧
    s * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) =
      (s - (N : ℝ) / 2) * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs_pos : 0 < s := (by positivity : (0 : ℝ) < (N : ℝ) / 2).trans hs
  have hint_gen : ∀ σ : ℝ, (N : ℝ) / 2 < σ →
      Integrable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-σ)) volume := by
    intro σ hσ
    have hdim : Module.finrank ℝ (Euc N) = N := by simp [Euc]
    have hsq : Integrable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ)) volume := by
      have h1 := integrable_rpow_neg_one_add_norm_sq (E := Euc N) (μ := volume) (r := 2 * σ)
        (by rw [hdim]; linarith)
      simpa [show -(2 * σ) / 2 = -σ by ring] using h1
    let κ : ℝ := min 1 (a₀ ^ (2 : ℕ))⁻¹
    have hκ : 0 < κ := lt_min zero_lt_one (inv_pos.mpr (sq_pos_of_pos ha₀))
    have hmeas : AEStronglyMeasurable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-σ)) volume :=
      ((continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const
        fun x => Or.inl (by dsimp; positivity)).aestronglyMeasurable
    refine (hsq.const_mul (κ ^ (-σ))).mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : κ * (1 + ‖x‖ ^ (2 : ℕ)) ≤ 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by
      rw [mul_add, mul_one, div_eq_mul_inv]
      exact add_le_add (min_le_left _ _) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
    calc (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-σ)
        ≤ (κ * (1 + ‖x‖ ^ (2 : ℕ))) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = κ ^ (-σ) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ) := Real.mul_rpow hκ.le (by positivity)
  have hint_s : Integrable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)) volume := hint_gen s hs
  have hint_s1 : Integrable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) volume := by
    have h := hint_gen (s + 1) (by linarith)
    simpa [show -(s + 1) = -s - 1 by ring] using h
  have hI_pos : 0 < ∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by
    have hcont : Continuous (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)) :=
      (continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const fun x => Or.inl (by dsimp; positivity)
    exact (integral_pos_iff_support_of_nonneg (fun x => by positivity) hint_s).mpr
      (hcont.isOpen_support.measure_pos volume ⟨0, by simp⟩)
  refine ⟨hI_pos, ?_⟩
  let I : ℝ → ℝ := fun t => ∫ x : Euc N, (1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (-s)
  -- Formula 1: I t = t^(-N/2) * I 1 for t > 0
  have hI_scale : ∀ t : ℝ, 0 < t → I t = t ^ (-(N : ℝ) / 2) * I 1 := by
    intro t ht
    let c : ℝ := Real.sqrt t
    have hc : 0 < c := Real.sqrt_pos.mpr ht
    have hmap : Measure.map (fun x : Euc N => c⁻¹ • x) (volume : Measure (Euc N)) =
        ENNReal.ofReal |((c⁻¹) ^ N)⁻¹| • (volume : Measure (Euc N)) := by
      simpa [Euc, inv_pow] using Measure.map_addHaar_smul (volume : Measure (Euc N)) (inv_ne_zero hc.ne')
    have hmeas_g : AEStronglyMeasurable (fun y : Euc N => (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)) volume :=
      ((continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const
        fun y => Or.inl (by dsimp; positivity)).aestronglyMeasurable
    have hmap2 : Measure.map (fun x : Euc N => c • x) (volume : Measure (Euc N)) =
        ENNReal.ofReal |(c ^ N)⁻¹| • (volume : Measure (Euc N)) := by
      simpa [Euc, inv_pow] using Measure.map_addHaar_smul (volume : Measure (Euc N)) hc.ne'
    have h2 := integral_map (μ := (volume : Measure (Euc N))) (φ := fun x : Euc N => c • x)
      (by fun_prop : Measurable (fun x : Euc N => c • x)).aemeasurable
      (by rw [hmap2]; exact hmeas_g.smul_measure _)
    rw [hmap2, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr (pow_pos hc N)), smul_eq_mul] at h2
    have hpow_c : (c ^ N)⁻¹ = t ^ (-(N : ℝ) / 2) := by
      dsimp only [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) N, ← Real.rpow_mul ht.le,
        ← Real.rpow_neg ht.le]
      congr 1; ring
    have hrew : I t = ∫ x : Euc N, (1 + ‖c • x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by
      dsimp only [I]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [c]
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, Real.sq_sqrt ht.le, mul_div_assoc]
    have hI1 : I 1 = ∫ y : Euc N, (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by
      dsimp only [I]; simp
    rw [hrew, ← h2, hpow_c, hI1]
  have hd1 : HasDerivAt I ((-(N : ℝ) / 2) * I 1) 1 := by
    have hd_pow : HasDerivAt (fun t : ℝ => t ^ (-(N : ℝ) / 2) * I 1) ((-(N : ℝ) / 2) * I 1) 1 := by
      have h := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -(N : ℝ) / 2) (Or.inl one_ne_zero)).mul_const (I 1)
      simpa using h
    refine hd_pow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hI_scale t ht
  -- Formula 2: differentiate under the integral sign at t = 1
  have hd2 : HasDerivAt I (∫ x : Euc N, (-s) * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) *
      (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) 1 := by
    let F : ℝ → Euc N → ℝ := fun t x => (1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (-s)
    let F' : ℝ → Euc N → ℝ := fun t x => (-s) * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) *
        (1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (-s - 1)
    let bound : Euc N → ℝ := fun x => (2 * s * (2 : ℝ) ^ (s + 1)) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
      (s := Metric.ball (1 : ℝ) (1 / 2)) (x₀ := 1) (μ := volume)
      (Metric.ball_mem_nhds 1 (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [I, F, F'] using hderiv.2
    · filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have ht_pos : 0 < t := by rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [(abs_lt.mp ht).1]
      exact ((continuous_const.add (continuous_const.mul ((continuous_norm.pow 2).div_const _))).rpow_const
        fun x => Or.inl (by dsimp; positivity)).aestronglyMeasurable
    · simpa [F] using hint_s
    · exact ((continuous_const.mul ((continuous_norm.pow 2).div_const _)).mul
        ((continuous_const.add (continuous_const.mul ((continuous_norm.pow 2).div_const _))).rpow_const
          fun x => Or.inl (by dsimp; positivity))).aestronglyMeasurable
    · refine Eventually.of_forall fun x t ht => ?_
      have ht_ge : (1 : ℝ) / 2 ≤ t := by rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [(abs_lt.mp ht).1]
      have h1 : ((1 : ℝ) / 2) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ≤ 1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        nlinarith [div_nonneg (sq_nonneg ‖x‖) (sq_nonneg a₀)]
      have hbr_pos : 0 < 1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by positivity
      have hpow_le : (1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (-s - 1) ≤
          (2 : ℝ) ^ (s + 1) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1) := by
        have hs' := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -s - 1 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs'
        have h2p : ((1 : ℝ) / 2) ^ (-s - 1) = (2 : ℝ) ^ (s + 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rwa [h2p] at hs'
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hs_pos,
        abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      have hrat_le : ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) ≤ 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by linarith
      have hpow_split : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1) =
          (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by
        conv_lhs => lhs; rw [← Real.rpow_one (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))]
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      calc s * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) * (1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (-s - 1)
          ≤ s * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) *
            ((2 : ℝ) ^ (s + 1) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hrat_le hs_pos.le) hpow_le (by positivity) (by positivity)
        _ = s * (2 : ℝ) ^ (s + 1) *
            ((1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) := by ring
        _ = s * (2 : ℝ) ^ (s + 1) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by rw [hpow_split]
        _ ≤ (2 * s * (2 : ℝ) ^ (s + 1)) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)]
    · exact hint_s.const_mul _
    · refine Eventually.of_forall fun x t ht => ?_
      have ht_pos : 0 < t := by rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [(abs_lt.mp ht).1]
      have hlin : HasDerivAt (fun u : ℝ => 1 + u * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)))
          (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) t := by
        simpa only [zero_add, one_mul] using! (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)))
      have hcomp := (Real.hasDerivAt_rpow_const (x := 1 + t * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) (p := -s)
        (Or.inl (by positivity))).comp t hlin
      convert hcomp using 1 <;> first | rfl | ring
  have heq_deriv := hd1.unique hd2
  have hsplit_int : (∫ x : Euc N, (-s) * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) *
      (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) =
      (-s) * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s)) +
      s * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_s.const_mul (-s)) (hint_s1.const_mul s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpow_split : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s - 1) =
        (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))]
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    dsimp only
    rw [← hpow_split]
    ring



  have hI1 : I 1 = ∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s) := by dsimp only [I]; simp
  rw [hsplit_int, hI1] at heq_deriv
  linarith

/-! ### Helper 2: Divergence of Critical `L^2` Bubble Mass via Dyadic Shells -/

lemma critical_bubble_L2_diverges {N : ℕ} {a₀ : ℝ} (hN : 1 ≤ N) (ha₀ : 0 < a₀) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M < ∫ x in Metric.ball (0 : Euc N) R,
      (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2) := by
  intro M
  let : NeZero N := ⟨by omega⟩
  let C₀ : ℝ := 1 + (a₀ ^ (2 : ℕ))⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  let v_unit : ℝ := (volume (Metric.ball (0 : Euc N) 1)).toReal
  have hv_unit_pos : 0 < v_unit := by
    dsimp only [v_unit]
    refine ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, by simp⟩).ne' ?_
    exact measure_ball_lt_top.ne
  have hball_vol : ∀ r : ℝ, 0 < r → (volume (Metric.ball (0 : Euc N) r)).toReal = r ^ N * v_unit := by
    intro r hr
    have hmap := Measure.addHaar_ball (μ := (volume : Measure (Euc N))) (0 : Euc N) hr.le
    have hfin : Module.finrank ℝ (Euc N) = N := by simp [Euc]
    rw [hfin] at hmap
    rw [hmap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le N)]
  let c_shell : ℝ := (C₀ ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ))) * (((2 : ℝ) ^ N - 1) * v_unit)
  have hc_shell_pos : 0 < c_shell := by
    have h2N : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ (by norm_num) (by omega)
    dsimp only [c_shell]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hC₀ _) (Real.rpow_pos_of_pos two_pos _))
      (mul_pos (by linarith) hv_unit_pos)
  obtain ⟨K, hK⟩ := exists_nat_gt (max M 0 / c_shell)
  refine ⟨(2 : ℝ) ^ K, by positivity, ?_⟩
  have hcont : Continuous (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2)) :=
    (continuous_const.add ((continuous_norm.pow 2).div_const _)).rpow_const fun x => Or.inl (by dsimp; positivity)
  have hshell : ∀ k : ℕ,
      c_shell ≤ ∫ x in Metric.ball (0 : Euc N) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : Euc N) ((2 : ℝ) ^ k),
        (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2) := by
    intro k
    let S := Metric.ball (0 : Euc N) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : Euc N) ((2 : ℝ) ^ k)
    have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hS_fin : volume S < ⊤ := (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    have hvol_S : (volume S).toReal = (2 : ℝ) ^ (k * N) * (((2 : ℝ) ^ N - 1) * v_unit) := by
      have hsub : Metric.ball (0 : Euc N) ((2 : ℝ) ^ k) ⊆ Metric.ball (0 : Euc N) ((2 : ℝ) ^ (k + 1)) :=
        Metric.ball_subset_ball (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
      rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
        hball_vol _ (by positivity), hball_vol _ (by positivity)]
      rw [pow_succ, mul_pow, ← pow_mul, mul_comm k N]; ring
    have hlb : ∀ x ∈ S, C₀ ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (k + 1)) ^ (-(N : ℝ)) ≤
        (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2) := by
      intro x hx
      have hx_lt : ‖x‖ < (2 : ℝ) ^ (k + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      have hx_ge : (2 : ℝ) ^ k ≤ ‖x‖ := by
        have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
      have hx1 : 1 ≤ ‖x‖ := le_trans (one_le_pow₀ (by norm_num)) hx_ge
      have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) ≤ C₀ * ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) := by
        have h1 : 1 ≤ ‖x‖ ^ (2 : ℕ) := by nlinarith
        have h2 : ‖x‖ ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) := by nlinarith [norm_nonneg x]
        calc 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)
            ≤ ‖x‖ ^ (2 : ℕ) + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by linarith
          _ = C₀ * ‖x‖ ^ (2 : ℕ) := by dsimp only [C₀]; rw [div_eq_mul_inv]; ring
          _ ≤ C₀ * ((2 : ℝ) ^ (k + 1)) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left h2 hC₀.le
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_le (by linarith [Nat.cast_nonneg (α := ℝ) N] : -(N : ℝ) / 2 ≤ 0)
      rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) 2,
        ← Real.rpow_mul (by positivity)] at hpow
      simpa [show (2 : ℝ) * (-(N : ℝ) / 2) = -(N : ℝ) by ring] using hpow
    have hint_S : IntegrableOn (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2)) S volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc N) ((2 : ℝ) ^ (k + 1)))).mono_set
        (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
    have hconst_int : IntegrableOn (fun _ : Euc N => C₀ ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (k + 1)) ^ (-(N : ℝ))) S volume :=
      integrableOn_const (hs := hS_fin.ne)
    have hmono := setIntegral_mono_on hconst_int hint_S hS_meas hlb
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_S] at hmono
    have hcancel : (2 : ℝ) ^ (k * N) * ((2 : ℝ) ^ (k + 1)) ^ (-(N : ℝ)) = (2 : ℝ) ^ (-(N : ℝ)) := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) (k * N),
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← mul_assoc, ← Real.rpow_add (by norm_num)]
      have hzero : ((k * N : ℕ) : ℝ) + (k : ℝ) * -(N : ℝ) = 0 := by push_cast; ring
      rw [hzero, Real.rpow_zero, one_mul]
    calc c_shell = (2 : ℝ) ^ (k * N) * (((2 : ℝ) ^ N - 1) * v_unit) *
            (C₀ ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (k + 1)) ^ (-(N : ℝ))) := by
          dsimp only [c_shell]
          calc _ = C₀ ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (k * N) * ((2 : ℝ) ^ (k + 1)) ^ (-(N : ℝ))) *
                (((2 : ℝ) ^ N - 1) * v_unit) := by rw [hcancel]
            _ = _ := by ring
      _ ≤ _ := hmono
  have hind : ∀ n : ℕ, (n : ℝ) * c_shell ≤
      ∫ x in Metric.ball (0 : Euc N) ((2 : ℝ) ^ n),
        (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ => by positivity
    | succ n ih =>
      have hsub : Metric.ball (0 : Euc N) ((2 : ℝ) ^ n) ⊆ Metric.ball (0 : Euc N) ((2 : ℝ) ^ (n + 1)) :=
        Metric.ball_subset_ball (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
      have hunion : Metric.ball (0 : Euc N) ((2 : ℝ) ^ (n + 1)) =
          Metric.ball (0 : Euc N) ((2 : ℝ) ^ n) ∪
          (Metric.ball (0 : Euc N) ((2 : ℝ) ^ (n + 1)) \ Metric.ball (0 : Euc N) ((2 : ℝ) ^ n)) :=
        (Set.union_sdiff_cancel hsub).symm
      have hdisj : Disjoint (Metric.ball (0 : Euc N) ((2 : ℝ) ^ n))
          (Metric.ball (0 : Euc N) ((2 : ℝ) ^ (n + 1)) \ Metric.ball (0 : Euc N) ((2 : ℝ) ^ n)) :=
        Set.disjoint_left.mpr fun _ h h₂ => h₂.2 h
      have hint1 : IntegrableOn (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2))
          (Metric.ball (0 : Euc N) ((2 : ℝ) ^ n)) volume :=
        (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc N) ((2 : ℝ) ^ n))).mono_set
          Metric.ball_subset_closedBall
      have hint2 : IntegrableOn (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2))
          (Metric.ball (0 : Euc N) ((2 : ℝ) ^ (n + 1)) \ Metric.ball (0 : Euc N) ((2 : ℝ) ^ n)) volume :=
        (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc N) ((2 : ℝ) ^ (n + 1)))).mono_set
          (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
      rw [hunion, setIntegral_union hdisj (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hint1 hint2]
      push_cast
      linarith [ih, hshell n]
  have hKc : M < (K : ℝ) * c_shell := by
    have h1 := (div_lt_iff₀ hc_shell_pos).mp hK
    linarith [le_max_left M 0]
  exact hKc.trans_le (hind K)

/-! ### Helper 3: Rescaled `L^2` Mass Identity -/

lemma massL2_dilate_div {N : ℕ} (v : Euc N → ℝ) {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hv_nn : ∀ x, 0 ≤ v x) :
    TfcTf000.massL2 v = c ^ N * M ^ (2 : ℕ) * ∫ x : Euc N, (v (c • x) / M) ^ (2 : ℕ) := by
  have hmap : Measure.map (fun x : Euc N => c • x) (volume : Measure (Euc N)) =
      ENNReal.ofReal |(c ^ N)⁻¹| • (volume : Measure (Euc N)) := by
    simpa [Euc, inv_pow] using Measure.map_addHaar_smul (volume : Measure (Euc N)) hc.ne'
  have hemb : MeasurableEmbedding (fun x : Euc N => c • x) :=
    (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
  have h1 : (∫ x : Euc N, (v (c • x)) ^ (2 : ℕ)) = (c ^ N)⁻¹ * ∫ y : Euc N, (v y) ^ (2 : ℕ) := by
    by_cases hmeas : AEStronglyMeasurable (fun y : Euc N => (v y) ^ (2 : ℕ)) volume
    · have hm := integral_map (μ := (volume : Measure (Euc N))) (φ := fun x : Euc N => c • x)
        hemb.measurable.aemeasurable (by rw [hmap]; exact hmeas.smul_measure _)
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (inv_pos.mpr (pow_pos hc N)), smul_eq_mul] at hm
      exact hm.symm
    · have hmeas2 : ¬ AEStronglyMeasurable (fun x : Euc N => (v (c • x)) ^ (2 : ℕ)) volume := by
        intro hm2
        apply hmeas
        have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Euc N)) (inv_ne_zero hc.ne')
        have hcomp := hm2.comp_quasiMeasurePreserving hqmp
        refine hcomp.congr (Eventually.of_forall fun y => ?_)
        simp [smul_inv_smul₀ hc.ne']
      rw [integral_undef (fun hi => hmeas2 hi.1), integral_undef (fun hi => hmeas hi.1), mul_zero]
  unfold TfcTf000.massL2 TfcTf000.lebesgue
  have hcongr1 : (fun y : Euc N => |v y| ^ (2 : ℕ)) = fun y => (v y) ^ (2 : ℕ) :=
    funext fun y => by rw [abs_of_nonneg (hv_nn y)]
  have hcongr2 : (fun x : Euc N => (v (c • x) / M) ^ (2 : ℕ)) =
      fun x => (M ^ (2 : ℕ))⁻¹ * (v (c • x)) ^ (2 : ℕ) :=
    funext fun x => by rw [div_pow, div_eq_inv_mul]
  rw [hcongr1, hcongr2, integral_const_mul, h1]
  have hc_ne : c ^ N ≠ 0 := pow_ne_zero N hc.ne'
  have hM_ne : M ^ (2 : ℕ) ≠ 0 := (sq_pos_of_pos hM).ne'
  field_simp [hc_ne, hM_ne]

end TfcTf023
