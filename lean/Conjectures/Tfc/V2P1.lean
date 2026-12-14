import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TfcV2P1Aux

open MeasureTheory Set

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

end TfcV2P1Aux

open MeasureTheory Set TfcV2P1Aux

theorem Conjectures.Tfc.V2P1 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let A : ℝ := Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
      let k := fun z : X => if z = 0 then (0 : ℝ) else A * ‖z‖ ^ (α - (N : ℝ))
      let pair := fun (f g : X → ℝ) => MeasureTheory.integral μ (fun x =>
        f x * MeasureTheory.integral μ (fun y => k (x-y) * g y))
      let adm := fun p q : ℝ => ((N : ℝ)+α)/(N : ℝ) < p ∧ 2*(N : ℝ)*p/((N : ℝ)+α) < q
      let S := fun (q : ℝ) (u : X → ℝ) =>
        MeasureTheory.integral μ (fun x => |u x|^2)/2 + MeasureTheory.integral μ (fun x => |u x|^q)/q
      let D := fun (p : ℝ) (u : X → ℝ) => pair (fun x => |u x|^p) (fun x => |u x|^p)
      ∀ (u : X → ℝ), ContDiff ℝ ⊤ u → HasCompactSupport u → (∃ x, u x ≠ 0) →
        ∀ (p q : ℕ → ℝ) (p₀ q₀ : ℝ), (∀ j, adm (p j) (q j)) → adm p₀ q₀ →
        Filter.Tendsto p Filter.atTop (nhds p₀) → Filter.Tendsto q Filter.atTop (nhds q₀) →
        let t := fun p' q' : ℝ => (2*p'*(N : ℝ)*S q' u / (((N : ℝ)+α)*D p' u))^(1/α)
        let v := fun (p' q' : ℝ) (x : X) => u ((t p' q')⁻¹ • x)
        let E := fun p' q' : ℝ => S q' (v p' q') - D p' (v p' q')/(2*p')
        (∀ p' q' : ℝ, adm p' q' → 0 < t p' q' ∧
          (N : ℝ)*S q' (v p' q') = ((N : ℝ)+α)*D p' (v p' q')/(2*p') ∧
          E p' q' = α/((N : ℝ)+α)*(t p' q')^N*S q' u) ∧
        Filter.Tendsto (fun j => t (p j) (q j)) Filter.atTop (nhds (t p₀ q₀)) ∧
        Filter.Tendsto (fun j => E (p j) (q j)) Filter.atTop (nhds (E p₀ q₀))) := by
  intro N α hN hα hαN X μ A k pair adm S D u hu_smooth hu_comp hu_ne p q p₀ q₀ hadm hadm0 hp_lim hq_lim t v E
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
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
  have hu_cont : Continuous u := hu_smooth.continuous
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x : X, R < ‖x‖ → u x = 0 := by
    obtain ⟨R, hR⟩ := hu_comp.isCompact.isBounded.subset_closedBall (0 : X)
    refine ⟨max R 1, by positivity, fun x hx => ?_⟩
    by_contra hne
    have hmem : x ∈ tsupport u := subset_tsupport u hne
    have hball : x ∈ Metric.closedBall (0 : X) R := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have : R ≤ max R 1 := le_max_left R 1
    linarith
  obtain ⟨M, hM_ge1, hM_bd⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : X, |u x| ≤ M := by
    obtain ⟨M, hM⟩ := hu_cont.bounded_above_of_compact_support hu_comp
    refine ⟨max 1 M, le_max_left _ _, fun x => ?_⟩
    have h1 : |u x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
    exact h1.trans (le_max_right 1 M)
  have hk_int2R : IntegrableOn k (Metric.closedBall (0 : X) (2 * R)) μ :=
    hk_loc.integrableOn_isCompact (isCompact_closedBall (0 : X) (2 * R))
  let J2R : ℝ := ∫ z in Metric.closedBall (0 : X) (2 * R), k z ∂μ
  have hJ2R_nn : 0 ≤ J2R := integral_nonneg fun _ => hk_nonneg _
  have hadm_gt : ∀ p' q' : ℝ, adm p' q' → 1 < p' ∧ 2 < q' := by
    intro p' q' h
    have h1 : 1 < ((N : ℝ) + α) / (N : ℝ) := by rw [one_lt_div hN_pos]; linarith
    have hp1 : 1 < p' := h1.trans h.1
    have h2 : 2 < 2 * (N : ℝ) * p' / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ (by linarith)]
      have hp' : ((N : ℝ) + α) < (N : ℝ) * p' := by
        have := (div_lt_iff₀ hN_pos).mp h.1
        linarith
      linarith
    exact ⟨hp1, h2.trans h.2⟩
  obtain ⟨x₀, hx₀⟩ := hu_ne
  obtain ⟨δ, hδ_pos, hδ_val⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ, |u x₀| / 2 ≤ |u x| := by
    have hcont_abs : Continuous (fun x : X => |u x|) := continuous_abs.comp hu_cont
    have hopen : IsOpen {x : X | |u x₀| / 2 < |u x|} := isOpen_lt continuous_const hcont_abs
    have hmem : x₀ ∈ {x : X | |u x₀| / 2 < |u x|} := by
      change |u x₀| / 2 < |u x₀|
      have : 0 < |u x₀| := abs_pos.mpr hx₀
      linarith
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen x₀ hmem
    exact ⟨δ, hδ, fun x hx => le_of_lt (hsub hx)⟩
  have hc₀_pos : 0 < |u x₀| / 2 := by have : 0 < |u x₀| := abs_pos.mpr hx₀; linarith
  have hball_pos : 0 < (μ (Metric.ball x₀ δ)).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos μ ⟨x₀, Metric.mem_ball_self hδ_pos⟩).ne'
      measure_ball_lt_top.ne
  have hpow_int : ∀ r : ℝ, 0 < r → Integrable (fun x : X => |u x| ^ r) μ := by
    intro r hr
    have hcont : Continuous (fun x : X => |u x| ^ r) :=
      (continuous_abs.comp hu_cont).rpow_const (fun _ => Or.inr hr.le)
    have hsupp : HasCompactSupport (fun x : X => |u x| ^ r) := by
      refine HasCompactSupport.of_support_subset_isCompact hu_comp.isCompact ?_
      intro x hx
      apply subset_tsupport u
      intro hu0
      apply hx
      simp [hu0, Real.zero_rpow hr.ne']
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hS_pos : ∀ q' : ℝ, 0 < q' → 0 < S q' u := by
    intro q' hq'
    dsimp only [S]
    have hsq_pos : 0 < ∫ x : X, |u x| ^ 2 ∂μ := by
      have hint2 : Integrable (fun x : X => |u x| ^ 2) μ := by
        have h := hpow_int 2 (by norm_num)
        simpa [Real.rpow_two] using h
      have hlow_int : Integrable ((Metric.ball x₀ δ).indicator (fun _ : X => (|u x₀| / 2) ^ 2)) μ := by
        rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact integrableOn_const (hs := measure_ball_lt_top.ne)
      have hle : ∫ x : X, (Metric.ball x₀ δ).indicator (fun _ => (|u x₀| / 2) ^ 2) x ∂μ ≤
          ∫ x : X, |u x| ^ 2 ∂μ := by
        refine integral_mono hlow_int hint2 fun x => ?_
        by_cases hx : x ∈ Metric.ball x₀ δ
        · rw [Set.indicator_of_mem hx]
          exact pow_le_pow_left₀ hc₀_pos.le (hδ_val x hx) 2
        · rw [Set.indicator_of_notMem hx]
          positivity
      rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, measureReal_def] at hle
      have hpos_lhs : 0 < (μ (Metric.ball x₀ δ)).toReal * (|u x₀| / 2) ^ 2 := by positivity
      linarith
    have hq_nn : 0 ≤ ∫ x : X, |u x| ^ q' ∂μ := integral_nonneg fun _ => by positivity
    have hdiv_nn : 0 ≤ (∫ x : X, |u x| ^ q' ∂μ) / q' := div_nonneg hq_nn hq'.le
    linarith
  have hinner_int : ∀ p' : ℝ, 0 < p' → ∀ x : X, ‖x‖ ≤ R →
      Integrable (fun y : X => k (x - y) * |u y| ^ p') μ ∧
      ∫ y : X, ‖k (x - y) * |u y| ^ p'‖ ∂μ ≤ M ^ p' * J2R := by
    intro p' hp' x hx
    let dom : X → ℝ := fun y => M ^ p' * (Metric.closedBall (0 : X) (2 * R)).indicator k (x - y)
    have hdom_int : Integrable dom μ :=
      ((hk_int2R.integrable_indicator measurableSet_closedBall).comp_sub_left x).const_mul _
    have hdom_val : ∫ y : X, dom y ∂μ = M ^ p' * J2R := by
      dsimp only [dom, J2R]
      rw [integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self ((Metric.closedBall (0 : X) (2 * R)).indicator k) μ x,
          integral_indicator measurableSet_closedBall]
    have hpt : ∀ y : X, ‖k (x - y) * |u y| ^ p'‖ ≤ dom y := by
      intro y; dsimp only [dom]
      by_cases hy : R < ‖y‖
      · rw [hR_supp y hy, abs_zero, Real.zero_rpow hp'.ne', mul_zero, norm_zero]
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun z _ => hk_nonneg z) _)
      · push Not at hy
        have hxy : x - y ∈ Metric.closedBall (0 : X) (2 * R) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc
            ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ ≤ R + R := by linarith
            _ = 2 * R := by ring
        rw [Set.indicator_of_mem hxy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _),
            Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (M ^ p')]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hM_bd y) hp'.le) (hk_nonneg _)
    have hmeas_y : Measurable (fun y : X => k (x - y) * |u y| ^ p') :=
      (hk_meas.comp (measurable_const.sub measurable_id)).mul
        ((continuous_abs.comp hu_cont).rpow_const (fun _ => Or.inr hp'.le)).measurable
    have hint : Integrable (fun y : X => k (x - y) * |u y| ^ p') μ :=
      hdom_int.mono' hmeas_y.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    refine ⟨hint, ?_⟩
    rw [← hdom_val]
    exact integral_mono hint.norm hdom_int hpt
  have hD_int_outer : ∀ p' : ℝ, 0 < p' →
      Integrable (fun x : X => |u x| ^ p' * ∫ y : X, k (x - y) * |u y| ^ p' ∂μ) μ := by
    intro p' hp'
    let domO : X → ℝ := (Metric.closedBall (0 : X) R).indicator (fun _ => M ^ p' * (M ^ p' * J2R))
    have hdomO_int : Integrable domO μ := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    have hmeas_inner : StronglyMeasurable (fun x : X => ∫ y : X, k (x - y) * |u y| ^ p' ∂μ) := by
      have hm : Measurable (fun z : X × X => k (z.1 - z.2) * |u z.2| ^ p') :=
        (hk_meas.comp (measurable_fst.sub measurable_snd)).mul
          (((continuous_abs.comp hu_cont).rpow_const (fun _ => Or.inr hp'.le)).measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    have hmeas_O : AEStronglyMeasurable
        (fun x : X => |u x| ^ p' * ∫ y : X, k (x - y) * |u y| ^ p' ∂μ) μ :=
      ((continuous_abs.comp hu_cont).rpow_const (fun _ => Or.inr hp'.le)).aestronglyMeasurable.mul
        hmeas_inner.aestronglyMeasurable
    refine hdomO_int.mono' hmeas_O (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [domO]
    by_cases hx : R < ‖x‖
    · rw [hR_supp x hx, abs_zero, Real.zero_rpow hp'.ne', zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · push Not at hx
      have hxB : x ∈ Metric.closedBall (0 : X) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx
      rw [Set.indicator_of_mem hxB, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hM_bd x) hp'.le)
        ((norm_integral_le_integral_norm _).trans (hinner_int p' hp' x hx).2)
        (norm_nonneg _) (by positivity)
  have hD_pos : ∀ p' : ℝ, 0 < p' → 0 < D p' u := by
    intro p' hp'
    dsimp only [D, pair]
    have hlow_c : 0 < A * (2 * δ) ^ (α - (N : ℝ)) * ((|u x₀| / 2) ^ p') ^ 2 *
        (μ (Metric.ball x₀ δ)).toReal ^ 2 := by positivity
    let c_in : ℝ := A * (2 * δ) ^ (α - (N : ℝ)) * (|u x₀| / 2) ^ p'
    have hc_in_pos : 0 < c_in := by dsimp only [c_in]; positivity
    have hinner_lb : ∀ x ∈ Metric.ball x₀ δ,
        c_in * (μ (Metric.ball x₀ δ)).toReal ≤ ∫ y : X, k (x - y) * |u y| ^ p' ∂μ := by
      intro x hx
      have hx_leR : ‖x‖ ≤ R := by
        by_contra hgt; push Not at hgt
        have h0 := hR_supp x hgt
        have hpos := hδ_val x hx
        rw [h0, abs_zero] at hpos; linarith
      have hint_x := (hinner_int p' hp' x hx_leR).1
      let lowY : X → ℝ := (Metric.ball x₀ δ).indicator (fun _ => c_in)
      have hlowY_int : Integrable lowY μ := by
        rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact integrableOn_const (hs := measure_ball_lt_top.ne)
      have hlowY_val : ∫ y : X, lowY y ∂μ = c_in * (μ (Metric.ball x₀ δ)).toReal := by
        dsimp only [lowY]
        rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, measureReal_def, mul_comm]
      rw [← hlowY_val]
      refine integral_mono_ae hlowY_int hint_x ?_
      have hae_ne : ∀ᵐ y : X ∂μ, y ≠ x := by
        haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        have hzero : (volume : Measure X) ({x} : Set X) = 0 := measure_singleton x
        rw [ae_iff]
        simpa [μ, Set.compl_ofPred] using hzero
      filter_upwards [hae_ne] with y hyx
      dsimp only [lowY]
      by_cases hy : y ∈ Metric.ball x₀ δ
      · rw [Set.indicator_of_mem hy]
        have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
        have hxy_le : ‖x - y‖ ≤ 2 * δ := by
          have hx' : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have hy' : ‖y - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          calc
            ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
            _ ≤ δ + δ := by linarith
            _ = 2 * δ := by ring
        have hk_lb : A * (2 * δ) ^ (α - (N : ℝ)) ≤ k (x - y) := by
          dsimp only [k]
          rw [if_neg hxy_ne]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxy_ne) hxy_le (by linarith)) hA_pos.le
        have hu_lb : (|u x₀| / 2) ^ p' ≤ |u y| ^ p' :=
          Real.rpow_le_rpow hc₀_pos.le (hδ_val y hy) hp'.le
        exact mul_le_mul hk_lb hu_lb (by positivity) (hk_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (hk_nonneg _) (by positivity)
    let lowX : X → ℝ := (Metric.ball x₀ δ).indicator (fun _ =>
      (|u x₀| / 2) ^ p' * (c_in * (μ (Metric.ball x₀ δ)).toReal))
    have hlowX_int : Integrable lowX μ := by
      rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      exact integrableOn_const (hs := measure_ball_lt_top.ne)
    have hle : ∫ x : X, lowX x ∂μ ≤ ∫ x : X, |u x| ^ p' * ∫ y : X, k (x - y) * |u y| ^ p' ∂μ ∂μ := by
      refine integral_mono hlowX_int (hD_int_outer p' hp') fun x => ?_
      dsimp only [lowX]
      by_cases hx : x ∈ Metric.ball x₀ δ
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul (Real.rpow_le_rpow hc₀_pos.le (hδ_val x hx) hp'.le)
          (hinner_lb x hx) (by positivity) (by positivity)
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (by positivity) (integral_nonneg fun y => mul_nonneg (hk_nonneg _) (by positivity))
    dsimp only [lowX] at hle
    rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, measureReal_def] at hle
    have hpos_l : 0 < (μ (Metric.ball x₀ δ)).toReal * ((|u x₀| / 2) ^ p' * (c_in * (μ (Metric.ball x₀ δ)).toReal)) := by
      positivity
    linarith
  have hpart1 : ∀ p' q' : ℝ, adm p' q' → 0 < t p' q' ∧
      (N : ℝ) * S q' (v p' q') = ((N : ℝ) + α) * D p' (v p' q') / (2 * p') ∧
      E p' q' = α / ((N : ℝ) + α) * (t p' q') ^ N * S q' u := by
    intro p' q' hadm'
    obtain ⟨hp1, hq2⟩ := hadm_gt p' q' hadm'
    have hp'_pos : 0 < p' := by linarith
    have hq'_pos : 0 < q' := by linarith
    have hSp : 0 < S q' u := hS_pos q' hq'_pos
    have hDp : 0 < D p' u := hD_pos p' hp'_pos
    let τ : ℝ := t p' q'
    have hτ_pos : 0 < τ := by
      dsimp only [τ, t]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hτα : τ ^ α = 2 * p' * (N : ℝ) * S q' u / (((N : ℝ) + α) * D p' u) := by
      dsimp only [τ, t]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    have hS_scale : S q' (v p' q') = τ ^ N * S q' u := by
      dsimp only [S, v]
      have h1 : ∫ x : X, |u (τ⁻¹ • x)| ^ 2 ∂μ = τ ^ N * ∫ x : X, |u x| ^ 2 ∂μ := by
        rw [integral_scale_addHaar hτ_pos]
        congr 1; congr 1; funext x
        rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
      have h2 : ∫ x : X, |u (τ⁻¹ • x)| ^ q' ∂μ = τ ^ N * ∫ x : X, |u x| ^ q' ∂μ := by
        rw [integral_scale_addHaar hτ_pos]
        congr 1; congr 1; funext x
        rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
      change (∫ x : X, |u (τ⁻¹ • x)| ^ 2 ∂μ) / 2 + (∫ x : X, |u (τ⁻¹ • x)| ^ q' ∂μ) / q' = _
      rw [h1, h2]
      ring
    have hD_scale : D p' (v p' q') = τ ^ N * τ ^ α * D p' u := by
      dsimp only [D, pair, v]
      change ∫ x : X, |u (τ⁻¹ • x)| ^ p' * ∫ y : X, k (x - y) * |u (τ⁻¹ • y)| ^ p' ∂μ ∂μ = _
      rw [integral_scale_addHaar hτ_pos]
      have hinner_sc : ∀ x' : X,
          ∫ y : X, k (τ • x' - y) * |u (τ⁻¹ • y)| ^ p' ∂μ =
            τ ^ α * ∫ y' : X, k (x' - y') * |u y'| ^ p' ∂μ := by
        intro x'
        rw [integral_scale_addHaar hτ_pos]
        have hfun : (fun y' : X => k (τ • x' - τ • y') * |u (τ⁻¹ • (τ • y'))| ^ p') =
            fun y' : X => τ ^ (α - (N : ℝ)) * (k (x' - y') * |u y'| ^ p') := by
          funext y'
          rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul, ← smul_sub]
          dsimp only [k]
          by_cases hxy : x' - y' = 0
          · simp [hxy]
          · have htxy : τ • (x' - y') ≠ 0 := smul_ne_zero hτ_pos.ne' hxy
            rw [if_neg htxy, if_neg hxy, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos,
                Real.mul_rpow hτ_pos.le (norm_nonneg _)]
            ring
        rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast τ N, ← Real.rpow_add hτ_pos]
        have hexp : (N : ℝ) + (α - (N : ℝ)) = α := by ring
        rw [hexp]
      have houter_eq : (fun x' : X =>
          |u (τ⁻¹ • (τ • x'))| ^ p' * ∫ y : X, k (τ • x' - y) * |u (τ⁻¹ • y)| ^ p' ∂μ) =
          fun x' : X => τ ^ α * (|u x'| ^ p' * ∫ y' : X, k (x' - y') * |u y'| ^ p' ∂μ) := by
        funext x'
        rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul, hinner_sc x']
        ring
      rw [houter_eq, integral_const_mul, ← mul_assoc]
    have hD_val : D p' (v p' q') / (2 * p') = (N : ℝ) / ((N : ℝ) + α) * τ ^ N * S q' u := by
      rw [hD_scale, hτα]
      field_simp [hp'_pos.ne', hDp.ne', (show (N : ℝ) + α ≠ 0 by linarith)]
    refine ⟨hτ_pos, ?_, ?_⟩
    · rw [hS_scale, hD_scale, hτα]
      field_simp [hp'_pos.ne', hDp.ne', (show (N : ℝ) + α ≠ 0 by linarith)]
    · dsimp only [E]
      rw [hS_scale, hD_val]
      field_simp [(show (N : ℝ) + α ≠ 0 by linarith)]
      ring
  have hS_lim : Filter.Tendsto (fun j => S (q j) u) Filter.atTop (nhds (S q₀ u)) := by
    obtain ⟨_, hq0_2⟩ := hadm_gt p₀ q₀ hadm0
    have hq0_pos : 0 < q₀ := by linarith
    obtain ⟨Qmax, hQmax_bd⟩ : ∃ Qmax : ℝ, ∀ j, q j ≤ Qmax := by
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hq_lim) 1 one_pos
      let Mfin : ℝ := (Finset.range (N1 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N1)⟩ q
      refine ⟨max Mfin (q₀ + 1), fun j => ?_⟩
      by_cases hj : j ≤ N1
      · exact (Finset.le_sup' q (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
      · have hdist := hN1 j (by omega)
        rw [Real.dist_eq, abs_lt] at hdist
        exact (by linarith : q j ≤ q₀ + 1).trans (le_max_right _ _)
    have hint_q : Filter.Tendsto (fun j => ∫ x : X, |u x| ^ (q j) ∂μ) Filter.atTop
        (nhds (∫ x : X, |u x| ^ q₀ ∂μ)) := by
      let boundQ : X → ℝ := (Metric.closedBall (0 : X) R).indicator (fun _ => M ^ Qmax)
      have hboundQ_int : Integrable boundQ μ := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
      refine MeasureTheory.tendsto_integral_of_dominated_convergence boundQ ?_ hboundQ_int ?_ ?_
      · intro j
        have hqj_pos : 0 < q j := by linarith [(hadm_gt (p j) (q j) (hadm j)).2]
        exact ((continuous_abs.comp hu_cont).rpow_const (fun _ => Or.inr hqj_pos.le)).aestronglyMeasurable
      · intro j
        have hqj_pos : 0 < q j := by linarith [(hadm_gt (p j) (q j) (hadm j)).2]
        refine Filter.Eventually.of_forall fun x => ?_
        dsimp only [boundQ]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hx : R < ‖x‖
        · rw [hR_supp x hx, abs_zero, Real.zero_rpow hqj_pos.ne']
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
        · push Not at hx
          have hxB : x ∈ Metric.closedBall (0 : X) R := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hx
          rw [Set.indicator_of_mem hxB]
          exact (Real.rpow_le_rpow (abs_nonneg _) (hM_bd x) hqj_pos.le).trans
            (Real.rpow_le_rpow_of_exponent_le hM_ge1 (hQmax_bd j))
      · refine Filter.Eventually.of_forall fun x => ?_
        by_cases hux : u x = 0
        · have heq : (fun j => |u x| ^ (q j)) = fun _ => (0 : ℝ) := by
            funext j
            have hqj_pos : 0 < q j := by linarith [(hadm_gt (p j) (q j) (hadm j)).2]
            simp [hux, Real.zero_rpow hqj_pos.ne']
          rw [heq, hux, abs_zero, Real.zero_rpow hq0_pos.ne']
          exact tendsto_const_nhds
        · exact Filter.Tendsto.rpow tendsto_const_nhds hq_lim (Or.inl (abs_pos.mpr hux).ne')
    dsimp only [S]
    exact tendsto_const_nhds.add (hint_q.div hq_lim hq0_pos.ne')
  have hD_lim : Filter.Tendsto (fun j => D (p j) u) Filter.atTop (nhds (D p₀ u)) := by
    obtain ⟨hp0_1, _⟩ := hadm_gt p₀ q₀ hadm0
    have hp0_pos : 0 < p₀ := by linarith
    obtain ⟨Pmax, hPmax_bd⟩ : ∃ Pmax : ℝ, ∀ j, p j ≤ Pmax := by
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hp_lim) 1 one_pos
      let Mfin : ℝ := (Finset.range (N1 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N1)⟩ p
      refine ⟨max Mfin (p₀ + 1), fun j => ?_⟩
      by_cases hj : j ≤ N1
      · exact (Finset.le_sup' p (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
      · have hdist := hN1 j (by omega)
        rw [Real.dist_eq, abs_lt] at hdist
        exact (by linarith : p j ≤ p₀ + 1).trans (le_max_right _ _)
    have hinner_lim : ∀ x : X, ‖x‖ ≤ R →
        Filter.Tendsto (fun j => ∫ y : X, k (x - y) * |u y| ^ (p j) ∂μ) Filter.atTop
          (nhds (∫ y : X, k (x - y) * |u y| ^ p₀ ∂μ)) := by
      intro x hx
      let boundY : X → ℝ := fun y => M ^ Pmax * (Metric.closedBall (0 : X) (2 * R)).indicator k (x - y)
      have hboundY_int : Integrable boundY μ :=
        ((hk_int2R.integrable_indicator measurableSet_closedBall).comp_sub_left x).const_mul _
      refine MeasureTheory.tendsto_integral_of_dominated_convergence boundY ?_ hboundY_int ?_ ?_
      · intro j
        have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
        exact (hinner_int (p j) hpj_pos x hx).1.aestronglyMeasurable
      · intro j
        have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
        refine Filter.Eventually.of_forall fun y => ?_
        dsimp only [boundY]
        by_cases hy : R < ‖y‖
        · rw [hR_supp y hy, abs_zero, Real.zero_rpow hpj_pos.ne', mul_zero, norm_zero]
          exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun z _ => hk_nonneg z) _)
        · push Not at hy
          have hxy : x - y ∈ Metric.closedBall (0 : X) (2 * R) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ R + R := by linarith
              _ = 2 * R := by ring
          rw [Set.indicator_of_mem hxy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _),
              Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (M ^ Pmax)]
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (abs_nonneg _) (hM_bd y) hpj_pos.le).trans
              (Real.rpow_le_rpow_of_exponent_le hM_ge1 (hPmax_bd j))) (hk_nonneg _)
      · refine Filter.Eventually.of_forall fun y => ?_
        by_cases huy : u y = 0
        · have heq : (fun j => k (x - y) * |u y| ^ (p j)) = fun _ => (0 : ℝ) := by
            funext j
            have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
            simp [huy, Real.zero_rpow hpj_pos.ne']
          rw [heq, huy, abs_zero, Real.zero_rpow hp0_pos.ne', mul_zero]
          exact tendsto_const_nhds
        · exact tendsto_const_nhds.mul
            (Filter.Tendsto.rpow tendsto_const_nhds hp_lim (Or.inl (abs_pos.mpr huy).ne'))
    let boundX : X → ℝ := (Metric.closedBall (0 : X) R).indicator (fun _ => M ^ Pmax * (M ^ Pmax * J2R))
    have hboundX_int : Integrable boundX μ := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    dsimp only [D, pair]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence boundX ?_ hboundX_int ?_ ?_
    · intro j
      have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
      exact (hD_int_outer (p j) hpj_pos).aestronglyMeasurable
    · intro j
      have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [boundX]
      by_cases hx : R < ‖x‖
      · rw [hR_supp x hx, abs_zero, Real.zero_rpow hpj_pos.ne', zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · push Not at hx
        have hxB : x ∈ Metric.closedBall (0 : X) R := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hx
        rw [Set.indicator_of_mem hxB, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hMp : M ^ (p j) ≤ M ^ Pmax := Real.rpow_le_rpow_of_exponent_le hM_ge1 (hPmax_bd j)
        exact mul_le_mul ((Real.rpow_le_rpow (abs_nonneg _) (hM_bd x) hpj_pos.le).trans hMp)
          (((norm_integral_le_integral_norm _).trans (hinner_int (p j) hpj_pos x hx).2).trans
            (mul_le_mul_of_nonneg_right hMp hJ2R_nn))
          (norm_nonneg _) (by positivity)
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : R < ‖x‖
      · have hux : u x = 0 := hR_supp x hx
        have heq : (fun j => |u x| ^ (p j) * ∫ y : X, k (x - y) * |u y| ^ (p j) ∂μ) = fun _ => 0 := by
          funext j
          have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
          simp [hux, Real.zero_rpow hpj_pos.ne']
        rw [heq, hux, abs_zero, Real.zero_rpow hp0_pos.ne', zero_mul]
        exact tendsto_const_nhds
      · push Not at hx
        have hpow_lim : Filter.Tendsto (fun j => |u x| ^ (p j)) Filter.atTop (nhds (|u x| ^ p₀)) := by
          by_cases hux : u x = 0
          · have heq : (fun j => |u x| ^ (p j)) = fun _ => 0 := by
              funext j
              have hpj_pos : 0 < p j := by linarith [(hadm_gt (p j) (q j) (hadm j)).1]
              simp [hux, Real.zero_rpow hpj_pos.ne']
            rw [heq, hux, abs_zero, Real.zero_rpow hp0_pos.ne']
            exact tendsto_const_nhds
          · exact Filter.Tendsto.rpow tendsto_const_nhds hp_lim (Or.inl (abs_pos.mpr hux).ne')
        exact hpow_lim.mul (hinner_lim x hx)
  have ht_lim : Filter.Tendsto (fun j => t (p j) (q j)) Filter.atTop (nhds (t p₀ q₀)) := by
    obtain ⟨hp0_1, hq0_2⟩ := hadm_gt p₀ q₀ hadm0
    have hSp0 : 0 < S q₀ u := hS_pos q₀ (by linarith)
    have hDp0 : 0 < D p₀ u := hD_pos p₀ (by linarith)
    have hnum_lim : Filter.Tendsto (fun j => 2 * p j * (N : ℝ) * S (q j) u) Filter.atTop
        (nhds (2 * p₀ * (N : ℝ) * S q₀ u)) :=
      (((tendsto_const_nhds.mul hp_lim).mul tendsto_const_nhds).mul hS_lim)
    have hden_lim : Filter.Tendsto (fun j => ((N : ℝ) + α) * D (p j) u) Filter.atTop
        (nhds (((N : ℝ) + α) * D p₀ u)) :=
      tendsto_const_nhds.mul hD_lim
    have hrat_lim := hnum_lim.div hden_lim (by positivity : ((N : ℝ) + α) * D p₀ u ≠ 0)
    have hrat_pos : 0 < 2 * p₀ * (N : ℝ) * S q₀ u / (((N : ℝ) + α) * D p₀ u) := by
      have hp0_pos : 0 < p₀ := by linarith
      positivity
    dsimp only [t]
    exact hrat_lim.rpow tendsto_const_nhds (Or.inl hrat_pos.ne')
  have hE_lim : Filter.Tendsto (fun j => E (p j) (q j)) Filter.atTop (nhds (E p₀ q₀)) := by
    have hE_eq : (fun j => E (p j) (q j)) =
        fun j => α / ((N : ℝ) + α) * (t (p j) (q j)) ^ N * S (q j) u := by
      funext j
      exact (hpart1 (p j) (q j) (hadm j)).2.2
    have hE0_eq : E p₀ q₀ = α / ((N : ℝ) + α) * (t p₀ q₀) ^ N * S q₀ u :=
      (hpart1 p₀ q₀ hadm0).2.2
    rw [hE_eq, hE0_eq]
    exact (tendsto_const_nhds.mul (ht_lim.pow N)).mul hS_lim
  exact ⟨hpart1, ht_lim, hE_lim⟩
