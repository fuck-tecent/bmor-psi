import Conjectures.Tfc.RedRadiusCompactGraph.Basic
import Conjectures.Tfc.RedRadiusCompactGraph.RadialCompact
import Conjectures.Tfc.RedRadiusCompactGraph.EulerLagrange
import Conjectures.Tfc.RedRadiusCompactGraph.Approx
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RedRadius

private lemma rpow_tendsto_of_nonneg {a qseq : ℕ → ℝ} {x q : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hq : ∀ k, 1 ≤ qseq k) (hq0 : 1 ≤ q)
    (hlim_a : Tendsto a atTop (nhds x)) (hlim_q : Tendsto qseq atTop (nhds q)) :
    Tendsto (fun k => (a k) ^ (qseq k)) atTop (nhds (x ^ q)) := by
  have hx0 : 0 ≤ x := ge_of_tendsto' hlim_a ha
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.zero_rpow (by linarith)]
    refine squeeze_zero' (Eventually.of_forall fun k => Real.rpow_nonneg (ha k) _) ?_ hlim_a
    have hev : ∀ᶠ k in atTop, a k ≤ 1 :=
      (tendsto_order.mp hlim_a).2 1 zero_lt_one |>.mono fun _ h => h.le
    filter_upwards [hev] with k hk
    calc (a k) ^ (qseq k) ≤ (a k) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (ha k) hk zero_le_one (hq k)
      _ = a k := Real.rpow_one _
  · exact hlim_a.rpow hlim_q (Or.inl hxpos.ne')

private lemma fatou_ofReal_liminf {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf_m : ∀ k, Measurable (f k)) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∀ k, Integrable (f k) μ)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (nhds (g x)))
    {B : ℝ} (_hB : 0 ≤ B) (hbdd : ∀ k, ∫ x : X, f k x ≤ B) :
    Integrable g μ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (∫ x : X, g x) - ε ≤ ∫ x : X, f k x := by
  have hfatou : ∫⁻ x : X, ENNReal.ofReal (g x) ∂μ ≤
      liminf (fun k => ∫⁻ x : X, ENNReal.ofReal (f k x) ∂μ) atTop := by
    have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) = liminf (fun k => ENNReal.ofReal (f k x)) atTop := by
      filter_upwards [hconv] with x hx
      have ht : Tendsto (fun k => ENNReal.ofReal (f k x)) atTop (nhds (ENNReal.ofReal (g x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
      exact ht.liminf_eq.symm
    calc ∫⁻ x : X, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x : X, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := lintegral_congr_ae hpt
      _ ≤ liminf (fun k => ∫⁻ x : X, ENNReal.ofReal (f k x) ∂μ) atTop :=
          lintegral_liminf_le fun k => ENNReal.continuous_ofReal.measurable.comp (hf_m k)
  have hlint_eq : ∀ k, ∫⁻ x : X, ENNReal.ofReal (f k x) ∂μ = ENNReal.ofReal (∫ x : X, f k x) :=
    fun k => (ofReal_integral_eq_lintegral_ofReal (hf_int k) (Eventually.of_forall (hf_nn k))).symm
  simp_rw [hlint_eq] at hfatou
  have hliminf_le : liminf (fun k => ENNReal.ofReal (∫ x : X, f k x)) atTop ≤ ENNReal.ofReal B := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (hbdd k))
  have hg_lt : ∫⁻ x : X, ENNReal.ofReal (g x) ∂μ < ⊤ :=
    (hfatou.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top
  have hg_int : Integrable g μ := by
    refine ⟨hg_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)]
    exact hg_lt
  refine ⟨hg_int, fun ε hε => ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)] at hfatou
  by_cases hneg : (∫ x : X, g x) - ε ≤ 0
  · exact Eventually.of_forall fun k => hneg.trans (integral_nonneg (hf_nn k))
  · push Not at hneg
    have hlt : ENNReal.ofReal ((∫ x : X, g x) - ε) < ENNReal.ofReal (∫ x : X, g x) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal ((∫ x : X, g x) - ε) < ENNReal.ofReal (∫ x : X, f k x) :=
      eventually_lt_of_lt_liminf (hlt.trans_le hfatou)
    filter_upwards [hev] with k hk
    have hfk_pos : 0 < ∫ x : X, f k x := by
      by_contra h0; push Not at h0
      have hzero : ENNReal.ofReal (∫ x : X, f k x) = 0 := ENNReal.ofReal_eq_zero.mpr h0
      rw [hzero] at hk; exact not_lt_bot hk
    exact ((ENNReal.ofReal_lt_ofReal_iff hfk_pos).mp hk).le

private lemma mInf_upper_semicont {qseq : ℕ → ℝ} {q : ℝ}
    (hqseq : ∀ k, qseq k ∈ I) (hq : q ∈ I) (hlim : Tendsto qseq atTop (nhds q))
    {w : X → ℝ} (hw : admissible q w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, mInf (qseq k) ≤ E q w + ε := by
  have hCpos : 0 < C q w := C_pos hq hw.1 hw.2.2.1
  have hDpos : 0 < D w := D_pos (q_gt_nine hq).le hw.1 hw.2.1 hw.2.2.1
  have hEJ : E q w = J q w := E_eq_J_of_P_zero hCpos hw.2.2.2
  -- Continuity of (m2, mq, d) ↦ (729/4) * (m2/2 + mq/q)^4 / d^3 at (mass2 w, massQ q w, D w)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p => (729 / 4 : ℝ) * (p.1 / 2 + p.2.1 / q) ^ 4 / p.2.2 ^ 3
  have hΦ_cont : ContinuousAt Φ (mass2 w, massQ q w, D w) := by
    have hnum : ContinuousAt (fun p : ℝ × ℝ × ℝ => (729 / 4 : ℝ) * (p.1 / 2 + p.2.1 / q) ^ 4)
        (mass2 w, massQ q w, D w) :=
      continuousAt_const.mul
        ((((continuous_fst.continuousAt.div_const 2).add
          ((continuous_fst.comp continuous_snd).continuousAt.div_const q))).pow 4)
    have hden : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2 ^ 3) (mass2 w, massQ q w, D w) :=
      (continuous_snd.comp continuous_snd).continuousAt.pow 3
    exact hnum.div hden (pow_pos hDpos 3).ne'
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 2) (by linarith)
  obtain ⟨h, M, L, R, hM, hL, hR, hh_bd, hh_supp, hh_lip, hhnz, h2, hq', hD, _⟩ :=
    approx_lipschitz_compact hq hw.1 hw.2.1 hw.2.2.1 hδ
  have hJ_close : J q h < E q w + ε / 2 := by
    have hdist : dist (mass2 h, massQ q h, D h) (mass2 w, massQ q w, D w) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨h2, hq', hD⟩
    have hval := hδ_spec hdist
    rw [Real.dist_eq] at hval
    have h1 : Φ (mass2 h, massQ q h, D h) = J q h := rfl
    have h2' : Φ (mass2 w, massQ q w, D w) = J q w := rfl
    rw [h1, h2', ← hEJ] at hval
    linarith [(abs_lt.mp hval).2]
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro x r hr
    refine ⟨r / (L + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hxy : ‖y - x‖ < r / (L + 1) := by simpa [dist_eq_norm] using hy
    calc |h y - h x| ≤ L * ‖y - x‖ := hh_lip y x
      _ ≤ L * (r / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (r / (L + 1)) := by nlinarith [div_pos hr (by linarith : 0 < L + 1)]
      _ = r := mul_div_cancel₀ r (by linarith)
  have hh_mem : ∀ r : ℝ, 0 < r → MemLp h (ENNReal.ofReal r) μ := fun r hr => by
    refine memLp_of_integrable_rpow hr hh_cont.aestronglyMeasurable ?_
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => M ^ r)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' ((continuous_abs.measurable.comp hh_cont.measurable).pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (hh_bd x).1]
      exact Real.rpow_le_rpow (hh_bd x).1 (hh_bd x).2 hr.le
    · rw [Set.indicator_of_notMem hx]
      have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
      rw [hh_supp x hgt.le, abs_zero, Real.zero_rpow hr.ne']
  have hh2 : MemLp h 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hh_mem 2 (by norm_num)
  have hmassQ_lim : Tendsto (fun k => massQ (qseq k) h) atTop (nhds (massQ q h)) := by
    let Bpow : ℝ := max 1 (M ^ (21 / 2 : ℝ))
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => Bpow)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine tendsto_integral_of_dominated_convergence
      (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => Bpow))
      (fun k => ((continuous_abs.measurable.comp hh_cont.measurable).pow_const (qseq k)).aestronglyMeasurable)
      hdom (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hx : x ∈ Metric.closedBall (0 : X) R
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (hh_bd x).1]
        rcases le_or_gt (h x) 1 with h1 | h1
        · exact (Real.rpow_le_one (hh_bd x).1 h1 (q_pos (hqseq k)).le).trans (le_max_left _ _)
        · calc (h x) ^ (qseq k) ≤ (h x) ^ (21 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1.le (hqseq k).2
            _ ≤ M ^ (21 / 2 : ℝ) := Real.rpow_le_rpow (hh_bd x).1 (hh_bd x).2 (by norm_num)
            _ ≤ Bpow := le_max_right _ _
      · rw [Set.indicator_of_notMem hx]
        have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
        rw [hh_supp x hgt.le, abs_zero, Real.zero_rpow (q_pos (hqseq k)).ne']
    · exact rpow_tendsto_of_nonneg (fun _ => abs_nonneg _) (fun k => by linarith [(hqseq k).1])
        (by linarith [hq.1]) tendsto_const_nhds hlim
  have hC_lim : Tendsto (fun k => C (qseq k) h) atTop (nhds (C q h)) := by
    unfold C
    exact tendsto_const_nhds.add (hmassQ_lim.div hlim (q_pos hq).ne')
  have hDh_pos : 0 < D h := D_pos (q_gt_nine hq).le hh2 (hh_mem q (q_pos hq)) hhnz
  have hJ_lim : Tendsto (fun k => J (qseq k) h) atTop (nhds (J q h)) := by
    unfold J
    exact ((hC_lim.pow 4).const_mul (729 / 4 : ℝ)).div_const ((D h) ^ 3)
  have hev : ∀ᶠ k in atTop, J (qseq k) h < E q w + ε :=
    (tendsto_order.mp hJ_lim).2 (E q w + ε) (by linarith)
  filter_upwards [hev] with k hk
  exact (mInf_le_J (hqseq k) hh2 (hh_mem (qseq k) (q_pos (hqseq k))) hhnz).trans hk.le

private lemma scheffe_V_tendsto {v : ℕ → X → ℝ} {u : X → ℝ}
    (hv2 : ∀ k, MemLp (v k) 2 μ) (hu2 : MemLp u 2 μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k => v k x) atTop (nhds (u x)))
    (hm2 : Tendsto (fun k => mass2 (v k)) atTop (nhds (mass2 u))) :
    Tendsto (fun k => V (v k)) atTop (nhds (V u)) := by
  have hpos_part : Tendsto (fun k => ∫ x : X, max (0 : ℝ) ((u x) ^ 2 - (v k x) ^ 2)) atTop (nhds 0) := by
    rw [show (nhds (0 : ℝ)) = nhds (∫ _ : X, (0 : ℝ)) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => |u x| ^ (2 : ℕ))
      (fun k => (continuous_const.max continuous_id).comp_aestronglyMeasurable
        ((hu2.aestronglyMeasurable.pow 2).sub ((hv2 k).aestronglyMeasurable.pow 2)))
      (integrable_sq_of_memLp hu2)
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (le_max_left (0 : ℝ) _), sq_abs]
      exact max_le (sq_nonneg _) (by linarith [sq_nonneg (v k x)])
    · filter_upwards [hae] with x hx
      have hsq : Tendsto (fun k => (u x) ^ 2 - (v k x) ^ 2) atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := (u x) ^ 2)).sub (hx.pow 2)
        rwa [sub_self] at h
      simpa [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hsq
  have hL1_sq : Tendsto (fun k => ∫ x : X, |(v k x) ^ 2 - (u x) ^ 2|) atTop (nhds 0) := by
    have heq : ∀ k, ∫ x : X, |(v k x) ^ 2 - (u x) ^ 2| =
        (mass2 (v k) - mass2 u) + 2 * ∫ x : X, max (0 : ℝ) ((u x) ^ 2 - (v k x) ^ 2) := by
      intro k
      have hv_sq : Integrable (fun x : X => (v k x) ^ 2) μ := by
        simpa only [sq_abs] using integrable_sq_of_memLp (hv2 k)
      have hu_sq : Integrable (fun x : X => (u x) ^ 2) μ := by
        simpa only [sq_abs] using integrable_sq_of_memLp hu2
      have hmax_int : Integrable (fun x : X => max (0 : ℝ) ((u x) ^ 2 - (v k x) ^ 2)) μ := by
        refine hu_sq.mono' ((continuous_const.max continuous_id).comp_aestronglyMeasurable
          (hu_sq.aestronglyMeasurable.sub hv_sq.aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (sq_nonneg _) (by linarith [sq_nonneg (v k x)])
      have hm2_v : mass2 (v k) = ∫ x : X, (v k x) ^ 2 := by unfold mass2; simp only [sq_abs]
      have hm2_u : mass2 u = ∫ x : X, (u x) ^ 2 := by unfold mass2; simp only [sq_abs]
      have hdiff_int : Integrable (fun x : X => (v k x) ^ 2 - (u x) ^ 2) μ := hv_sq.sub hu_sq
      have h2max_int : Integrable (fun x : X => 2 * max (0 : ℝ) ((u x) ^ 2 - (v k x) ^ 2)) μ :=
        hmax_int.const_mul 2
      rw [hm2_v, hm2_u, ← integral_sub hv_sq hu_sq, ← integral_const_mul,
        ← integral_add hdiff_int h2max_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rcases le_total ((v k x) ^ 2) ((u x) ^ 2) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
    simp_rw [heq]
    have h1 : Tendsto (fun k => mass2 (v k) - mass2 u) atTop (nhds 0) := by
      simpa [sub_self] using hm2.sub_const (mass2 u)
    simpa [mul_zero, add_zero] using h1.add (hpos_part.const_mul 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1_sq ε hε
  refine ⟨N₀, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN₀ k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  exact (abs_V_sub_le (hv2 k) hu2).trans_lt h1

private lemma extract_ground_limit {qseq : ℕ → ℝ} {q : ℝ}
    (hqseq : ∀ k, qseq k ∈ I) (hq : q ∈ I) (hlim : Tendsto qseq atTop (nhds q))
    (wseq : ℕ → X → ℝ) (hw_adm : ∀ k, admissible (qseq k) (wseq k))
    (hmin_seq : Tendsto (fun k => E (qseq k) (wseq k) - mInf (qseq k)) atTop (nhds 0)) :
    ∃ (l : ℕ → ℕ) (u : X → ℝ), StrictMono l ∧ ground q u ∧
      Tendsto (fun j => V (wseq (l j))) atTop (nhds (V u)) := by
  classical
  -- Step 1: Approximate & symmetrize each wseq k by radial nonincreasing f_k
  have hex_rad : ∀ k : ℕ, ∃ f : ℝ → ℝ, Continuous (fun x : X => f ‖x‖) ∧ AntitoneOn f (Ioi 0) ∧
      (∀ r, 0 < r → 0 ≤ f r) ∧
      MemLp (fun x : X => f ‖x‖) 2 μ ∧ MemLp (fun x : X => f ‖x‖) (ENNReal.ofReal (qseq k)) μ ∧
      ¬ ((fun x : X => f ‖x‖) =ᵐ[μ] (fun _ => (0 : ℝ))) ∧
      |mass2 (fun x : X => f ‖x‖) - mass2 (wseq k)| < min (1 / ((k : ℝ) + 1)) (D (wseq k) / 4) ∧
      |massQ (qseq k) (fun x : X => f ‖x‖) - massQ (qseq k) (wseq k)| < min (1 / ((k : ℝ) + 1)) (D (wseq k) / 4) ∧
      |V (fun x : X => f ‖x‖) - V (wseq k)| < min (1 / ((k : ℝ) + 1)) (D (wseq k) / 4) ∧
      D (wseq k) - min (1 / ((k : ℝ) + 1)) (D (wseq k) / 4) < D (fun x : X => f ‖x‖) := by
    intro k
    have hDpos := D_pos (q_gt_nine (hqseq k)).le (hw_adm k).1 (hw_adm k).2.1 (hw_adm k).2.2.1
    exact approx_radial_symmetrize (hqseq k) (hw_adm k).1 (hw_adm k).2.1 (hw_adm k).2.2.1
      (lt_min (by positivity) (by positivity))
  let f : ℕ → ℝ → ℝ := fun k => (hex_rad k).choose
  let v : ℕ → X → ℝ := fun k x => f k ‖x‖
  have hv_cont : ∀ k, Continuous (v k) := fun k => (hex_rad k).choose_spec.1
  have hf_anti : ∀ k, AntitoneOn (f k) (Ioi 0) := fun k => (hex_rad k).choose_spec.2.1
  have hf_nn : ∀ k r, 0 < r → 0 ≤ f k r := fun k => (hex_rad k).choose_spec.2.2.1
  have hv2 : ∀ k, MemLp (v k) 2 μ := fun k => (hex_rad k).choose_spec.2.2.2.1
  have hvq : ∀ k, MemLp (v k) (ENNReal.ofReal (qseq k)) μ := fun k => (hex_rad k).choose_spec.2.2.2.2.1
  have hvnz : ∀ k, ¬ (v k =ᵐ[μ] (fun _ => (0 : ℝ))) := fun k => (hex_rad k).choose_spec.2.2.2.2.2.1
  have hv_m2 : ∀ k, |mass2 (v k) - mass2 (wseq k)| < 1 / ((k : ℝ) + 1) :=
    fun k => (hex_rad k).choose_spec.2.2.2.2.2.2.1.trans_le (min_le_left _ _)
  have hv_mQ : ∀ k, |massQ (qseq k) (v k) - massQ (qseq k) (wseq k)| < 1 / ((k : ℝ) + 1) :=
    fun k => (hex_rad k).choose_spec.2.2.2.2.2.2.2.1.trans_le (min_le_left _ _)
  have hv_V : ∀ k, |V (v k) - V (wseq k)| < 1 / ((k : ℝ) + 1) :=
    fun k => (hex_rad k).choose_spec.2.2.2.2.2.2.2.2.1.trans_le (min_le_left _ _)
  have hv_D_lb : ∀ k, D (wseq k) - min (1 / ((k : ℝ) + 1)) (D (wseq k) / 4) < D (v k) :=
    fun k => (hex_rad k).choose_spec.2.2.2.2.2.2.2.2.2
  -- Step 2: Uniform bounds on C, D, mass2, massQ(19/2)
  have hE_bdd : ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ k, E (qseq k) (wseq k) ≤ M₁ := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmin_seq 1 zero_lt_one
    let finMax : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      (fun k => E (qseq k) (wseq k))
    refine ⟨max finMax (MMax + 1) + 1, by linarith [MMax_pos, le_max_right finMax (MMax + 1)], fun k => ?_⟩
    by_cases hk : k < N₀ + 1
    · have hle : E (qseq k) (wseq k) ≤ finMax :=
        Finset.le_sup' (fun j => E (qseq j) (wseq j)) (Finset.mem_range.mpr hk)
      linarith [le_max_left finMax (MMax + 1)]
    · have hge : N₀ ≤ k := by omega
      have h1 := hN₀ k hge
      rw [Real.dist_eq, sub_zero] at h1
      have h2 := (abs_lt.mp h1).2
      have h3 := mInf_le_MMax (hqseq k)
      linarith [le_max_right finMax (MMax + 1)]
  obtain ⟨M₁, hM₁, hE_le⟩ := hE_bdd
  have hC_diff : Tendsto (fun k => C (qseq k) (v k) - C (qseq k) (wseq k)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ => 1 / ((k : ℝ) + 1)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs]
    unfold C
    have hq_ge : (2 : ℝ) ≤ qseq k := (q_gt_two (hqseq k)).le
    have h1 := hv_m2 k
    have h2 := hv_mQ k
    have hsplit : mass2 (v k) / 2 + massQ (qseq k) (v k) / qseq k -
        (mass2 (wseq k) / 2 + massQ (qseq k) (wseq k) / qseq k) =
        (mass2 (v k) - mass2 (wseq k)) / 2 + (massQ (qseq k) (v k) - massQ (qseq k) (wseq k)) / qseq k := by ring
    rw [hsplit]
    calc |(mass2 (v k) - mass2 (wseq k)) / 2 + (massQ (qseq k) (v k) - massQ (qseq k) (wseq k)) / qseq k|
        ≤ |(mass2 (v k) - mass2 (wseq k)) / 2| + |(massQ (qseq k) (v k) - massQ (qseq k) (wseq k)) / qseq k| :=
          abs_add_le _ _
      _ = |mass2 (v k) - mass2 (wseq k)| / 2 + |massQ (qseq k) (v k) - massQ (qseq k) (wseq k)| / qseq k := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (q_pos (hqseq k))]
      _ ≤ (1 / ((k : ℝ) + 1)) / 2 + (1 / ((k : ℝ) + 1)) / 2 := by gcongr
      _ = 1 / ((k : ℝ) + 1) := by ring
  have hCv_bdd : ∀ k, C (qseq k) (v k) ≤ 4 * M₁ + 1 := by
    intro k
    have hCw : C (qseq k) (wseq k) ≤ 4 * M₁ := by
      have := hE_le k
      rw [E_eq_quarter_C_of_P_zero (hw_adm k).2.2.2] at this
      linarith
    have hdiff : |C (qseq k) (v k) - C (qseq k) (wseq k)| ≤ 1 := by
      have h1 := hv_m2 k; have h2 := hv_mQ k; have hq2 := (q_gt_two (hqseq k)).le
      have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      unfold C
      have hsplit : mass2 (v k) / 2 + massQ (qseq k) (v k) / qseq k -
          (mass2 (wseq k) / 2 + massQ (qseq k) (wseq k) / qseq k) =
          (mass2 (v k) - mass2 (wseq k)) / 2 + (massQ (qseq k) (v k) - massQ (qseq k) (wseq k)) / qseq k := by ring
      rw [hsplit]
      calc |(mass2 (v k) - mass2 (wseq k)) / 2 + (massQ (qseq k) (v k) - massQ (qseq k) (wseq k)) / qseq k|
          ≤ |mass2 (v k) - mass2 (wseq k)| / 2 + |massQ (qseq k) (v k) - massQ (qseq k) (wseq k)| / qseq k := by
            simpa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (q_pos (hqseq k))] using
              abs_add_le ((mass2 (v k) - mass2 (wseq k)) / 2) ((massQ (qseq k) (v k) - massQ (qseq k) (wseq k)) / qseq k)
        _ ≤ 1 / 2 + 1 / 2 := by
            have ha : |mass2 (v k) - mass2 (wseq k)| / 2 ≤ 1 / 2 := by linarith
            have hb : |massQ (qseq k) (v k) - massQ (qseq k) (wseq k)| / qseq k ≤ 1 / 2 := by
              calc |massQ (qseq k) (v k) - massQ (qseq k) (wseq k)| / qseq k
                  ≤ 1 / qseq k := div_le_div_of_nonneg_right (by linarith) (q_pos (hqseq k)).le
                _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hq2
            linarith
        _ = 1 := by norm_num
    linarith [(abs_le.mp hdiff).2]
  -- Uniform L^2 and L^(19/2) bounds for radial_compact_extract
  let B2 : ℝ := 2 * (4 * M₁ + 1)
  let Bq : ℝ := 13 * (4 * M₁ + 1)
  have hB2 : 0 < B2 := by positivity
  have hBq : 0 < Bq := by positivity
  have hv_m2_le : ∀ k, mass2 (v k) ≤ B2 := fun k => by
    have hC := hCv_bdd k
    unfold C at hC
    have hq0 : 0 ≤ massQ (qseq k) (v k) / qseq k := div_nonneg (massQ_nonneg _ _) (q_pos (hqseq k)).le
    dsimp only [B2]; linarith
  have hv192 : ∀ k, MemLp (v k) (ENNReal.ofReal (19 / 2 : ℝ)) μ := fun k =>
    memLp_rpow_between (by norm_num) (hqseq k).1 (hv2 k) (hvq k)
  have hv_m192_le : ∀ k, massQ (19 / 2 : ℝ) (v k) ≤ Bq := fun k => by
    have hint192 := integrable_rpow_of_memLp (by norm_num) (hv192 k)
    have hint2 := integrable_sq_of_memLp (hv2 k)
    have hintq := integrable_rpow_of_memLp (q_pos (hqseq k)) (hvq k)
    have hle : massQ (19 / 2 : ℝ) (v k) ≤ mass2 (v k) + massQ (qseq k) (v k) := by
      unfold massQ mass2
      rw [← integral_add hint2 hintq]
      exact integral_mono hint192 (hint2.add hintq) fun x =>
        rpow_le_sq_add_rpow (abs_nonneg _) (by norm_num) (hqseq k).1
    have hC := hCv_bdd k
    unfold C at hC
    have hqle : qseq k ≤ 21 / 2 := (hqseq k).2
    have hqp := q_pos (hqseq k)
    have hmq : massQ (qseq k) (v k) ≤ (21 / 2) * (massQ (qseq k) (v k) / qseq k) := by
      rw [mul_div_assoc', le_div_iff₀ hqp]
      nlinarith [massQ_nonneg (qseq k) (v k)]
    dsimp only [Bq]; linarith [mass2_nonneg (v k)]
  -- Step 3: Show D(v k) - D(wseq k) → 0
  have hD_diff : Tendsto (fun k => D (v k) - D (wseq k)) atTop (nhds 0) := by
    -- Lower bound: -(1/(k+1)) < D(v k) - D(wseq k)
    -- Upper bound: D(v k)^3 ≤ (729/4) * C(v k)^4 / mInf(qseq k), while D(wseq k)^3 = (729/4) * C(wseq k)^4 / E(wseq k)
    have hcube_ub : Tendsto (fun k => max (0 : ℝ) ((D (v k)) ^ 3 - (D (wseq k)) ^ 3)) atTop (nhds 0) := by
      have hterm : Tendsto (fun k => (729 / 4 : ℝ) * (C (qseq k) (v k)) ^ 4 / mInf (qseq k) -
          (729 / 4 : ℝ) * (C (qseq k) (wseq k)) ^ 4 / E (qseq k) (wseq k)) atTop (nhds 0) := by
        -- Write as difference of two ratios whose numerators differ by o(1) and denominators differ by o(1) and stay ≥ cMin/4!
        let Mnum : ℝ := (4 * M₁ + 1) ^ 4
        have hnum_diff : Tendsto (fun k => (C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4) atTop (nhds 0) := by
          have hfact : ∀ k, |(C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4| ≤
              4 * (4 * M₁ + 1) ^ 3 * |C (qseq k) (v k) - C (qseq k) (wseq k)| := by
            intro k
            have ha0 := C_nonneg (hqseq k) (v k)
            have haM := hCv_bdd k
            have hb0 := C_nonneg (hqseq k) (wseq k)
            have hbM : C (qseq k) (wseq k) ≤ 4 * M₁ + 1 := by
              have := hE_le k; rw [E_eq_quarter_C_of_P_zero (hw_adm k).2.2.2] at this; linarith
            have hfac : (C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4 =
                (C (qseq k) (v k) - C (qseq k) (wseq k)) *
                  ((C (qseq k) (v k)) ^ 3 + (C (qseq k) (v k)) ^ 2 * C (qseq k) (wseq k) +
                    C (qseq k) (v k) * (C (qseq k) (wseq k)) ^ 2 + (C (qseq k) (wseq k)) ^ 3) := by ring
            rw [hfac, abs_mul]
            have hcub : |(C (qseq k) (v k)) ^ 3 + (C (qseq k) (v k)) ^ 2 * C (qseq k) (wseq k) +
                C (qseq k) (v k) * (C (qseq k) (wseq k)) ^ 2 + (C (qseq k) (wseq k)) ^ 3| ≤
                4 * (4 * M₁ + 1) ^ 3 := by
              rw [abs_of_nonneg (by positivity)]
              nlinarith [pow_le_pow_left₀ ha0 haM 3, pow_le_pow_left₀ hb0 hbM 3,
                pow_le_pow_left₀ ha0 haM 2, pow_le_pow_left₀ hb0 hbM 2]
            nlinarith [abs_nonneg (C (qseq k) (v k) - C (qseq k) (wseq k))]
          refine squeeze_zero_norm (fun k => hfact k) ?_
          simpa [mul_zero] using (hC_diff.abs.const_mul (4 * (4 * M₁ + 1) ^ 3))
        refine squeeze_zero_norm' (a := fun k : ℕ => (729 / 4 : ℝ) *
            (|(C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4| / (cMin / 4) +
              (4 * M₁ + 1) ^ 4 * |E (qseq k) (wseq k) - mInf (qseq k)| / (cMin / 4) ^ 2)) ?_ ?_
        · refine Eventually.of_forall fun k => ?_
          rw [Real.norm_eq_abs]
          have hmpos : cMin / 4 ≤ mInf (qseq k) := mInf_ge_cMin_quarter (hqseq k)
          have hEpos : cMin / 4 ≤ E (qseq k) (wseq k) := E_ge_cMin_quarter (hqseq k) (hw_adm k)
          have hc4 : 0 < cMin / 4 := by linarith [cMin_pos]
          have hm0 : 0 < mInf (qseq k) := hc4.trans_le hmpos
          have hE0 : 0 < E (qseq k) (wseq k) := hc4.trans_le hEpos
          have hCw_le : C (qseq k) (wseq k) ≤ 4 * M₁ + 1 := by
            have := hE_le k; rw [E_eq_quarter_C_of_P_zero (hw_adm k).2.2.2] at this; linarith
          have hsplit : (729 / 4 : ℝ) * (C (qseq k) (v k)) ^ 4 / mInf (qseq k) -
              (729 / 4 : ℝ) * (C (qseq k) (wseq k)) ^ 4 / E (qseq k) (wseq k) =
              (729 / 4 : ℝ) * (((C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4) / mInf (qseq k) +
                (C (qseq k) (wseq k)) ^ 4 * (E (qseq k) (wseq k) - mInf (qseq k)) / (mInf (qseq k) * E (qseq k) (wseq k))) := by
            field_simp [hm0.ne', hE0.ne']; ring
          rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 729 / 4)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc |((C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4) / mInf (qseq k) +
                  (C (qseq k) (wseq k)) ^ 4 * (E (qseq k) (wseq k) - mInf (qseq k)) / (mInf (qseq k) * E (qseq k) (wseq k))|
              ≤ |((C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4) / mInf (qseq k)| +
                  |(C (qseq k) (wseq k)) ^ 4 * (E (qseq k) (wseq k) - mInf (qseq k)) / (mInf (qseq k) * E (qseq k) (wseq k))| :=
                abs_add_le _ _
            _ = |(C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4| / mInf (qseq k) +
                  (C (qseq k) (wseq k)) ^ 4 * |E (qseq k) (wseq k) - mInf (qseq k)| / (mInf (qseq k) * E (qseq k) (wseq k)) := by
                rw [abs_div, abs_div, abs_mul, abs_of_pos hm0, abs_of_pos (mul_pos hm0 hE0),
                  abs_of_nonneg (pow_nonneg (C_nonneg (hqseq k) (wseq k)) 4)]
            _ ≤ |(C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4| / (cMin / 4) +
                  (4 * M₁ + 1) ^ 4 * |E (qseq k) (wseq k) - mInf (qseq k)| / (cMin / 4) ^ 2 := by
                refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hc4 hmpos) ?_
                have hden : (cMin / 4) ^ 2 ≤ mInf (qseq k) * E (qseq k) (wseq k) := by nlinarith
                have hnum : (C (qseq k) (wseq k)) ^ 4 * |E (qseq k) (wseq k) - mInf (qseq k)| ≤
                    (4 * M₁ + 1) ^ 4 * |E (qseq k) (wseq k) - mInf (qseq k)| :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (C_nonneg (hqseq k) (wseq k)) hCw_le 4) (abs_nonneg _)
                exact (div_le_div_of_nonneg_right hnum (mul_pos hm0 hE0).le).trans
                  (div_le_div_of_nonneg_left (by positivity) (pow_pos hc4 2) hden)
        · have h1 : Tendsto (fun k => |(C (qseq k) (v k)) ^ 4 - (C (qseq k) (wseq k)) ^ 4| / (cMin / 4)) atTop (nhds 0) := by
            simpa [zero_div] using (hnum_diff.abs.div_const (cMin / 4))
          have h2 : Tendsto (fun k => (4 * M₁ + 1) ^ 4 * |E (qseq k) (wseq k) - mInf (qseq k)| / (cMin / 4) ^ 2) atTop (nhds 0) := by
            simpa [mul_zero, zero_div] using ((hmin_seq.abs.const_mul ((4 * M₁ + 1) ^ 4)).div_const ((cMin / 4) ^ 2))
          simpa [add_zero, mul_zero] using (h1.add h2).const_mul (729 / 4 : ℝ)
      have hterm_pos : Tendsto (fun k => max (0 : ℝ) ((729 / 4 : ℝ) * (C (qseq k) (v k)) ^ 4 / mInf (qseq k) -
          (729 / 4 : ℝ) * (C (qseq k) (wseq k)) ^ 4 / E (qseq k) (wseq k))) atTop (nhds 0) := by
        simpa [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hterm
      refine squeeze_zero (fun k => le_max_left _ _) (fun k => ?_) hterm_pos
      refine max_le (le_max_left _ _) ?_
      refine le_trans ?_ (le_max_right _ _)
      have hDv_le : (D (v k)) ^ 3 ≤ (729 / 4 : ℝ) * (C (qseq k) (v k)) ^ 4 / mInf (qseq k) := by
        have hJ := mInf_le_J (hqseq k) (hv2 k) (hvq k) (hvnz k)
        unfold J at hJ
        have hDv0 : 0 < D (v k) := D_pos (q_gt_nine (hqseq k)).le (hv2 k) (hvq k) (hvnz k)
        have hm0 : 0 < mInf (qseq k) := mInf_pos (hqseq k)
        have hmul : mInf (qseq k) * (D (v k)) ^ 3 ≤ (729 / 4 : ℝ) * (C (qseq k) (v k)) ^ 4 :=
          (le_div_iff₀ (pow_pos hDv0 3)).mp hJ
        exact (le_div_iff₀ hm0).mpr (by linarith)
      have hDw_eq : (D (wseq k)) ^ 3 = (729 / 4 : ℝ) * (C (qseq k) (wseq k)) ^ 4 / E (qseq k) (wseq k) := by
        have hD9 := D_eq_nine_C_of_P_zero (hw_adm k).2.2.2
        have hE4 := E_eq_quarter_C_of_P_zero (hw_adm k).2.2.2
        have hCpos := C_pos (hqseq k) (hw_adm k).1 (hw_adm k).2.2.1
        rw [hD9, hE4]
        field_simp [hCpos.ne']
        ring
      linarith
    have hD_lb_c : ∀ k, 9 * cMin ≤ D (wseq k) := fun k => by
      rw [D_eq_nine_C_of_P_zero (hw_adm k).2.2.2]
      linarith [C_ge_cMin (hqseq k) (hw_adm k)]
    refine squeeze_zero_norm' (a := fun k : ℕ => max (1 / ((k : ℝ) + 1))
        (max (0 : ℝ) ((D (v k)) ^ 3 - (D (wseq k)) ^ 3) / (9 * cMin) ^ 2)) ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      rw [Real.norm_eq_abs, abs_le]
      have hlb : -(1 / ((k : ℝ) + 1)) ≤ D (v k) - D (wseq k) := by
        have h1 := hv_D_lb k
        have h2 : min (1 / ((k : ℝ) + 1)) (D (wseq k) / 4) ≤ 1 / ((k : ℝ) + 1) := min_le_left _ _
        linarith
      have hub : D (v k) - D (wseq k) ≤ max (0 : ℝ) ((D (v k)) ^ 3 - (D (wseq k)) ^ 3) / (9 * cMin) ^ 2 := by
        by_cases hle : D (v k) ≤ D (wseq k)
        · exact (sub_nonpos.mpr hle).trans (div_nonneg (le_max_left _ _) (sq_nonneg _))
        · push Not at hle
          have hDw := hD_lb_c k
          have hDv : 0 < D (v k) := lt_trans (by linarith [cMin_pos]) hle
          have hfac : (D (v k)) ^ 3 - (D (wseq k)) ^ 3 =
              (D (v k) - D (wseq k)) * ((D (v k)) ^ 2 + D (v k) * D (wseq k) + (D (wseq k)) ^ 2) := by ring
          have hquad : (9 * cMin) ^ 2 ≤ (D (v k)) ^ 2 + D (v k) * D (wseq k) + (D (wseq k)) ^ 2 := by
            nlinarith [cMin_pos]
          have hmul : (D (v k) - D (wseq k)) * (9 * cMin) ^ 2 ≤ (D (v k)) ^ 3 - (D (wseq k)) ^ 3 := by
            rw [hfac]; exact mul_le_mul_of_nonneg_left hquad (sub_pos.mpr hle).le
          exact (le_div_iff₀ (sq_pos_of_pos (by linarith [cMin_pos]))).mpr (hmul.trans (le_max_right _ _))
      constructor
      · linarith [le_max_left (1 / ((k : ℝ) + 1)) (max (0 : ℝ) ((D (v k)) ^ 3 - (D (wseq k)) ^ 3) / (9 * cMin) ^ 2)]
      · exact hub.trans (le_max_right _ _)
    · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Tendsto (fun k => max (0 : ℝ) ((D (v k)) ^ 3 - (D (wseq k)) ^ 3) / (9 * cMin) ^ 2) atTop (nhds 0) := by
        simpa [zero_div] using hcube_ub.div_const ((9 * cMin) ^ 2)
      simpa [max_self] using h1.max h2
  -- Step 4: Radial compactness extraction
  obtain ⟨l, g, hl_mono, hg_anti, hg_meas, hg_nn, hae_conv, _, hD_lim⟩ :=
    radial_compact_extract f B2 Bq hB2 hBq hf_anti hf_nn hv2 hv_m2_le hv192 hv_m192_le
  let u : X → ℝ := fun x => g ‖x‖
  have hu_meas : Measurable u := hg_meas.comp continuous_norm.measurable
  have hu_nn : ∀ x : X, 0 ≤ u x := fun x => hg_nn ‖x‖
  -- Limits along subsequence l
  have hD_wseq_lim : Tendsto (fun j => D (wseq (l j))) atTop (nhds (D u)) := by
    have hsub := hD_diff.comp hl_mono.tendsto_atTop
    simpa [v, u, Function.comp_def, sub_sub_cancel, sub_zero] using hD_lim.sub hsub
  have hDu_ge : 9 * cMin ≤ D u := by
    refine ge_of_tendsto' hD_wseq_lim fun j => ?_
    rw [D_eq_nine_C_of_P_zero (hw_adm (l j)).2.2.2]
    linarith [C_ge_cMin (hqseq (l j)) (hw_adm (l j))]
  have hDu_pos : 0 < D u := lt_of_lt_of_le (by linarith [cMin_pos]) hDu_ge
  have hu_nz : ¬ (u =ᵐ[μ] (fun _ => (0 : ℝ))) := by
    intro hz
    have h0 : D u = 0 := by rw [D_congr_ae hz]; unfold D pot; simp
    linarith
  have hCv_lim : Tendsto (fun j => C (qseq (l j)) (v (l j))) atTop (nhds (D u / 9)) := by
    have hCw_lim : Tendsto (fun j => C (qseq (l j)) (wseq (l j))) atTop (nhds (D u / 9)) := by
      have heq : ∀ j, C (qseq (l j)) (wseq (l j)) = D (wseq (l j)) / 9 := fun j => by
        have h := D_eq_nine_C_of_P_zero (hw_adm (l j)).2.2.2; linarith
      simp_rw [heq]
      exact hD_wseq_lim.div_const 9
    have hcd := hC_diff.comp hl_mono.tendsto_atTop
    simpa [add_zero] using hCw_lim.add hcd
  have hmInf_sub_lim : Tendsto (fun j => mInf (qseq (l j))) atTop (nhds (D u / 36)) := by
    have hEw_lim : Tendsto (fun j => E (qseq (l j)) (wseq (l j))) atTop (nhds (D u / 36)) := by
      have heq : ∀ j, E (qseq (l j)) (wseq (l j)) = D (wseq (l j)) / 36 := fun j => by
        have h1 := D_eq_nine_C_of_P_zero (hw_adm (l j)).2.2.2
        have h2 := E_eq_quarter_C_of_P_zero (hw_adm (l j)).2.2.2
        linarith
      simp_rw [heq]
      exact hD_wseq_lim.div_const 36
    have hms := hmin_seq.comp hl_mono.tendsto_atTop
    simpa [sub_zero] using hEw_lim.sub hms
  -- Step 5: Upper semicontinuity gives D u / 36 ≤ mInf q
  have hDu_le_mInf : D u / 36 ≤ mInf q := by
    refine le_csInf (nonempty_E_image hq) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := mInf_upper_semicont (fun j => hqseq (l j)) hq (hlim.comp hl_mono.tendsto_atTop) hw hε
    exact le_of_tendsto hmInf_sub_lim hev
  -- Step 6: Fatou gives u ∈ L^2 ∩ L^q and C q u ≤ D u / 9
  have hfatou2 := fatou_ofReal_liminf
    (f := fun j x => |v (l j) x| ^ (2 : ℕ)) (g := fun x => |u x| ^ (2 : ℕ))
    (fun j => (continuous_abs.pow 2).measurable.comp (hv_cont (l j)).measurable)
    (fun j x => sq_nonneg _) ((continuous_abs.pow 2).measurable.comp hu_meas) (fun x => sq_nonneg _)
    (fun j => integrable_sq_of_memLp (hv2 (l j)))
    (hae_conv.mono fun x hx => (continuous_abs.pow 2).continuousAt.tendsto.comp hx)
    hB2.le (fun j => hv_m2_le (l j))
  have hu2 : MemLp u 2 μ := by
    have h := memLp_of_integrable_rpow (r := 2) (by norm_num) hu_meas.aestronglyMeasurable
      (hfatou2.1.congr (Eventually.of_forall fun x => by simp))
    simpa only [ENNReal.ofReal_ofNat] using h
  have hqseq_lim : Tendsto (fun j => qseq (l j)) atTop (nhds q) := hlim.comp hl_mono.tendsto_atTop
  have hBq_full : ∀ j, ∫ x : X, |v (l j) x| ^ (qseq (l j)) / qseq (l j) ≤ 4 * M₁ + 1 := fun j => by
    rw [integral_div]
    have hC := hCv_bdd (l j)
    unfold C at hC
    have hm20 : 0 ≤ mass2 (v (l j)) / 2 := div_nonneg (mass2_nonneg _) (by norm_num)
    exact (by linarith : massQ (qseq (l j)) (v (l j)) / qseq (l j) ≤ 4 * M₁ + 1)
  have hfatouQ := fatou_ofReal_liminf
    (f := fun j x => |v (l j) x| ^ (qseq (l j)) / qseq (l j))
    (g := fun x => |u x| ^ q / q)
    (fun j => ((continuous_abs.measurable.comp (hv_cont (l j)).measurable).pow_const (qseq (l j))).div_const _)
    (fun j x => div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (q_pos (hqseq (l j))).le)
    (((continuous_abs.measurable.comp hu_meas).pow_const q).div_const q)
    (fun x => div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (q_pos hq).le)
    (fun j => (integrable_rpow_of_memLp (q_pos (hqseq (l j))) (hvq (l j))).div_const _)
    (hae_conv.mono fun x hx => by
      have habs : Tendsto (fun j => |v (l j) x|) atTop (nhds |u x|) :=
        continuous_abs.continuousAt.tendsto.comp hx
      have hpow := rpow_tendsto_of_nonneg (fun j => abs_nonneg _) (fun j => by linarith [(hqseq (l j)).1])
        (by linarith [hq.1]) habs hqseq_lim
      exact hpow.div hqseq_lim (q_pos hq).ne')
    (by positivity) hBq_full
  have huq : MemLp u (ENNReal.ofReal q) μ := by
    refine memLp_of_integrable_rpow (q_pos hq) hu_meas.aestronglyMeasurable ?_
    have hmul := hfatouQ.1.const_mul q
    refine hmul.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    exact mul_div_cancel₀ _ (q_pos hq).ne'
  have hmass2_lb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, mass2 u / 2 - ε ≤ mass2 (v (l j)) / 2 := by
    intro ε hε
    filter_upwards [hfatou2.2 (2 * ε) (by linarith)] with j hj
    change mass2 u - 2 * ε ≤ mass2 (v (l j)) at hj
    linarith
  have hmassQ_lb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, massQ q u / q - ε ≤ massQ (qseq (l j)) (v (l j)) / qseq (l j) := by
    intro ε hε
    filter_upwards [hfatouQ.2 ε hε] with j hj
    rw [integral_div, integral_div] at hj
    exact hj
  have hCu_le : C q u ≤ D u / 9 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev1 := hmass2_lb (ε / 2) (by linarith)
    have hev2 := hmassQ_lb (ε / 2) (by linarith)
    have hev : ∀ᶠ j in atTop, C q u - ε ≤ C (qseq (l j)) (v (l j)) := by
      filter_upwards [hev1, hev2] with j hj1 hj2
      unfold C; linarith
    have hle := ge_of_tendsto hCv_lim hev
    linarith
  -- Step 7: Pohozaev restoration pinch forces exact equalities!
  have hpinch : mInf q ≤ D u / 36 := by
    calc mInf q ≤ J q u := mInf_le_J hq hu2 huq hu_nz
      _ = (729 / 4 : ℝ) * (C q u) ^ 4 / (D u) ^ 3 := rfl
      _ ≤ (729 / 4 : ℝ) * (D u / 9) ^ 4 / (D u) ^ 3 := by
          gcongr
          exact C_nonneg hq u
      _ = D u / 36 := by
          have hDne : D u ≠ 0 := hDu_pos.ne'
          field_simp [hDne]; ring
  have hDu_eq_mInf : D u / 36 = mInf q := le_antisymm hDu_le_mInf hpinch
  have hCu_eq : C q u = D u / 9 := by
    by_contra hne
    have hlt : C q u < D u / 9 := lt_of_le_of_ne hCu_le hne
    have hpow : (C q u) ^ 4 < (D u / 9) ^ 4 :=
      pow_lt_pow_left₀ hlt (C_nonneg hq u) (by norm_num)
    have hJlt : J q u < D u / 36 := by
      unfold J
      have h1 : (729 / 4 : ℝ) * (C q u) ^ 4 / (D u) ^ 3 < (729 / 4 : ℝ) * (D u / 9) ^ 4 / (D u) ^ 3 :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow (by norm_num)) (pow_pos hDu_pos 3)
      have h2 : (729 / 4 : ℝ) * (D u / 9) ^ 4 / (D u) ^ 3 = D u / 36 := by
        have hDne : D u ≠ 0 := hDu_pos.ne'
        field_simp [hDne]; ring
      linarith
    have hle := mInf_le_J hq hu2 huq hu_nz
    linarith
  have hPu : P q u = 0 := P_zero_iff.mpr (by linarith)
  have hu_adm : admissible q u := ⟨hu2, huq, hu_nz, hPu⟩
  have hu_min : ∀ w, admissible q w → E q u ≤ E q w := fun w hw => by
    rw [E_eq_quarter_C_of_P_zero hPu, hCu_eq, show D u / 9 / 4 = D u / 36 by ring, hDu_eq_mInf]
    exact mInf_le_E hq hw
  have hu_ground : ground q u := ground_of_minimizer hq hu_adm (Eventually.of_forall hu_nn) hu_min
  -- Step 8: Equality in C forces mass2(v(l j)) → mass2 u, hence V(wseq(l j)) → V u!
  have hmass2_lim : Tendsto (fun j => mass2 (v (l j))) atTop (nhds (mass2 u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hevC : ∀ᶠ j in atTop, |C (qseq (l j)) (v (l j)) - C q u| < ε / 4 := by
      have h1 := hCv_lim
      rw [← hCu_eq] at h1
      exact (h1.eventually (Metric.ball_mem_nhds (C q u) (show (0 : ℝ) < ε / 4 by linarith))).mono fun j hj => by
        simpa only [Metric.mem_ball, Real.dist_eq] using hj
    have hev2 := hmass2_lb (ε / 4) (by linarith)
    have hevQ := hmassQ_lb (ε / 4) (by linarith)
    obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp (hevC.and (hev2.and hevQ)))
    refine ⟨N₀, fun j hj => ?_⟩
    obtain ⟨hC1, h2', hQ'⟩ := hN₀ j hj
    rw [Real.dist_eq, abs_lt]
    have hC_ub := (abs_lt.mp hC1).2
    unfold C at hC_ub
    constructor <;> linarith
  have hV_v_lim : Tendsto (fun j => V (v (l j))) atTop (nhds (V u)) :=
    scheffe_V_tendsto (fun j => hv2 (l j)) hu2 hae_conv hmass2_lim
  have hV_diff : Tendsto (fun j => V (v (l j)) - V (wseq (l j))) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun j : ℕ => 1 / (((l j : ℕ) : ℝ) + 1)) ?_
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hl_mono.tendsto_atTop)
    exact Eventually.of_forall fun j => by
      rw [Real.norm_eq_abs]; exact (hv_V (l j)).le
  have hV_w_lim : Tendsto (fun j => V (wseq (l j))) atTop (nhds (V u)) := by
    simpa [sub_zero] using hV_v_lim.sub hV_diff
  exact ⟨l, u, hl_mono, hu_ground, hV_w_lim⟩

private theorem part1_existence : ∀ q ∈ I, ∃ u : X → ℝ, ground q u := by
  intro q hq
  have hex : ∀ k : ℕ, ∃ w : X → ℝ, admissible q w ∧ E q w < mInf q + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : mInf q < mInf q + 1 / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨w, hw, rfl⟩, hle⟩ := exists_lt_of_csInf_lt (nonempty_E_image hq) hlt
    exact ⟨w, hw, hle⟩
  let wseq : ℕ → X → ℝ := fun k => (hex k).choose
  have hw_adm : ∀ k, admissible q (wseq k) := fun k => (hex k).choose_spec.1
  have hw_lim : Tendsto (fun k => E q (wseq k) - mInf q) atTop (nhds 0) := by
    refine squeeze_zero (fun k => sub_nonneg.mpr (mInf_le_E hq (hw_adm k))) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    linarith [(hex k).choose_spec.2]
  obtain ⟨_, u, _, hu, _⟩ := extract_ground_limit (qseq := fun _ => q) (fun _ => hq) hq tendsto_const_nhds
    wseq hw_adm hw_lim
  exact ⟨u, hu⟩

private theorem part2_closed (B : Set ℝ) (hB : IsClosed B) :
    IsClosed {q : ℝ | q ∈ I ∧ ∃ u : X → ℝ, ground q u ∧ V u ∈ B} := by
  rw [← isSeqClosed_iff_isClosed]
  intro qseq q hmem hlim
  have hqseq : ∀ k, qseq k ∈ I := fun k => (hmem k).1
  have hq : q ∈ I := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hqseq)
  let wseq : ℕ → X → ℝ := fun k => (hmem k).2.choose
  have hw_g : ∀ k, ground (qseq k) (wseq k) := fun k => (hmem k).2.choose_spec.1
  have hw_B : ∀ k, V (wseq k) ∈ B := fun k => (hmem k).2.choose_spec.2
  have hw_adm : ∀ k, admissible (qseq k) (wseq k) := fun k => (hw_g k).1
  have hw_min_eq : ∀ k, E (qseq k) (wseq k) - mInf (qseq k) = 0 := fun k => by
    have hle1 : mInf (qseq k) ≤ E (qseq k) (wseq k) := mInf_le_E (hqseq k) (hw_adm k)
    have hle2 : E (qseq k) (wseq k) ≤ mInf (qseq k) :=
      le_csInf (nonempty_E_image (hqseq k)) (by rintro _ ⟨w, hw, rfl⟩; exact (hw_g k).2.2.2 w hw)
    linarith
  have hw_lim : Tendsto (fun k => E (qseq k) (wseq k) - mInf (qseq k)) atTop (nhds 0) := by
    simp_rw [hw_min_eq]; exact tendsto_const_nhds
  obtain ⟨l, u, hl_mono, hu, hV_lim⟩ := extract_ground_limit hqseq hq hlim wseq hw_adm hw_lim
  have hVu_B : V u ∈ B := hB.mem_of_tendsto hV_lim (Eventually.of_forall fun j => hw_B (l j))
  exact ⟨hq, u, hu, hVu_B⟩

end RedRadius

theorem Conjectures.Tfc.RedRadiusCompactGraph : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3)
    let data : ℝ → ((X → ℝ) → Prop) × ((X → ℝ) → ℝ) × ((X → ℝ) → Prop) := fun q =>
      let N : ℕ := 3
      let α : ℝ := 1
      let p : ℝ := 6
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (admissible, E, ground)
    let V : (X → ℝ) → ℝ := fun u => ∫ x : X, min (1 : ℝ) ((u x)^2)
    let I : Set ℝ := Set.Icc (19/2) (21/2)
    (∀ q ∈ I, ∃ u, (data q).2.2 u) ∧
      ∀ B : Set ℝ, IsClosed B →
        IsClosed {q | q ∈ I ∧ ∃ u, (data q).2.2 u ∧ V u ∈ B}) := by
  exact ⟨RedRadius.part1_existence, RedRadius.part2_closed⟩
