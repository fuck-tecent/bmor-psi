import Conjectures.Tfc.RedRadiusCompactGraph.Polarize
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RedRadius

private lemma abs_rpow_sub_rpow_le {r M a b : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a ^ r - b ^ r| ≤ r * M ^ (r - 1) * |a - b| := by
  have hordered : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ M →
      y ^ r - x ^ r ≤ r * M ^ (r - 1) * (y - x) := by
    intro x y hx hxy hyM
    have hcont : ContinuousOn (fun t : ℝ => t ^ r) (Icc x y) :=
      (Real.continuous_rpow_const (by linarith)).continuousOn
    have hdiff : ∀ t ∈ Ioo x y, HasDerivAt (fun s : ℝ => s ^ r) (r * t ^ (r - 1)) t := fun t ht =>
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ r)
      (fun t : ℝ => r * t ^ (r - 1)) hxy hcont hdiff
    have hcy : c ≤ M := hc.2.le.trans hyM
    have hc0 : 0 ≤ c := hx.trans hc.1.le
    have hpow : c ^ (r - 1) ≤ M ^ (r - 1) := Real.rpow_le_rpow hc0 hcy (by linarith)
    have hderiv_le : r * c ^ (r - 1) ≤ r * M ^ (r - 1) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    have heq : y ^ r - x ^ r = (r * c ^ (r - 1)) * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hderiv_le (sub_pos.mpr hxy).le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hle : a ^ r ≤ b ^ r := Real.rpow_le_rpow ha0 hlt.le (by linarith)
    rw [abs_sub_comm (a ^ r) (b ^ r), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    exact hordered a b ha0 hlt hbM
  · simp
  · have hle : b ^ r ≤ a ^ r := Real.rpow_le_rpow hb0 hgt.le (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    exact hordered b a hb0 hgt haM

private lemma bounded_compact_L1_close {q : ℝ} (hq : q ∈ I) {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : X → ℝ), Measurable f → Measurable g →
      (∀ x, 0 ≤ f x ∧ f x ≤ M) → (∀ x, 0 ≤ g x ∧ g x ≤ M) →
      (∀ x, R < ‖x‖ → f x = 0) → (∀ x, R < ‖x‖ → g x = 0) →
      (∫ x : X, |f x - g x|) ≤ δ →
      |mass2 f - mass2 g| < ε ∧ |massQ q f - massQ q g| < ε ∧
      |D f - D g| < ε ∧ |V f - V g| < ε := by
  let volR : ℝ := (μ (Metric.closedBall (0 : X) R)).toReal + 1
  have hvolR : 0 < volR := by positivity
  let C1 : ℝ := max (2 * M) (q * M ^ (q - 1)) + 1
  have hC1 : 0 < C1 := by
    have : 0 ≤ 2 * M := by positivity
    linarith [le_max_left (2 * M) (q * M ^ (q - 1))]
  let Mnorm : ℝ := 2 * (M ^ (9 : ℝ) * volR) ^ (2 / 3 : ℝ) + 1
  have hMnorm : 0 < Mnorm := by positivity
  let CD : ℝ := CHLS * (6 * M ^ (5 : ℝ)) * M ^ (1 / 3 : ℝ) * Mnorm + 1
  have hCD : 0 < CD := by have := CHLS_pos; positivity
  let δ : ℝ := min (ε / (2 * C1)) ((ε / (2 * CD)) ^ (3 / 2 : ℝ))
  have hδ : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ, hδ, fun f g hf_m hg_m hf_bd hg_bd hf_supp hg_supp hL1 => ?_⟩
  have hmem : ∀ (h : X → ℝ) (r : ℝ), 0 < r → Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ M) →
      (∀ x, R < ‖x‖ → h x = 0) → MemLp h (ENNReal.ofReal r) μ := by
    intro h r hr hm hbd hsupp
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => M ^ r)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine memLp_of_integrable_rpow hr hm.aestronglyMeasurable ?_
    refine hdom.mono' ((continuous_abs.measurable.comp hm).pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (hbd x).1]
      exact Real.rpow_le_rpow (hbd x).1 (hbd x).2 hr.le
    · rw [Set.indicator_of_notMem hx]
      have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
      rw [hsupp x hgt, abs_zero, Real.zero_rpow hr.ne']
  have hf2 : MemLp f 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hmem f 2 (by norm_num) hf_m hf_bd hf_supp
  have hg2 : MemLp g 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hmem g 2 (by norm_num) hg_m hg_bd hg_supp
  have hfq : MemLp f (ENNReal.ofReal q) μ := hmem f q (q_pos hq) hf_m hf_bd hf_supp
  have hgq : MemLp g (ENNReal.ofReal q) μ := hmem g q (q_pos hq) hg_m hg_bd hg_supp
  have hdiff_int : Integrable (fun x : X => |f x - g x|) μ := by
    have h1 := integrable_rpow_of_memLp (by norm_num : (0 : ℝ) < 1) (hmem f 1 zero_lt_one hf_m hf_bd hf_supp)
    have h2 := integrable_rpow_of_memLp (by norm_num : (0 : ℝ) < 1) (hmem g 1 zero_lt_one hg_m hg_bd hg_supp)
    have hf1 : Integrable f μ := (integrable_norm_iff hf_m.aestronglyMeasurable).mp (by simpa using h1)
    have hg1 : Integrable g μ := (integrable_norm_iff hg_m.aestronglyMeasurable).mp (by simpa using h2)
    exact (hf1.sub hg1).abs
  have hL1_C1 : ∫ x : X, |f x - g x| ≤ ε / (2 * C1) := hL1.trans (min_le_left _ _)
  have hL1_CD : ∫ x : X, |f x - g x| ≤ (ε / (2 * CD)) ^ (3 / 2 : ℝ) := hL1.trans (min_le_right _ _)
  have hL1_nn : 0 ≤ ∫ x : X, |f x - g x| := integral_nonneg fun _ => abs_nonneg _
  have h2_le : |mass2 f - mass2 g| < ε := by
    unfold mass2
    rw [← integral_sub (integrable_sq_of_memLp hf2) (integrable_sq_of_memLp hg2)]
    calc |∫ x : X, (|f x| ^ (2 : ℕ) - |g x| ^ (2 : ℕ))|
        ≤ ∫ x : X, |(|f x| ^ (2 : ℕ) - |g x| ^ (2 : ℕ))| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : X => |f x| ^ (2 : ℕ) - |g x| ^ (2 : ℕ))
      _ ≤ ∫ x : X, (2 * M) * |f x - g x| := by
          refine integral_mono ((integrable_sq_of_memLp hf2).sub (integrable_sq_of_memLp hg2)).abs
            (hdiff_int.const_mul (2 * M)) fun x => ?_
          rw [abs_of_nonneg (hf_bd x).1, abs_of_nonneg (hg_bd x).1]
          have h := abs_rpow_sub_rpow_le (r := 2) (by norm_num) hM.le (hf_bd x).1 (hf_bd x).2 (hg_bd x).1 (hg_bd x).2
          simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h
      _ = (2 * M) * ∫ x : X, |f x - g x| := integral_const_mul _ _
      _ ≤ C1 * (ε / (2 * C1)) := by
          have hle : 2 * M ≤ C1 := by linarith [le_max_left (2 * M) (q * M ^ (q - 1))]
          exact mul_le_mul hle hL1_C1 hL1_nn hC1.le
      _ < ε := by
          have : C1 * (ε / (2 * C1)) = ε / 2 := by field_simp [hC1.ne']
          linarith
  have hq_le : |massQ q f - massQ q g| < ε := by
    unfold massQ
    rw [← integral_sub (integrable_rpow_of_memLp (q_pos hq) hfq) (integrable_rpow_of_memLp (q_pos hq) hgq)]
    calc |∫ x : X, (|f x| ^ q - |g x| ^ q)|
        ≤ ∫ x : X, |(|f x| ^ q - |g x| ^ q)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : X => |f x| ^ q - |g x| ^ q)
      _ ≤ ∫ x : X, (q * M ^ (q - 1)) * |f x - g x| := by
          refine integral_mono ((integrable_rpow_of_memLp (q_pos hq) hfq).sub
            (integrable_rpow_of_memLp (q_pos hq) hgq)).abs
            (hdiff_int.const_mul (q * M ^ (q - 1))) fun x => ?_
          rw [abs_of_nonneg (hf_bd x).1, abs_of_nonneg (hg_bd x).1]
          exact abs_rpow_sub_rpow_le (by linarith [q_gt_two hq]) hM.le (hf_bd x).1 (hf_bd x).2 (hg_bd x).1 (hg_bd x).2
      _ = (q * M ^ (q - 1)) * ∫ x : X, |f x - g x| := integral_const_mul _ _
      _ ≤ C1 * (ε / (2 * C1)) := by
          have hle : q * M ^ (q - 1) ≤ C1 := by linarith [le_max_right (2 * M) (q * M ^ (q - 1))]
          exact mul_le_mul hle hL1_C1 hL1_nn hC1.le
      _ < ε := by
          have : C1 * (ε / (2 * C1)) = ε / 2 := by field_simp [hC1.ne']
          linarith
  have hV_le : |V f - V g| < ε := by
    calc |V f - V g| ≤ ∫ x : X, |(f x) ^ 2 - (g x) ^ 2| := abs_V_sub_le hf2 hg2
      _ ≤ ∫ x : X, (2 * M) * |f x - g x| := by
          have hsub : Integrable (fun x : X => |(f x) ^ 2 - (g x) ^ 2|) μ := by
            have h1 : Integrable (fun x : X => (f x) ^ 2) μ := by simpa only [sq_abs] using integrable_sq_of_memLp hf2
            have h2 : Integrable (fun x : X => (g x) ^ 2) μ := by simpa only [sq_abs] using integrable_sq_of_memLp hg2
            exact (h1.sub h2).abs
          refine integral_mono hsub (hdiff_int.const_mul (2 * M)) fun x => ?_
          have h := abs_rpow_sub_rpow_le (r := 2) (by norm_num) hM.le (hf_bd x).1 (hf_bd x).2 (hg_bd x).1 (hg_bd x).2
          simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using h
      _ = (2 * M) * ∫ x : X, |f x - g x| := integral_const_mul _ _
      _ ≤ C1 * (ε / (2 * C1)) := by
          have hle : 2 * M ≤ C1 := by linarith [le_max_left (2 * M) (q * M ^ (q - 1))]
          exact mul_le_mul hle hL1_C1 hL1_nn hC1.le
      _ < ε := by
          have : C1 * (ε / (2 * C1)) = ε / 2 := by field_simp [hC1.ne']
          linarith
  have hD_le : |D f - D g| < ε := by
    have hf6 := memLp_abs_pow_six (q_gt_nine hq).le hf2 hfq
    have hg6 := memLp_abs_pow_six (q_gt_nine hq).le hg2 hgq
    have hnorm_bd : ∀ h : X → ℝ, MemLp h 2 μ → MemLp h (ENNReal.ofReal q) μ →
        (∀ x, 0 ≤ h x ∧ h x ≤ M) → (∀ x, R < ‖x‖ → h x = 0) →
        normT (fun x => |h x| ^ (6 : ℝ)) ≤ (M ^ (9 : ℝ) * volR) ^ (2 / 3 : ℝ) := by
      intro h hh2 hhq hhbd hhsupp
      rw [normT_abs_pow_six (q_gt_nine hq).le hh2 hhq]
      refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)
      have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => M ^ (9 : ℝ))) μ :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      calc ∫ x : X, |h x| ^ (9 : ℝ)
          ≤ ∫ x : X, Set.indicator (Metric.closedBall (0 : X) R) (fun _ => M ^ (9 : ℝ)) x := by
            refine integral_mono (integrable_rpow_between (by norm_num) (q_gt_nine hq).le hh2 hhq) hdom fun x => ?_
            by_cases hx : x ∈ Metric.closedBall (0 : X) R
            · rw [Set.indicator_of_mem hx, abs_of_nonneg (hhbd x).1]
              exact Real.rpow_le_rpow (hhbd x).1 (hhbd x).2 (by norm_num)
            · rw [Set.indicator_of_notMem hx]
              have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
              rw [hhsupp x hgt, abs_zero, Real.zero_rpow (by norm_num : (9 : ℝ) ≠ 0)]
        _ = (μ (Metric.closedBall (0 : X) R)).toReal * M ^ (9 : ℝ) := by
            rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]; rfl
        _ ≤ M ^ (9 : ℝ) * volR := by
            have : (μ (Metric.closedBall (0 : X) R)).toReal ≤ volR := by dsimp only [volR]; linarith
            nlinarith [Real.rpow_nonneg hM.le (9 : ℝ)]
    have hsum_le : normT (fun x => |f x| ^ (6 : ℝ)) + normT (fun x => |g x| ^ (6 : ℝ)) ≤ Mnorm := by
      have h1 := hnorm_bd f hf2 hfq hf_bd hf_supp
      have h2 := hnorm_bd g hg2 hgq hg_bd hg_supp
      dsimp only [Mnorm]; linarith
    have hdiff_norm : normT (fun x => |f x| ^ (6 : ℝ) - |g x| ^ (6 : ℝ)) ≤
        (6 * M ^ (5 : ℝ)) * M ^ (1 / 3 : ℝ) * (∫ x : X, |f x - g x|) ^ (2 / 3 : ℝ) := by
      have hfg6 : MemLp (fun x => |f x| ^ (6 : ℝ) - |g x| ^ (6 : ℝ)) tHLS μ := hf6.sub hg6
      rw [normT_eq_integral hfg6]
      have hint_sub : Integrable (fun x : X => |(|f x| ^ (6 : ℝ) - |g x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)) μ := by
        have h := hfg6.integrable_norm_rpow tHLS_ne_zero tHLS_ne_top
        simpa only [Real.norm_eq_abs, tHLS_toReal] using h
      have hI : ∫ x : X, |(|f x| ^ (6 : ℝ) - |g x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ) ≤
          ((6 * M ^ (5 : ℝ)) ^ (3 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * ∫ x : X, |f x - g x| := by
        rw [← integral_const_mul]
        refine integral_mono hint_sub (hdiff_int.const_mul _) fun x => ?_
        rw [abs_of_nonneg (hf_bd x).1, abs_of_nonneg (hg_bd x).1]
        have h6 := abs_rpow_sub_rpow_le (r := 6) (by norm_num) hM.le (hf_bd x).1 (hf_bd x).2 (hg_bd x).1 (hg_bd x).2
        rw [show (6 : ℝ) - 1 = 5 by norm_num] at h6
        have hfgM : |f x - g x| ≤ M := by
          rw [abs_le]; constructor <;> linarith [(hf_bd x).1, (hf_bd x).2, (hg_bd x).1, (hg_bd x).2]
        have h32 : |f x - g x| ^ (3 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) * |f x - g x| := by
          rcases eq_or_lt_of_le (abs_nonneg (f x - g x)) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
          · conv_lhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hfgM (by norm_num)) (abs_nonneg _)
        calc |f x ^ (6 : ℝ) - g x ^ (6 : ℝ)| ^ (3 / 2 : ℝ)
            ≤ (6 * M ^ (5 : ℝ) * |f x - g x|) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg _) h6 (by norm_num)
          _ = (6 * M ^ (5 : ℝ)) ^ (3 / 2 : ℝ) * |f x - g x| ^ (3 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (abs_nonneg _)
          _ ≤ (6 * M ^ (5 : ℝ)) ^ (3 / 2 : ℝ) * (M ^ (1 / 2 : ℝ) * |f x - g x|) :=
              mul_le_mul_of_nonneg_left h32 (by positivity)
          _ = (6 * M ^ (5 : ℝ)) ^ (3 / 2 : ℝ) * M ^ (1 / 2 : ℝ) * |f x - g x| := by ring
      calc (∫ x : X, |(|f x| ^ (6 : ℝ) - |g x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
          ≤ (((6 * M ^ (5 : ℝ)) ^ (3 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * ∫ x : X, |f x - g x|) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hI (by norm_num)
        _ = (6 * M ^ (5 : ℝ)) * M ^ (1 / 3 : ℝ) * (∫ x : X, |f x - g x|) ^ (2 / 3 : ℝ) := by
            rw [Real.mul_rpow (by positivity) hL1_nn, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hM.le]
            norm_num
    have hL1_23 : (∫ x : X, |f x - g x|) ^ (2 / 3 : ℝ) ≤ ε / (2 * CD) := by
      have h := Real.rpow_le_rpow hL1_nn hL1_CD (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (by positivity)] at h
      simpa only [show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] using h
    calc |D f - D g|
        ≤ CHLS * normT (fun x => |f x| ^ (6 : ℝ) - |g x| ^ (6 : ℝ)) *
            (normT (fun x => |f x| ^ (6 : ℝ)) + normT (fun x => |g x| ^ (6 : ℝ))) :=
          abs_D_sub_le hf6 hg6
      _ ≤ CHLS * ((6 * M ^ (5 : ℝ)) * M ^ (1 / 3 : ℝ) * (∫ x : X, |f x - g x|) ^ (2 / 3 : ℝ)) * Mnorm := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_norm CHLS_pos.le) hsum_le
            (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
          have := CHLS_pos
          positivity
      _ = (CHLS * (6 * M ^ (5 : ℝ)) * M ^ (1 / 3 : ℝ) * Mnorm) * (∫ x : X, |f x - g x|) ^ (2 / 3 : ℝ) := by ring
      _ ≤ CD * (ε / (2 * CD)) := by
          have hle : CHLS * (6 * M ^ (5 : ℝ)) * M ^ (1 / 3 : ℝ) * Mnorm ≤ CD := by dsimp only [CD]; linarith
          exact mul_le_mul hle hL1_23 (Real.rpow_nonneg hL1_nn _) hCD.le
      _ < ε := by
          have : CD * (ε / (2 * CD)) = ε / 2 := by field_simp [hCD.ne']
          linarith
  exact ⟨h2_le, hq_le, hD_le, hV_le⟩

theorem approx_lipschitz_compact {q : ℝ} (hq : q ∈ I) {w : X → ℝ}
    (hw2 : MemLp w 2 μ) (hwq : MemLp w (ENNReal.ofReal q) μ)
    (hnz : ¬ (w =ᵐ[μ] (fun _ => (0 : ℝ)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : X → ℝ) (M L R : ℝ), 0 ≤ M ∧ 0 ≤ L ∧ 0 < R ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ M) ∧ (∀ x, R ≤ ‖x‖ → h x = 0) ∧
      (∀ x y : X, |h x - h y| ≤ L * ‖x - y‖) ∧ ¬ (h =ᵐ[μ] (fun _ => (0 : ℝ))) ∧
      |mass2 h - mass2 w| < ε ∧ |massQ q h - massQ q w| < ε ∧
      |D h - D w| < ε ∧ |V h - V w| < ε := by
  classical
  -- Step 1: Truncate measurable representative u of |w|
  obtain ⟨u₀, hu₀_meas, hu₀_ae⟩ := hw2.aestronglyMeasurable
  let u : X → ℝ := fun x => |u₀ x|
  have hu_meas : Measurable u := continuous_abs.measurable.comp hu₀_meas.measurable
  have hu_ae : u =ᵐ[μ] (fun x => |w x|) := hu₀_ae.symm.mono fun x hx => by dsimp only [u]; rw [hx]
  have hu2 : MemLp u 2 μ :=
    hw2.mono hu_meas.aestronglyMeasurable (hu_ae.mono fun x hx => by rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  have huq : MemLp u (ENNReal.ofReal q) μ :=
    hwq.mono hu_meas.aestronglyMeasurable (hu_ae.mono fun x hx => by rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  have hu_mass2 : mass2 u = mass2 w := (mass2_congr_ae hu_ae).trans (mass2_abs w)
  have hu_massQ : massQ q u = massQ q w := (massQ_congr_ae hu_ae).trans (massQ_abs q w)
  have hu_D : D u = D w := (D_congr_ae hu_ae).trans (D_abs w)
  have hu_V : V u = V w := (V_congr_ae hu_ae).trans (V_abs w)
  have hDpos : 0 < D w := D_pos (q_gt_nine hq).le hw2 hwq hnz
  let ε₁ : ℝ := min (ε / 3) (D w / 3)
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  let tr : ℕ → X → ℝ := fun k x =>
    if x ∈ Metric.closedBall (0 : X) ((k : ℝ) + 1) then min (u x) ((k : ℝ) + 1) else 0
  have htr_meas : ∀ k, Measurable (tr k) := fun k =>
    Measurable.ite measurableSet_closedBall (hu_meas.min measurable_const) measurable_const
  have htr_le : ∀ k x, 0 ≤ tr k x ∧ tr k x ≤ u x := by
    intro k x; dsimp only [tr]; split_ifs
    · exact ⟨le_min (abs_nonneg _) (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, abs_nonneg _⟩
  have htr_bd : ∀ k x, 0 ≤ tr k x ∧ tr k x ≤ (k : ℝ) + 1 := by
    intro k x; dsimp only [tr]; split_ifs
    · exact ⟨le_min (abs_nonneg _) (by positivity), min_le_right _ _⟩
    · exact ⟨le_rfl, by positivity⟩
  have htr_lim : ∀ x : X, Tendsto (fun k => tr k x) atTop (nhds (u x)) := by
    intro x
    refine tendsto_atTop_of_eventually_const (i₀ := max (Nat.ceil ‖x‖) (Nat.ceil (u x))) fun k hk => ?_
    have hk1 : ‖x‖ ≤ (k : ℝ) + 1 := by
      have : (Nat.ceil ‖x‖ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
      linarith [Nat.le_ceil ‖x‖]
    have hk2 : u x ≤ (k : ℝ) + 1 := by
      have : (Nat.ceil (u x) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right _ _).trans hk
      linarith [Nat.le_ceil (u x)]
    have hmem : x ∈ Metric.closedBall (0 : X) ((k : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hk1
    dsimp only [tr]
    rw [if_pos hmem, min_eq_left hk2]
  have htr_mass2 : Tendsto (fun k => mass2 (tr k)) atTop (nhds (mass2 u)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x| ^ (2 : ℕ))
      (fun k => ((continuous_abs.measurable.comp (htr_meas k)).pow_const 2).aestronglyMeasurable)
      (integrable_sq_of_memLp hu2) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (htr_le k x).1, abs_of_nonneg (abs_nonneg _)]
      exact pow_le_pow_left₀ (htr_le k x).1 (htr_le k x).2 2
    · exact ((continuous_abs.pow 2).continuousAt.tendsto.comp (htr_lim x))
  have htr_massQ : Tendsto (fun k => massQ q (tr k)) atTop (nhds (massQ q u)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x| ^ q)
      (fun k => ((continuous_abs.measurable.comp (htr_meas k)).pow_const q).aestronglyMeasurable)
      (integrable_rpow_of_memLp (q_pos hq) huq) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (htr_le k x).1, abs_of_nonneg (abs_nonneg _)]
      exact Real.rpow_le_rpow (htr_le k x).1 (htr_le k x).2 (q_pos hq).le
    · exact (((Real.continuous_rpow_const (q_pos hq).le).comp continuous_abs).continuousAt.tendsto.comp (htr_lim x))
  have htr_V : Tendsto (fun k => V (tr k)) atTop (nhds (V u)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x| ^ (2 : ℕ))
      (fun k => (continuous_const.min (continuous_pow 2)).measurable.comp (htr_meas k) |>.aestronglyMeasurable)
      (integrable_sq_of_memLp hu2) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
      calc min (1 : ℝ) ((tr k x) ^ 2) ≤ (tr k x) ^ 2 := min_le_right _ _
        _ ≤ |u x| ^ (2 : ℕ) := by
            rw [abs_of_nonneg (abs_nonneg _)]
            exact pow_le_pow_left₀ (htr_le k x).1 (htr_le k x).2 2
    · exact ((continuous_const.min (continuous_pow 2)).continuousAt.tendsto.comp (htr_lim x))
  have htr2 : ∀ k, MemLp (tr k) 2 μ := fun k =>
    hu2.mono' (htr_meas k).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (htr_le k x).1]
      exact (htr_le k x).2)
  have htrq : ∀ k, MemLp (tr k) (ENNReal.ofReal q) μ := fun k =>
    huq.mono' (htr_meas k).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (htr_le k x).1]
      exact (htr_le k x).2)
  have htr_D : Tendsto (fun k => D (tr k)) atTop (nhds (D u)) := by
    have hdiff0 : Tendsto (fun k => ∫ x : X, |(|tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ))
        atTop (nhds 0) := by
      have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence (fun x => |u x| ^ (9 : ℝ))
        (fun k => (((memLp_abs_pow_six (q_gt_nine hq).le (htr2 k) (htrq k)).sub
          (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)).aestronglyMeasurable.norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable.congr
            (Eventually.of_forall fun x => by simp [Real.norm_eq_abs]))
        (integrable_rpow_between (by norm_num) (q_gt_nine hq).le hu2 huq)
        (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (htr_le k x).1, abs_of_nonneg (abs_nonneg _)]
        have h6 : (tr k x) ^ (6 : ℝ) ≤ (u x) ^ (6 : ℝ) :=
          Real.rpow_le_rpow (htr_le k x).1 (htr_le k x).2 (by norm_num)
        have hsub : |(tr k x) ^ (6 : ℝ) - (u x) ^ (6 : ℝ)| ≤ (u x) ^ (6 : ℝ) := by
          rw [abs_of_nonpos (sub_nonpos.mpr h6)]
          linarith [Real.rpow_nonneg (htr_le k x).1 (6 : ℝ)]
        calc |(tr k x) ^ (6 : ℝ) - (u x) ^ (6 : ℝ)| ^ (3 / 2 : ℝ)
            ≤ ((u x) ^ (6 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hsub (by norm_num)
          _ = (u x) ^ (9 : ℝ) := by
              have hux : 0 ≤ u x := abs_nonneg (u₀ x)
              rw [← Real.rpow_mul hux]; norm_num
      · have h6 : Tendsto (fun k => |tr k x| ^ (6 : ℝ)) atTop (nhds (|u x| ^ (6 : ℝ))) :=
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6)).comp continuous_abs).continuousAt.tendsto.comp (htr_lim x)
        have hsub : Tendsto (fun k => |(|tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ))|) atTop (nhds 0) := by
          simpa [Function.comp_def, sub_self] using (continuous_abs.continuousAt.tendsto.comp (h6.sub_const (|u x| ^ (6 : ℝ))))
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt.tendsto.comp hsub
    have hnd : Tendsto (fun k => normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ))) atTop (nhds 0) := by
      have heq : ∀ k, normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ)) =
          (∫ x : X, |(|tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := fun k =>
        normT_eq_integral ((memLp_abs_pow_six (q_gt_nine hq).le (htr2 k) (htrq k)).sub
          (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq))
      simp_rw [heq]
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hdiff0
    have hbd_n : ∀ k, normT (fun x => |tr k x| ^ (6 : ℝ)) ≤ normT (fun x => |u x| ^ (6 : ℝ)) := fun k => by
      rw [normT_abs_pow_six (q_gt_nine hq).le (htr2 k) (htrq k),
        normT_abs_pow_six (q_gt_nine hq).le hu2 huq]
      refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)
      refine integral_mono (integrable_rpow_between (by norm_num) (q_gt_nine hq).le (htr2 k) (htrq k))
        (integrable_rpow_between (by norm_num) (q_gt_nine hq).le hu2 huq) fun x => ?_
      rw [abs_of_nonneg (htr_le k x).1, abs_of_nonneg (abs_nonneg _)]
      exact Real.rpow_le_rpow (htr_le k x).1 (htr_le k x).2 (by norm_num)
    rw [Metric.tendsto_atTop]
    intro η hη
    let Kmul : ℝ := CHLS * (2 * normT (fun x => |u x| ^ (6 : ℝ))) + 1
    have hKmul : 0 < Kmul := by have := CHLS_pos; have : 0 ≤ normT (fun x => |u x| ^ (6 : ℝ)) := ENNReal.toReal_nonneg; positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnd (η / Kmul) (div_pos hη hKmul)
    refine ⟨N₀, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hlt : normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ)) < η / Kmul := by
      have h := hN₀ k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ normT _ from ENNReal.toReal_nonneg)] at h
    calc |D (tr k) - D u|
        ≤ CHLS * normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ)) *
            (normT (fun x => |tr k x| ^ (6 : ℝ)) + normT (fun x => |u x| ^ (6 : ℝ))) :=
          abs_D_sub_le (memLp_abs_pow_six (q_gt_nine hq).le (htr2 k) (htrq k))
            (memLp_abs_pow_six (q_gt_nine hq).le hu2 huq)
      _ ≤ CHLS * normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ)) *
            (2 * normT (fun x => |u x| ^ (6 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (by linarith [hbd_n k]) (mul_nonneg CHLS_pos.le ENNReal.toReal_nonneg)
      _ ≤ Kmul * normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ)) := by
          have : 0 ≤ normT (fun x => |tr k x| ^ (6 : ℝ) - |u x| ^ (6 : ℝ)) := ENNReal.toReal_nonneg
          dsimp only [Kmul]; nlinarith
      _ < Kmul * (η / Kmul) := mul_lt_mul_of_pos_left hlt hKmul
      _ = η := mul_div_cancel₀ η hKmul.ne'
  obtain ⟨k₀, hk₀⟩ := ((htr_mass2.eventually (Metric.ball_mem_nhds _ hε₁)).and
    ((htr_massQ.eventually (Metric.ball_mem_nhds _ hε₁)).and
    ((htr_D.eventually (Metric.ball_mem_nhds _ hε₁)).and
      (htr_V.eventually (Metric.ball_mem_nhds _ hε₁))))).exists
  let w₀ : X → ℝ := tr k₀
  let M : ℝ := (k₀ : ℝ) + 1
  have hM : 0 < M := by positivity
  have hw₀_bd : ∀ x, 0 ≤ w₀ x ∧ w₀ x ≤ M := htr_bd k₀
  have hw₀_supp : ∀ x, M < ‖x‖ → w₀ x = 0 := fun x hx => by
    have hnot : x ∉ Metric.closedBall (0 : X) M := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
    dsimp only [w₀, tr]
    exact if_neg hnot
  have hw₀_int : Integrable w₀ μ := by
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) M) (fun _ => M)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) M).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' (htr_meas k₀).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hw₀_bd x).1]
    by_cases hx : x ∈ Metric.closedBall (0 : X) M
    · rw [Set.indicator_of_mem hx]; exact (hw₀_bd x).2
    · rw [Set.indicator_of_notMem hx]
      have hgt : M < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
      rw [hw₀_supp x hgt]
  -- Step 2: Continuous compactly supported approximation g of w₀ (clamped to [0, M], cutoff to closedBall 0 (M + 1))
  let R₁ : ℝ := M + 1
  have hR₁ : 0 < R₁ := by positivity
  let R₂ : ℝ := R₁ + 1
  have hR₂ : 0 < R₂ := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := bounded_compact_L1_close hq hM hR₂ hε₁
  obtain ⟨g₀, _, hg₀_L1, hg₀_cont, hg₀_int⟩ := hw₀_int.exists_hasCompactSupport_integral_sub_le hδ
  let χ : X → ℝ := fun x => max (0 : ℝ) (min (1 : ℝ) (R₁ - ‖x‖))
  have hχ_cont : Continuous χ := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ x, ‖x‖ ≤ M → χ x = 1 := fun x hx => by
    have : 1 ≤ R₁ - ‖x‖ := by dsimp only [R₁]; linarith
    simp [χ, min_eq_left this]
  have hχ_zero : ∀ x, R₁ ≤ ‖x‖ → χ x = 0 := fun x hx => by
    have hle : R₁ - ‖x‖ ≤ 0 := by linarith
    simp [χ, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  let g : X → ℝ := fun x => χ x * max (0 : ℝ) (min M (g₀ x))
  have hg_cont : Continuous g := hχ_cont.mul (continuous_const.max (continuous_const.min hg₀_cont))
  have hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ M := fun x => by
    have hclamp0 : 0 ≤ max (0 : ℝ) (min M (g₀ x)) := le_max_left _ _
    have hclampM : max (0 : ℝ) (min M (g₀ x)) ≤ M := max_le hM.le (min_le_left _ _)
    exact ⟨mul_nonneg (hχ_01 x).1 hclamp0, by nlinarith [(hχ_01 x).1, (hχ_01 x).2]⟩
  have hg_supp1 : ∀ x, R₁ ≤ ‖x‖ → g x = 0 := fun x hx => by simp [g, hχ_zero x hx]
  have hg_supp2 : ∀ x, R₂ < ‖x‖ → g x = 0 := fun x hx => hg_supp1 x (by linarith)
  have hw₀_supp2 : ∀ x, R₂ < ‖x‖ → w₀ x = 0 := fun x hx => hw₀_supp x (by linarith)
  have hg_L1 : ∫ x : X, |w₀ x - g x| ≤ δ := by
    have hint_wg : Integrable (fun x : X => |w₀ x - g x|) μ := by
      have hg_int : Integrable g μ := by
        have heq : g = Set.indicator (Metric.closedBall (0 : X) R₁) g := by
          ext x
          by_cases hx : x ∈ Metric.closedBall (0 : X) R₁
          · simp [hx]
          · rw [Metric.mem_closedBall, dist_zero_right] at hx
            simp [hx, hg_supp1 x (le_of_not_ge hx)]
        rw [heq]
        exact (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁)).integrable_indicator
          measurableSet_closedBall
      exact (hw₀_int.sub hg_int).abs
    have hpt : ∀ x : X, |w₀ x - g x| ≤ ‖w₀ x - g₀ x‖ := by
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : ‖x‖ ≤ M
      · have hgx : g x = max (0 : ℝ) (min M (g₀ x)) := by simp [g, hχ_one x hx]
        rw [hgx]
        have hw1 := (hw₀_bd x).1
        have hw2' := (hw₀_bd x).2
        rcases le_total (g₀ x) 0 with h0 | h0
        · rw [min_eq_right (h0.trans hM.le), max_eq_left h0, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rcases le_total (g₀ x) M with hM' | hM'
          · rw [min_eq_right hM', max_eq_right h0]
          · rw [min_eq_left hM', max_eq_right hM.le, abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]; linarith
      · push Not at hx
        rw [hw₀_supp x hx, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (hg_bd x).1]
        have hclamp : max (0 : ℝ) (min M (g₀ x)) ≤ |g₀ x| := by
          rcases le_total (g₀ x) 0 with h0 | h0
          · rw [min_eq_right (h0.trans hM.le), max_eq_left h0]; exact abs_nonneg _
          · rcases le_total (g₀ x) M with hM' | hM'
            · rw [min_eq_right hM', max_eq_right h0, abs_of_nonneg h0]
            · rw [min_eq_left hM', max_eq_right hM.le, abs_of_nonneg h0]; exact hM'
        calc χ x * max (0 : ℝ) (min M (g₀ x)) ≤ 1 * |g₀ x| :=
              mul_le_mul (hχ_01 x).2 hclamp (le_max_left _ _) zero_le_one
          _ = |g₀ x| := one_mul _
    exact (integral_mono hint_wg (hw₀_int.sub hg₀_int).norm hpt).trans hg₀_L1
  have hstep2 := hδ_spec w₀ g (htr_meas k₀) hg_cont.measurable hw₀_bd hg_bd hw₀_supp2 hg_supp2 hg_L1
  -- Step 3: Tent mollification h of g
  have hg_csupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) R₁) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hx (hg_supp1 x hgt.le)
  have hg_unif : UniformContinuous g := hg_csupp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at hg_unif
  let volR₂ : ℝ := (μ (Metric.closedBall (0 : X) R₂)).toReal + 1
  have hvolR₂ : 0 < volR₂ := by positivity
  obtain ⟨η₀, hη₀, hη₀_spec⟩ := hg_unif (δ / volR₂) (div_pos hδ hvolR₂)
  let η : ℝ := min (η₀ / 2) (1 / 2 : ℝ)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_lt : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let tent : X → ℝ := fun z => max (0 : ℝ) (1 - ‖z‖ / η)
  have htent_cont : Continuous tent := continuous_const.max (continuous_const.sub (continuous_norm.div_const η))
  have htent_nn : ∀ z, 0 ≤ tent z := fun z => le_max_left _ _
  have htent_supp : ∀ z, η ≤ ‖z‖ → tent z = 0 := fun z hz => by
    have : 1 - ‖z‖ / η ≤ 0 := by rw [sub_nonpos, one_le_div hη]; exact hz
    exact max_eq_left this
  have htent_lip : ∀ z₁ z₂ : X, |tent z₁ - tent z₂| ≤ (1 / η) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
      intro a b; rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp [max_eq_left ha, max_eq_left hb]
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_right ha, max_eq_right hb]
    calc |tent z₁ - tent z₂| ≤ |(1 - ‖z₁‖ / η) - (1 - ‖z₂‖ / η)| := hmax _ _
      _ = |‖z₂‖ - ‖z₁‖| / η := by
          rw [show (1 - ‖z₁‖ / η) - (1 - ‖z₂‖ / η) = (‖z₂‖ - ‖z₁‖) / η by ring, abs_div, abs_of_pos hη]
      _ ≤ ‖z₂ - z₁‖ / η := div_le_div_of_nonneg_right (abs_norm_sub_norm_le z₂ z₁) hη.le
      _ = (1 / η) * ‖z₁ - z₂‖ := by rw [norm_sub_rev, one_div, inv_mul_eq_div]
  have htent_int : Integrable tent μ := by
    have heq : tent = Set.indicator (Metric.closedBall (0 : X) η) tent := by
      ext z
      by_cases hz : z ∈ Metric.closedBall (0 : X) η
      · simp [hz]
      · rw [Metric.mem_closedBall, dist_zero_right] at hz
        simp [hz, htent_supp z (le_of_not_ge hz)]
    rw [heq]
    exact (htent_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 η)).integrable_indicator
      measurableSet_closedBall
  have htent_int_pos : 0 < ∫ z : X, tent z := by
    have hball_pos : 0 < (μ (Metric.ball (0 : X) (η / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
    have hlb : (1 / 2 : ℝ) * (μ (Metric.ball (0 : X) (η / 2))).toReal ≤ ∫ z : X, tent z := by
      calc (1 / 2 : ℝ) * (μ (Metric.ball (0 : X) (η / 2))).toReal
          = ∫ _ in Metric.ball (0 : X) (η / 2), (1 / 2 : ℝ) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ z in Metric.ball (0 : X) (η / 2), tent z ∂μ := by
              refine integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne))
                htent_int.integrableOn ?_
              filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
              rw [Metric.mem_ball, dist_zero_right] at hz
              have : (1 / 2 : ℝ) ≤ 1 - ‖z‖ / η := by
                have hdiv : ‖z‖ / η < 1 / 2 := by rw [div_lt_iff₀ hη]; linarith
                linarith
              exact this.trans (le_max_right _ _)
        _ ≤ ∫ z : X, tent z := setIntegral_le_integral htent_int (Eventually.of_forall htent_nn)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hball_pos]
  let cφ : ℝ := (∫ z : X, tent z)⁻¹
  have hcφ : 0 < cφ := inv_pos.mpr htent_int_pos
  let φ : X → ℝ := fun z => cφ * tent z
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z => mul_nonneg hcφ.le (htent_nn z)
  have hφ_int : Integrable φ μ := htent_int.const_mul cφ
  have hφ_one : ∫ z : X, φ z = 1 := by
    dsimp only [φ]
    rw [integral_const_mul, inv_mul_cancel₀ htent_int_pos.ne']
  have hφ_supp : ∀ z, η ≤ ‖z‖ → φ z = 0 := fun z hz => by simp [φ, htent_supp z hz]
  have hφ_lip : ∀ z₁ z₂ : X, |φ z₁ - φ z₂| ≤ (cφ / η) * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    dsimp only [φ]
    rw [← mul_sub, abs_mul, abs_of_pos hcφ]
    calc cφ * |tent z₁ - tent z₂| ≤ cφ * ((1 / η) * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left (htent_lip z₁ z₂) hcφ.le
      _ = (cφ / η) * ‖z₁ - z₂‖ := by ring
  let h : X → ℝ := fun x => ∫ y : X, g y * φ (x - y)
  have hg_int : Integrable g μ := by
    have heq : g = Set.indicator (Metric.closedBall (0 : X) R₁) g := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : X) R₁
      · simp [hx]
      · rw [Metric.mem_closedBall, dist_zero_right] at hx; simp [hx, hg_supp1 x (le_of_not_ge hx)]
    rw [heq]
    exact (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁)).integrable_indicator
      measurableSet_closedBall
  have h_eq_shift : ∀ x : X, h x = ∫ z : X, g (x - z) * φ z := by
    intro x
    dsimp only [h]
    have h1 := integral_sub_left_eq_self (fun y => g y * φ (x - y)) μ x
    simpa only [sub_sub_cancel] using h1.symm
  have hh_bd : ∀ x, 0 ≤ h x ∧ h x ≤ M := by
    intro x
    rw [h_eq_shift x]
    have hint_x : Integrable (fun z : X => g (x - z) * φ z) μ := by
      refine (hφ_int.const_mul M).mono'
        ((hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hg_bd _).1 (hφ_nn z))]
      exact mul_le_mul_of_nonneg_right (hg_bd _).2 (hφ_nn z)
    refine ⟨integral_nonneg fun z => mul_nonneg (hg_bd _).1 (hφ_nn z), ?_⟩
    calc ∫ z : X, g (x - z) * φ z ≤ ∫ z : X, M * φ z :=
          integral_mono hint_x (hφ_int.const_mul M) fun z => mul_le_mul_of_nonneg_right (hg_bd _).2 (hφ_nn z)
      _ = M * ∫ z : X, φ z := integral_const_mul _ _
      _ = M := by rw [hφ_one, mul_one]
  have hh_supp : ∀ x, R₂ ≤ ‖x‖ → h x = 0 := by
    intro x hx
    rw [h_eq_shift x]
    have hzero : ∀ z : X, g (x - z) * φ z = 0 := by
      intro z
      by_cases hz : η ≤ ‖z‖
      · rw [hφ_supp z hz, mul_zero]
      · push Not at hz
        have hnorm : R₁ ≤ ‖x - z‖ := by
          have htri := norm_sub_norm_le x z
          dsimp only [R₂] at hx; linarith
        rw [hg_supp1 (x - z) hnorm, zero_mul]
    simp_rw [hzero, integral_zero]
  let L : ℝ := (∫ y : X, g y) * (cφ / η)
  have hL : 0 ≤ L := mul_nonneg (integral_nonneg fun y => (hg_bd y).1) (by positivity)
  have hh_lip : ∀ x₁ x₂ : X, |h x₁ - h x₂| ≤ L * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hint_x : ∀ x : X, Integrable (fun y : X => g y * φ (x - y)) μ := fun x => by
      refine (hg_int.const_mul cφ).mono'
        (hg_cont.aestronglyMeasurable.mul
          ((htent_cont.const_mul cφ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hg_bd y).1 (hφ_nn _))]
      have htent1 : tent (x - y) ≤ 1 := max_le zero_le_one (by linarith [div_nonneg (norm_nonneg (x - y)) hη.le])
      have hφc : φ (x - y) ≤ cφ := by dsimp only [φ]; nlinarith
      nlinarith [(hg_bd y).1]
    dsimp only [h]
    rw [← integral_sub (hint_x x₁) (hint_x x₂)]
    calc |∫ y : X, (g y * φ (x₁ - y) - g y * φ (x₂ - y))|
        ≤ ∫ y : X, |g y * φ (x₁ - y) - g y * φ (x₂ - y)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : X => g y * φ (x₁ - y) - g y * φ (x₂ - y))
      _ ≤ ∫ y : X, g y * ((cφ / η) * ‖x₁ - x₂‖) := by
          refine integral_mono ((hint_x x₁).sub (hint_x x₂)).abs (hg_int.mul_const _) fun y => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hg_bd y).1]
          refine mul_le_mul_of_nonneg_left ?_ (hg_bd y).1
          have hsub : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by abel
          simpa only [hsub] using hφ_lip (x₁ - y) (x₂ - y)
      _ = (∫ y : X, g y) * ((cφ / η) * ‖x₁ - x₂‖) := integral_mul_const _ _
      _ = L * ‖x₁ - x₂‖ := by dsimp only [L]; ring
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
  have hh_pt_close : ∀ x : X, |h x - g x| ≤ δ / volR₂ := by
    intro x
    rw [h_eq_shift x]
    have hg_mul : g x = ∫ z : X, g x * φ z := by rw [integral_const_mul, hφ_one, mul_one]
    have hint1 : Integrable (fun z : X => g (x - z) * φ z) μ := by
      refine (hφ_int.const_mul M).mono'
        ((hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hg_bd _).1 (hφ_nn z))]
      exact mul_le_mul_of_nonneg_right (hg_bd _).2 (hφ_nn z)
    have hint2 : Integrable (fun z : X => g x * φ z) μ := hφ_int.const_mul (g x)
    conv_lhs => rw [hg_mul, ← integral_sub hint1 hint2]
    calc |∫ z : X, (g (x - z) * φ z - g x * φ z)|
        ≤ ∫ z : X, |g (x - z) * φ z - g x * φ z| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z : X => g (x - z) * φ z - g x * φ z)
      _ ≤ ∫ z : X, (δ / volR₂) * φ z := by
          refine integral_mono (hint1.sub hint2).abs (hφ_int.const_mul (δ / volR₂)) fun z => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hφ_nn z)]
          by_cases hz : η ≤ ‖z‖
          · simp [hφ_supp z hz]
          · push Not at hz
            have hdist : dist (x - z) x < η₀ := by
              rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg]
              exact hz.trans hη_lt
            have hlt := (hη₀_spec hdist).le
            rw [Real.dist_eq] at hlt
            exact mul_le_mul_of_nonneg_right hlt (hφ_nn z)
      _ = (δ / volR₂) * ∫ z : X, φ z := integral_const_mul _ _
      _ = δ / volR₂ := by rw [hφ_one, mul_one]
  have hh_L1 : ∫ x : X, |h x - g x| ≤ δ := by
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R₂) (fun _ => δ / volR₂)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R₂).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hh_int : Integrable h μ := by
      have heq : h = Set.indicator (Metric.closedBall (0 : X) R₂) h := by
        ext x
        by_cases hx : x ∈ Metric.closedBall (0 : X) R₂
        · simp [hx]
        · rw [Metric.mem_closedBall, dist_zero_right] at hx; simp [hx, hh_supp x (le_of_not_ge hx)]
      rw [heq]
      exact (hh_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₂)).integrable_indicator
        measurableSet_closedBall
    calc ∫ x : X, |h x - g x|
        ≤ ∫ x : X, Set.indicator (Metric.closedBall (0 : X) R₂) (fun _ => δ / volR₂) x := by
          refine integral_mono (hh_int.sub hg_int).abs hdom fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : X) R₂
          · rw [Set.indicator_of_mem hx]; exact hh_pt_close x
          · rw [Set.indicator_of_notMem hx]
            have hgt : R₂ < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
            rw [hh_supp x hgt.le, hg_supp2 x hgt, sub_self, abs_zero]
      _ = (μ (Metric.closedBall (0 : X) R₂)).toReal * (δ / volR₂) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]; rfl
      _ ≤ volR₂ * (δ / volR₂) := by
          have : (μ (Metric.closedBall (0 : X) R₂)).toReal ≤ volR₂ := by dsimp only [volR₂]; linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = δ := mul_div_cancel₀ δ hvolR₂.ne'
  have hstep3 := hδ_spec h g hh_cont.measurable hg_cont.measurable hh_bd hg_bd
    (fun x hx => hh_supp x hx.le) hg_supp2 hh_L1
  -- Combine Steps 1, 2, 3
  have hk0_2 : |mass2 w₀ - mass2 w| < ε₁ := by
    dsimp only [w₀]; simpa only [Metric.mem_ball, Real.dist_eq, hu_mass2] using hk₀.1
  have hk0_q : |massQ q w₀ - massQ q w| < ε₁ := by
    dsimp only [w₀]; simpa only [Metric.mem_ball, Real.dist_eq, hu_massQ] using hk₀.2.1
  have hk0_D : |D w₀ - D w| < ε₁ := by
    dsimp only [w₀]; simpa only [Metric.mem_ball, Real.dist_eq, hu_D] using hk₀.2.2.1
  have hk0_V : |V w₀ - V w| < ε₁ := by
    dsimp only [w₀]; simpa only [Metric.mem_ball, Real.dist_eq, hu_V] using hk₀.2.2.2
  have hε₁_3 : 3 * ε₁ ≤ ε := by linarith [min_le_left (ε / 3) (D w / 3)]
  have hε₁_D : 3 * ε₁ ≤ D w := by linarith [min_le_right (ε / 3) (D w / 3)]
  have hclose2 : |mass2 h - mass2 w| < ε := by
    have htri1 := abs_sub_le (mass2 h) (mass2 g) (mass2 w₀)
    have htri2 := abs_sub_le (mass2 h) (mass2 w₀) (mass2 w)
    rw [abs_sub_comm (mass2 g) (mass2 w₀)] at htri1
    linarith [hstep3.1, hstep2.1]
  have hcloseQ : |massQ q h - massQ q w| < ε := by
    have htri1 := abs_sub_le (massQ q h) (massQ q g) (massQ q w₀)
    have htri2 := abs_sub_le (massQ q h) (massQ q w₀) (massQ q w)
    rw [abs_sub_comm (massQ q g) (massQ q w₀)] at htri1
    linarith [hstep3.2.1, hstep2.2.1]
  have hcloseD : |D h - D w| < ε := by
    have htri1 := abs_sub_le (D h) (D g) (D w₀)
    have htri2 := abs_sub_le (D h) (D w₀) (D w)
    rw [abs_sub_comm (D g) (D w₀)] at htri1
    linarith [hstep3.2.2.1, hstep2.2.2.1]
  have hcloseV : |V h - V w| < ε := by
    have htri1 := abs_sub_le (V h) (V g) (V w₀)
    have htri2 := abs_sub_le (V h) (V w₀) (V w)
    rw [abs_sub_comm (V g) (V w₀)] at htri1
    linarith [hstep3.2.2.2, hstep2.2.2.2]
  have hDh_pos : 0 < D h := by
    have htri1 := abs_sub_le (D h) (D g) (D w₀)
    have htri2 := abs_sub_le (D h) (D w₀) (D w)
    rw [abs_sub_comm (D g) (D w₀)] at htri1
    have hlt : |D h - D w| < 3 * ε₁ := by linarith [hstep3.2.2.1, hstep2.2.2.1]
    linarith [(abs_lt.mp hlt).1]
  have hhnz : ¬ (h =ᵐ[μ] (fun _ => (0 : ℝ))) := by
    intro hz
    have h0 : D h = 0 := by rw [D_congr_ae hz]; unfold D pot; simp
    linarith
  exact ⟨h, M, L, R₂, hM.le, hL, hR₂, hh_bd, hh_supp, hh_lip, hhnz, hclose2, hcloseQ, hcloseD, hcloseV⟩

theorem approx_radial_symmetrize {q : ℝ} (hq : q ∈ I) {w : X → ℝ}
    (hw2 : MemLp w 2 μ) (hwq : MemLp w (ENNReal.ofReal q) μ)
    (hnz : ¬ (w =ᵐ[μ] (fun _ => (0 : ℝ)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ → ℝ), Continuous (fun x : X => f ‖x‖) ∧ AntitoneOn f (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ f r) ∧
      MemLp (fun x : X => f ‖x‖) 2 μ ∧ MemLp (fun x : X => f ‖x‖) (ENNReal.ofReal q) μ ∧
      ¬ ((fun x : X => f ‖x‖) =ᵐ[μ] (fun _ => (0 : ℝ))) ∧
      |mass2 (fun x : X => f ‖x‖) - mass2 w| < ε ∧
      |massQ q (fun x : X => f ‖x‖) - massQ q w| < ε ∧
      |V (fun x : X => f ‖x‖) - V w| < ε ∧
      D w - ε < D (fun x : X => f ‖x‖) := by
  obtain ⟨h, M, L, R, hM, hL, hR, hh_bd, hh_supp, hh_lip, hhnz, h2, hq', hD, hV⟩ :=
    approx_lipschitz_compact hq hw2 hwq hnz hε
  obtain ⟨v, hv_cont, hv_bd, hv_supp, hv_rad, hv_m2, hv_mQ, hv_V, hv_D⟩ :=
    symmetrize_lipschitz_compact hq hM hL hR hh_bd hh_supp hh_lip
  let e₀ : X := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let f : ℝ → ℝ := fun r => v (r • e₀)
  have hv_eq : ∀ x : X, v x = f ‖x‖ := fun x => by
    have hnorm : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₀, mul_one]
    exact le_antisymm (hv_rad (‖x‖ • e₀) x hnorm.le) (hv_rad x (‖x‖ • e₀) hnorm.ge)
  have hfun_eq : (fun x : X => f ‖x‖) = v := funext fun x => (hv_eq x).symm
  have hf_anti : AntitoneOn f (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    refine hv_rad (r₁ • e₀) (r₂ • e₀) ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hr₁).le,
      Real.norm_of_nonneg (mem_Ioi.mp hr₂).le, he₀, mul_one, mul_one]
    exact hle
  have hf_nn : ∀ r, 0 < r → 0 ≤ f r := fun r _ => (hv_bd _).1
  have hv_mem : ∀ r : ℝ, 0 < r → MemLp v (ENNReal.ofReal r) μ := fun r hr => by
    refine memLp_of_integrable_rpow hr hv_cont.aestronglyMeasurable ?_
    have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => M ^ r)) μ :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' ((continuous_abs.measurable.comp hv_cont.measurable).pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hx : x ∈ Metric.closedBall (0 : X) R
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (hv_bd x).1]
      exact Real.rpow_le_rpow (hv_bd x).1 (hv_bd x).2 hr.le
    · rw [Set.indicator_of_notMem hx]
      have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
      rw [hv_supp x hgt.le, abs_zero, Real.zero_rpow hr.ne']
  have hv2 : MemLp v 2 μ := by simpa only [ENNReal.ofReal_ofNat] using hv_mem 2 (by norm_num)
  have hvq : MemLp v (ENNReal.ofReal q) μ := hv_mem q (q_pos hq)
  have hvnz : ¬ (v =ᵐ[μ] (fun _ => (0 : ℝ))) := by
    intro hz
    have h0 : mass2 v = 0 := by rw [mass2_congr_ae hz]; unfold mass2; simp
    rw [hv_m2] at h0
    have hpos : 0 < mass2 h := by
      have hh2 : MemLp h 2 μ := by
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
        have hh2' : MemLp h (ENNReal.ofReal 2) μ := by
          refine memLp_of_integrable_rpow (by norm_num) hh_cont.aestronglyMeasurable ?_
          have hdom : Integrable (Set.indicator (Metric.closedBall (0 : X) R) (fun _ => M ^ (2 : ℝ))) μ :=
            (integrableOn_const (hs := (isCompact_closedBall (0 : X) R).measure_lt_top.ne)).integrable_indicator
              measurableSet_closedBall
          refine hdom.mono' ((continuous_abs.measurable.comp hh_cont.measurable).pow_const (2 : ℝ)).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          by_cases hx : x ∈ Metric.closedBall (0 : X) R
          · rw [Set.indicator_of_mem hx, abs_of_nonneg (hh_bd x).1]
            exact Real.rpow_le_rpow (hh_bd x).1 (hh_bd x).2 (by norm_num)
          · rw [Set.indicator_of_notMem hx]
            have hgt : R < ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; exact lt_of_not_ge hx
            rw [hh_supp x hgt.le, abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        simpa only [ENNReal.ofReal_ofNat] using hh2'
      exact mass2_pos hh2 hhnz
    linarith
  refine ⟨f, ?_, hf_anti, hf_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hfun_eq]
  · rwa [hfun_eq]
  · rwa [hfun_eq]
  · rwa [hfun_eq]
  · rw [hfun_eq, hv_m2]; exact h2
  · rw [hfun_eq, hv_mQ]; exact hq'
  · rw [hfun_eq, hv_V]; exact hV
  · rw [hfun_eq]
    have hlt := (abs_lt.mp hD).1
    linarith

end RedRadius
