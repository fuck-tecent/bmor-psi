import Conjectures.Tfc.Tf095.Elementary
import Conjectures.Tfc.Tf095.Bilinear
import Conjectures.Tfc.Tf082SmoothTests.Maximizer

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace Tf095

/-! ## Maximizer Existence & Value Identity -/

lemma exists_maximizer (s : ℝ) (hs : 0 < s) : ∃ f, G s f :=
  (TF082.variational_branch s hs).1

lemma F_eq_S_of_G {s : ℝ} {f : X → ℝ} (hf : G s f) :
    Tf093.F s f = Tf093.S s := by
  unfold Tf093.S
  apply le_antisymm
  · exact le_csSup ⟨Tf093.F s f, fun a ⟨g, hg, ha⟩ => ha ▸ hf.2.2 g hg⟩ ⟨f, hf.1, rfl⟩
  · exact csSup_le ⟨Tf093.F s f, f, hf.1, rfl⟩ (fun a ⟨g, hg, ha⟩ => ha ▸ hf.2.2 g hg)

/-! ## Elementary Cauchy-Schwarz & Tail Truncation Helpers -/

lemma integral_mul_le_sqrt_mul_sqrt {u v : X → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ x : X, |u x * v x|) ≤
      Real.sqrt (∫ x : X, (u x) ^ 2) * Real.sqrt (∫ x : X, (v x) ^ 2) := by
  have hu2 := hu.integrable_sq
  have hv2 := hv.integrable_sq
  have huv := (hu.integrable_mul hv).abs
  have hIu : 0 ≤ ∫ x : X, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hIv : 0 ≤ ∫ x : X, (v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  by_cases h0u : (∫ x : X, (u x) ^ 2) = 0
  · have hae : (fun x => (u x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu2).mp h0u
    have hae0 : (fun x => |u x * v x|) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have hux : u x = 0 := sq_eq_zero_iff.mp hx
      simp [hux]
    have hzero : (∫ x : X, |u x * v x|) = 0 := by rw [integral_congr_ae hae0]; simp
    rw [hzero, h0u, Real.sqrt_zero, zero_mul]
  by_cases h0v : (∫ x : X, (v x) ^ 2) = 0
  · have hae : (fun x => (v x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv2).mp h0v
    have hae0 : (fun x => |u x * v x|) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have hvx : v x = 0 := sq_eq_zero_iff.mp hx
      simp [hvx]
    have hzero : (∫ x : X, |u x * v x|) = 0 := by rw [integral_congr_ae hae0]; simp
    rw [hzero, h0v, Real.sqrt_zero, mul_zero]
  have hpu : 0 < ∫ x : X, (u x) ^ 2 := lt_of_le_of_ne hIu (Ne.symm h0u)
  have hpv : 0 < ∫ x : X, (v x) ^ 2 := lt_of_le_of_ne hIv (Ne.symm h0v)
  set a := Real.sqrt (∫ x : X, (u x) ^ 2)
  set b := Real.sqrt (∫ x : X, (v x) ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr hpu
  have hb : 0 < b := Real.sqrt_pos.mpr hpv
  have hmono : (∫ x : X, |u x * v x|) ≤
      ∫ x : X, (b / (2 * a)) * (u x) ^ 2 + (a / (2 * b)) * (v x) ^ 2 := by
    refine integral_mono huv ((hu2.const_mul _).add (hv2.const_mul _)) fun x => ?_
    have hsq : 0 ≤ (Real.sqrt (b / a) * |u x| - Real.sqrt (a / b) * |v x|) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt (by positivity)
    have h2 : (Real.sqrt (a / b)) ^ 2 = a / b := Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (b / a) * (a / b) = 1 by field_simp [ha.ne', hb.ne'],
        Real.sqrt_one]
    rw [abs_mul]
    have hsq_u : |u x| ^ 2 = (u x) ^ 2 := sq_abs _
    have hsq_v : |v x| ^ 2 = (v x) ^ 2 := sq_abs _
    have hexp : (Real.sqrt (b / a) * |u x| - Real.sqrt (a / b) * |v x|) ^ 2 =
        (b / a) * (u x) ^ 2 - 2 * (|u x| * |v x|) + (a / b) * (v x) ^ 2 := by
      calc
        _ = (Real.sqrt (b / a)) ^ 2 * |u x| ^ 2 -
              2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * (|u x| * |v x|) +
              (Real.sqrt (a / b)) ^ 2 * |v x| ^ 2 := by ring
        _ = (b / a) * (u x) ^ 2 - 2 * (|u x| * |v x|) + (a / b) * (v x) ^ 2 := by
              rw [h1, h2, h12, hsq_u, hsq_v]; ring
    have hhalf : b / (2 * a) * (u x) ^ 2 + a / (2 * b) * (v x) ^ 2 =
        ((b / a) * (u x) ^ 2 + (a / b) * (v x) ^ 2) / 2 := by ring
    linarith
  rw [integral_add (hu2.const_mul _) (hv2.const_mul _), integral_const_mul, integral_const_mul] at hmono
  have ha2 : (∫ x : X, (u x) ^ 2) = a ^ 2 := (Real.sq_sqrt hIu).symm
  have hb2 : (∫ x : X, (v x) ^ 2) = b ^ 2 := (Real.sq_sqrt hIv).symm
  rw [ha2, hb2] at hmono
  have heq : b / (2 * a) * a ^ 2 + a / (2 * b) * b ^ 2 = a * b := by
    field_simp [ha.ne', hb.ne']; ring
  linarith

/-- For any L² function g, ∫_{|g| > L} g² → 0 as L → ∞. -/
lemma tendsto_tail_L2 {g : X → ℝ} (hg : Integrable (fun x : X => (g x) ^ 2) volume)
    (hgm : AEStronglyMeasurable g volume) :
    Tendsto (fun L : ℝ => ∫ x : X, if L < |g x| then (g x) ^ 2 else 0) atTop (nhds 0) := by
  have h0 : nhds (0 : ℝ) = nhds (∫ _x : X, (0 : ℝ)) := by simp
  rw [h0]
  let g' : X → ℝ := hgm.mk g
  have hg'_meas : Measurable g' := hgm.stronglyMeasurable_mk.measurable
  have hge : g =ᵐ[volume] g' := hgm.ae_eq_mk
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (g x) ^ 2) ?_ ?_ hg ?_
  · refine .of_forall fun L => ?_
    have hset : MeasurableSet {x : X | L < |g' x|} :=
      measurableSet_lt measurable_const hg'_meas.abs
    have hm' : AEStronglyMeasurable (fun x : X => if L < |g' x| then (g' x) ^ 2 else 0) volume := by
      have heq : (fun x : X => if L < |g' x| then (g' x) ^ 2 else 0) =
          {x : X | L < |g' x|}.indicator (fun x => (g' x) ^ 2) := by
        funext x; simp [Set.indicator]
      rw [heq]
      exact (hg'_meas.pow_const 2).aestronglyMeasurable.indicator hset
    refine hm'.congr ?_
    filter_upwards [hge] with x hx
    rw [hx]
  · refine .of_forall fun L => .of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · rw [abs_zero]; exact sq_nonneg _
  · refine .of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ioi_mem_atTop |g x|] with L hL
    exact (if_neg (not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hL)))).symm

lemma abs_sub_one_sub_mul_log_le_sq_nonneg {t : ℝ} (ht : 0 ≤ t) :
    |t - 1 - t * Real.log t| ≤ (t - 1) ^ 2 := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have h1 := sub_one_le_mul_log hpos
    have h2 := mul_log_sub_sub_one_le_sq hpos
    rw [abs_le]
    constructor <;> linarith

lemma integral_B_mul_sub_B {f : X → ℝ} (hf : A f) :
    2 * (∫ x : X, B x * (f x - B x)) = -(∫ x : X, (f x - B x) ^ 2) := by
  have hf2 : Integrable (fun x : X => (f x) ^ 2) volume := A_sq_integrable hf
  have hB2 : Integrable (fun x : X => (B x) ^ 2) volume :=
    (espace_B.1).integrable_sq
  have hsub2 : Integrable (fun x : X => (f x - B x) ^ 2) volume :=
    ((espace_of_A hf).1.sub espace_B.1).integrable_sq
  have hpt : (fun x : X => 2 * (B x * (f x - B x))) =
      fun x => (f x) ^ 2 - (B x) ^ 2 - (f x - B x) ^ 2 := by
    funext x; ring
  have hfB : Integrable (fun x : X => (f x) ^ 2 - (B x) ^ 2) volume := hf2.sub hB2
  rw [← integral_const_mul, hpt, integral_sub hfB hsub2, integral_sub hf2 hB2]
  have hAf : (∫ x : X, (f x) ^ 2) = 1 := hf.2.2.2.2.1
  have hAB : (∫ x : X, (B x) ^ 2) = 1 := Tf093.area_B
  linarith

/-! ## Interior & Exterior First-Order Linear Bounds -/

/-- Interior error bound: for every ε > 0, ∃ C₁ > 0 such that for all centered f ∈ A,
    |∫ Q * ((f - 1) - f log f)| ≤ ε * √(M f) + C₁ * M f. -/
lemma interior_linear_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : X → ℝ, A f → centered f →
      |∫ x : X, Q x * ((f x - 1) - f x * Real.log (f x))| ≤
        ε * Real.sqrt (M f) + C₁ * M f := by
  have ht := tendsto_tail_L2 Tf093.Q_sq_integrable Tf093.Q_memLp.aestronglyMeasurable
  let δ_Q : ℝ := (ε / (1 + Real.sqrt 56 + 1)) ^ 2
  have hδ_pos : 0 < δ_Q := by positivity
  have hev := (Metric.tendsto_atTop.mp ht) δ_Q hδ_pos
  obtain ⟨L₀, hL₀⟩ := hev
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail : (∫ x : X, if L < |Q x| then (Q x) ^ 2 else 0) < δ_Q := by
    have h1 := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => by
      split_ifs; exact sq_nonneg _; exact le_rfl)] at h1
    exact h1
  refine ⟨56 * L, by positivity, fun f hf hfc => ?_⟩
  have hEf := espace_of_A hf
  have hfl_mem : MemLp (fun x : X => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  have hsub_mem : MemLp (fun x : X => f x - B x) 2 volume := hEf.1.sub espace_B.1
  have hQ_mem : MemLp Q 2 volume := Tf093.Q_memLp
  -- Note Q x = 0 when ‖x‖ ≥ R, so Q x * (f x - 1) = Q x * (f x - B x)!
  have hQ_sub : ∀ x : X, Q x * ((f x - 1) - f x * Real.log (f x)) =
      Q x * ((f x - B x) - f x * Real.log (f x)) := by
    intro x
    by_cases hx : ‖x‖ < R
    · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
      rw [hBx]
    · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
      have hQx : Q x = 0 := by unfold Q Tf093.Q; change B x * _ = 0; rw [hBx, zero_mul]
      rw [hQx, zero_mul, zero_mul]
  simp_rw [hQ_sub]
  have hint_prod : Integrable (fun x : X => Q x * ((f x - B x) - f x * Real.log (f x))) volume :=
    hQ_mem.integrable_mul (hsub_mem.sub hfl_mem)
  -- Split by |Q x| ≤ L vs |Q x| > L
  let Q_hi : X → ℝ := fun x => if L < |Q x| then Q x else 0
  have hQhi_mem : MemLp Q_hi 2 volume := by
    refine hQ_mem.mono ?_ (.of_forall fun x => ?_)
    · let Q' := hQ_mem.aestronglyMeasurable.mk Q
      have hQ'_meas : Measurable Q' := hQ_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hset : MeasurableSet {x : X | L < |Q' x|} :=
        measurableSet_lt measurable_const hQ'_meas.abs
      have hm' : AEStronglyMeasurable (fun x : X => if L < |Q' x| then Q' x else 0) volume := by
        have heq : (fun x : X => if L < |Q' x| then Q' x else 0) =
            {x : X | L < |Q' x|}.indicator Q' := by funext x; simp [Set.indicator]
        rw [heq]; exact hQ'_meas.aestronglyMeasurable.indicator hset
      refine hm'.congr ?_
      filter_upwards [hQ_mem.aestronglyMeasurable.ae_eq_mk] with x hx
      dsimp [Q_hi]; rw [hx]
    · dsimp [Q_hi]; split_ifs
      · exact le_rfl
      · simp
  have hQhi_sq : (∫ x : X, (Q_hi x) ^ 2) = ∫ x : X, if L < |Q x| then (Q x) ^ 2 else 0 := by
    congr 1; funext x; dsimp [Q_hi]; split_ifs <;> simp
  have hdom_int : Integrable (fun x : X =>
      L * (f x - B x) ^ 2 + |Q_hi x * (f x - B x)| + |Q_hi x * (f x * Real.log (f x))|) volume :=
    ((hsub_mem.integrable_sq.const_mul L).add (hQhi_mem.integrable_mul hsub_mem).abs).add
      (hQhi_mem.integrable_mul hfl_mem).abs
  have hpt : ∀ᵐ x ∂volume,
      |Q x * ((f x - B x) - f x * Real.log (f x))| ≤
        L * (f x - B x) ^ 2 + |Q_hi x * (f x - B x)| + |Q_hi x * (f x * Real.log (f x))| := by
    filter_upwards [hf.2.1] with x hfx
    by_cases hx : ‖x‖ < R
    · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
      by_cases hQL : L < |Q x|
      · have hQhi : Q_hi x = Q x := if_pos hQL
        rw [hQhi]
        have htri : |(f x - B x) - f x * Real.log (f x)| ≤ |f x - B x| + |f x * Real.log (f x)| :=
          abs_sub _ _
        have h1 : |Q x * ((f x - B x) - f x * Real.log (f x))| ≤
            |Q x * (f x - B x)| + |Q x * (f x * Real.log (f x))| := by
          rw [abs_mul, abs_mul, abs_mul]
          nlinarith [abs_nonneg (Q x)]
        have hnn : 0 ≤ L * (f x - B x) ^ 2 := by positivity
        linarith
      · have hQle : |Q x| ≤ L := not_lt.mp hQL
        rw [hBx, abs_mul]
        have hsq := abs_sub_one_sub_mul_log_le_sq_nonneg hfx
        have h1 : |Q x| * |f x - 1 - f x * Real.log (f x)| ≤ L * (f x - 1) ^ 2 :=
          mul_le_mul hQle hsq (abs_nonneg _) hL_pos.le
        have hnn1 : 0 ≤ |Q_hi x * (f x - 1)| := abs_nonneg _
        have hnn2 : 0 ≤ |Q_hi x * (f x * Real.log (f x))| := abs_nonneg _
        linarith
    · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
      have hQx : Q x = 0 := by unfold Q Tf093.Q; change B x * _ = 0; rw [hBx, zero_mul]
      rw [hQx, zero_mul, abs_zero]
      have h1 : 0 ≤ L * (f x - B x) ^ 2 := by positivity
      linarith [abs_nonneg (Q_hi x * (f x - B x)), abs_nonneg (Q_hi x * (f x * Real.log (f x)))]
  have hstep1 : |∫ x : X, Q x * ((f x - B x) - f x * Real.log (f x))| ≤
      L * (∫ x : X, (f x - B x) ^ 2) +
        (∫ x : X, |Q_hi x * (f x - B x)|) +
        (∫ x : X, |Q_hi x * (f x * Real.log (f x))|) := by
    calc
      |∫ x : X, Q x * ((f x - B x) - f x * Real.log (f x))|
        ≤ ∫ x : X, |Q x * ((f x - B x) - f x * Real.log (f x))| := abs_integral_le_integral_abs
      _ ≤ ∫ x : X, (L * (f x - B x) ^ 2 + |Q_hi x * (f x - B x)| +
            |Q_hi x * (f x * Real.log (f x))|) := integral_mono_ae hint_prod.abs hdom_int hpt
      _ = _ := by
          have ha : Integrable (fun x : X => L * (f x - B x) ^ 2) volume :=
            hsub_mem.integrable_sq.const_mul L
          have hb : Integrable (fun x : X => |Q_hi x * (f x - B x)|) volume :=
            (hQhi_mem.integrable_mul hsub_mem).abs
          have hc : Integrable (fun x : X => |Q_hi x * (f x * Real.log (f x))|) volume :=
            (hQhi_mem.integrable_mul hfl_mem).abs
          have hab : Integrable (fun x : X => L * (f x - B x) ^ 2 + |Q_hi x * (f x - B x)|) volume :=
            ha.add hb
          rw [integral_add hab hc, integral_add ha hb, integral_const_mul]
  have hCS1 := integral_mul_le_sqrt_mul_sqrt hQhi_mem hsub_mem
  have hCS2 := integral_mul_le_sqrt_mul_sqrt hQhi_mem hfl_mem
  have hL2 := centered_L2_sub_B_le hf hfc
  have hMnn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hsqrt_sub : Real.sqrt (∫ x : X, (f x - B x) ^ 2) ≤ Real.sqrt 56 * Real.sqrt (M f) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 56)]
    exact Real.sqrt_le_sqrt hL2
  have hsqrt_Qhi : Real.sqrt (∫ x : X, (Q_hi x) ^ 2) ≤ ε / (1 + Real.sqrt 56 + 1) := by
    rw [hQhi_sq]
    have h1 := Real.sqrt_le_sqrt htail.le
    refine h1.trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  have hterm1 : L * (∫ x : X, (f x - B x) ^ 2) ≤ 56 * L * M f := by nlinarith
  have hterm2 : (∫ x : X, |Q_hi x * (f x - B x)|) + (∫ x : X, |Q_hi x * (f x * Real.log (f x))|) ≤
      ε * Real.sqrt (M f) := by
    have hsq_nn : 0 ≤ Real.sqrt (∫ x : X, (Q_hi x) ^ 2) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (∫ x : X, (Q_hi x) ^ 2) * Real.sqrt (∫ x : X, (f x - B x) ^ 2) ≤
        (ε / (1 + Real.sqrt 56 + 1)) * (Real.sqrt 56 * Real.sqrt (M f)) :=
      mul_le_mul hsqrt_Qhi hsqrt_sub (Real.sqrt_nonneg _) (by positivity)
    have h2 : Real.sqrt (∫ x : X, (Q_hi x) ^ 2) * Real.sqrt (M f) ≤
        (ε / (1 + Real.sqrt 56 + 1)) * Real.sqrt (M f) :=
      mul_le_mul_of_nonneg_right hsqrt_Qhi (Real.sqrt_nonneg _)
    have hsum : (ε / (1 + Real.sqrt 56 + 1)) * (Real.sqrt 56 * Real.sqrt (M f)) +
        (ε / (1 + Real.sqrt 56 + 1)) * Real.sqrt (M f) ≤ ε * Real.sqrt (M f) := by
      have hden : 0 < 1 + Real.sqrt 56 + 1 := by positivity
      have hfac : (1 + Real.sqrt 56) / (1 + Real.sqrt 56 + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      calc
        _ = ε * ((1 + Real.sqrt 56) / (1 + Real.sqrt 56 + 1)) * Real.sqrt (M f) := by ring
        _ ≤ ε * 1 * Real.sqrt (M f) := by
            have := mul_le_mul_of_nonneg_left hfac hε.le
            exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ = ε * Real.sqrt (M f) := by ring
    change (∫ x : X, |Q_hi x * (f x - B x)|) + (∫ x : X, |Q_hi x * (f x * Real.log (f x))|) ≤ _
    have hM_eq : (∫ x : X, (f x * Real.log (f x)) ^ 2) = M f := rfl
    rw [hM_eq] at hCS2
    linarith
  linarith

/-- Exterior linear bound: for every ε > 0, ∃ C₂ > 0 such that for all centered f ∈ A,
    ∫ (1 - B) * V_B * f ≤ ε * √(M f) + C₂ * M f. -/
lemma exterior_linear_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : X → ℝ, A f → centered f →
      (∫ x : X, (1 - B x) * V_B x * f x) ≤ ε * Real.sqrt (M f) + C₂ * M f := by
  let V_ext : X → ℝ := fun x => (1 - B x) * V_B x
  have hB_meas : Measurable B := by
    change Measurable Tf093.B
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hVext_meas : AEStronglyMeasurable V_ext volume :=
    (measurable_const.sub hB_meas).aestronglyMeasurable.mul V_B_aestronglyMeasurable
  have hVext_sq_int : Integrable (fun x : X => (V_ext x) ^ 2) volume := by
    refine V_B_ext_sq_integrable.congr (.of_forall fun x => ?_)
    dsimp only [V_ext]
    change (1 - B x) * V_B x ^ 2 = ((1 - B x) * V_B x) ^ 2
    by_cases hx : ‖x‖ < R
    · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
      rw [hBx]; ring
    · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
      rw [hBx]; ring
  have hVext_mem : MemLp V_ext 2 volume :=
    (memLp_two_iff_integrable_sq hVext_meas).mpr hVext_sq_int
  -- Pick L > 0 so that √(∫_{|V_ext| > L} V_ext²) * √56 ≤ ε / 2
  have ht := tendsto_tail_L2 hVext_sq_int hVext_meas
  let δ_V : ℝ := (ε / (2 * (Real.sqrt 56 + 1))) ^ 2
  have hδV_pos : 0 < δ_V := by positivity
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp ht) δ_V hδV_pos
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail : (∫ x : X, if L < |V_ext x| then (V_ext x) ^ 2 else 0) < δ_V := by
    have h1 := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => by
      split_ifs; exact sq_nonneg _; exact le_rfl)] at h1
    exact h1
  -- Pick η ∈ (0, 1/2) so that √(∫ V_ext²) / log(1/η) ≤ ε / 2
  let M_V : ℝ := Real.sqrt (∫ x : X, (V_ext x) ^ 2)
  have hMV_nn : 0 ≤ M_V := Real.sqrt_nonneg _
  let A_log : ℝ := max (2 * (M_V + 1) / ε) 1
  have hAlog_pos : 0 < A_log := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := Real.exp (-A_log)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt1 : η < 1 := by
    dsimp [η]; rw [Real.exp_lt_one_iff]; linarith
  have hlog_inv_η : Real.log (1 / η) = A_log := by
    dsimp [η]; rw [one_div, Real.log_inv, Real.log_exp]; ring
  refine ⟨56 * L / η, by positivity, fun f hf hfc => ?_⟩
  have hEf := espace_of_A hf
  have hsub_mem : MemLp (fun x : X => f x - B x) 2 volume := hEf.1.sub espace_B.1
  have hfl_mem : MemLp (fun x : X => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  let V_hi : X → ℝ := fun x => if L < |V_ext x| then V_ext x else 0
  have hVhi_mem : MemLp V_hi 2 volume := by
    refine hVext_mem.mono ?_ (.of_forall fun x => ?_)
    · let V' := hVext_meas.mk V_ext
      have hV'_meas : Measurable V' := hVext_meas.stronglyMeasurable_mk.measurable
      have hset : MeasurableSet {x : X | L < |V' x|} :=
        measurableSet_lt measurable_const hV'_meas.abs
      have hm' : AEStronglyMeasurable (fun x : X => if L < |V' x| then V' x else 0) volume := by
        have heq : (fun x : X => if L < |V' x| then V' x else 0) =
            {x : X | L < |V' x|}.indicator V' := by funext x; simp [Set.indicator]
        rw [heq]; exact hV'_meas.aestronglyMeasurable.indicator hset
      refine hm'.congr ?_
      filter_upwards [hVext_meas.ae_eq_mk] with x hx
      dsimp [V_hi]; rw [hx]
    · dsimp [V_hi]; split_ifs
      · exact le_rfl
      · simp
  have hVhi_sq : (∫ x : X, (V_hi x) ^ 2) = ∫ x : X, if L < |V_ext x| then (V_ext x) ^ 2 else 0 := by
    congr 1; funext x; dsimp [V_hi]; split_ifs <;> simp
  have hint_lhs : Integrable (fun x : X => (1 - B x) * V_B x * f x) volume :=
    hVext_mem.integrable_mul hEf.1
  have hdom_int : Integrable (fun x : X =>
      (1 / A_log) * |V_ext x * (f x * Real.log (f x))| +
        |V_hi x * (f x - B x)| + (L / η) * (f x - B x) ^ 2) volume :=
    (((hVext_mem.integrable_mul hfl_mem).abs.const_mul (1 / A_log)).add
      (hVhi_mem.integrable_mul hsub_mem).abs).add (hsub_mem.integrable_sq.const_mul (L / η))
  have hpt : ∀ᵐ x ∂volume,
      (1 - B x) * V_B x * f x ≤
        (1 / A_log) * |V_ext x * (f x * Real.log (f x))| +
          |V_hi x * (f x - B x)| + (L / η) * (f x - B x) ^ 2 := by
    filter_upwards [hf.2.1] with x hfx
    by_cases hx : ‖x‖ < R
    · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
      rw [hBx, sub_self, zero_mul, zero_mul]
      have h1 : 0 ≤ (1 / A_log) * |V_ext x * (f x * Real.log (f x))| := by positivity
      have h2 : 0 ≤ |V_hi x * (f x - 1)| := abs_nonneg _
      have h3 : 0 ≤ (L / η) * (f x - 1) ^ 2 := by positivity
      linarith
    · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
      have hVnn : 0 ≤ V_ext x := by
        dsimp [V_ext]; rw [hBx, sub_zero, one_mul]; exact V_B_nonneg_ext (not_lt.mp hx)
      change V_ext x * f x ≤ _
      by_cases hfη : f x ≤ η
      · -- Case 1: 0 ≤ f x ≤ η ⇒ f x ≤ |f x * log (f x)| / A_log
        have hf_le : f x ≤ (1 / A_log) * |f x * Real.log (f x)| := by
          rcases hfx.eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hlog_le : Real.log (f x) ≤ -A_log := by
              have h1 := Real.log_le_log hpos hfη
              dsimp [η] at h1; rwa [Real.log_exp] at h1
            have habs : A_log ≤ |Real.log (f x)| := by
              rw [abs_of_nonpos (by linarith)]; linarith
            rw [abs_mul, abs_of_pos hpos, one_div, inv_mul_eq_div, le_div_iff₀ hAlog_pos]
            nlinarith
        have h1 : V_ext x * f x ≤ (1 / A_log) * |V_ext x * (f x * Real.log (f x))| := by
          rw [abs_mul, abs_of_nonneg hVnn]
          have := mul_le_mul_of_nonneg_left hf_le hVnn
          linarith
        have h2 : 0 ≤ |V_hi x * (f x - B x)| := abs_nonneg _
        have h3 : 0 ≤ (L / η) * (f x - B x) ^ 2 := by positivity
        linarith
      · have hfgt : η < f x := not_le.mp hfη
        by_cases hVL : L < |V_ext x|
        · -- Case 2: V_ext x > L ⇒ V_ext x * f x = |V_hi x * (f x - B x)|
          have hVhi : V_hi x = V_ext x := if_pos hVL
          have heq : V_ext x * f x = |V_hi x * (f x - B x)| := by
            rw [hVhi, hBx, sub_zero, abs_of_nonneg (mul_nonneg hVnn hfx)]
          have h1 : 0 ≤ (1 / A_log) * |V_ext x * (f x * Real.log (f x))| := by positivity
          have h3 : 0 ≤ (L / η) * (f x - B x) ^ 2 := by positivity
          linarith
        · -- Case 3: V_ext x ≤ L and f x > η ⇒ V_ext x * f x ≤ (L / η) * (f x - B x)²
          have hVle : V_ext x ≤ L := by
            have := not_lt.mp hVL; rwa [abs_of_nonneg hVnn] at this
          have hstep : V_ext x * f x ≤ (L / η) * (f x - B x) ^ 2 := by
            rw [hBx, sub_zero, div_mul_eq_mul_div, le_div_iff₀ hη_pos]
            calc
              V_ext x * f x * η ≤ L * f x * η :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVle hfx) hη_pos.le
              _ ≤ L * f x * f x :=
                mul_le_mul_of_nonneg_left hfgt.le (mul_nonneg hL_pos.le hfx)
              _ = L * f x ^ 2 := by ring
          have h1 : 0 ≤ (1 / A_log) * |V_ext x * (f x * Real.log (f x))| := by positivity
          have h2 : 0 ≤ |V_hi x * (f x - B x)| := abs_nonneg _
          linarith
  have hstep1 : (∫ x : X, (1 - B x) * V_B x * f x) ≤
      (1 / A_log) * (∫ x : X, |V_ext x * (f x * Real.log (f x))|) +
        (∫ x : X, |V_hi x * (f x - B x)|) +
        (L / η) * (∫ x : X, (f x - B x) ^ 2) := by
    calc
      (∫ x : X, (1 - B x) * V_B x * f x)
        ≤ ∫ x : X, ((1 / A_log) * |V_ext x * (f x * Real.log (f x))| +
            |V_hi x * (f x - B x)| + (L / η) * (f x - B x) ^ 2) :=
          integral_mono_ae hint_lhs hdom_int hpt
      _ = _ := by
          have ha : Integrable (fun x : X => (1 / A_log) * |V_ext x * (f x * Real.log (f x))|) volume :=
            (hVext_mem.integrable_mul hfl_mem).abs.const_mul (1 / A_log)
          have hb : Integrable (fun x : X => |V_hi x * (f x - B x)|) volume :=
            (hVhi_mem.integrable_mul hsub_mem).abs
          have hc : Integrable (fun x : X => (L / η) * (f x - B x) ^ 2) volume :=
            hsub_mem.integrable_sq.const_mul (L / η)
          have hab : Integrable (fun x : X => (1 / A_log) * |V_ext x * (f x * Real.log (f x))| +
              |V_hi x * (f x - B x)|) volume := ha.add hb
          rw [integral_add hab hc, integral_add ha hb, integral_const_mul, integral_const_mul]
  have hCS1 := integral_mul_le_sqrt_mul_sqrt hVext_mem hfl_mem
  have hCS2 := integral_mul_le_sqrt_mul_sqrt hVhi_mem hsub_mem
  have hL2 := centered_L2_sub_B_le hf hfc
  have hM_eq : (∫ x : X, (f x * Real.log (f x)) ^ 2) = M f := rfl
  rw [hM_eq] at hCS1
  have hterm1 : (1 / A_log) * (∫ x : X, |V_ext x * (f x * Real.log (f x))|) ≤
      (ε / 2) * Real.sqrt (M f) := by
    have hA_ge : 2 * (M_V + 1) / ε ≤ A_log := le_max_left _ _
    have h1 : M_V / A_log ≤ ε / 2 := by
      rw [div_le_iff₀ hAlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hA_ge (by positivity : (0 : ℝ) ≤ ε / 2)
      have hsimp : (ε / 2) * (2 * (M_V + 1) / ε) = M_V + 1 := by field_simp [hε.ne']
      linarith
    calc
      (1 / A_log) * (∫ x : X, |V_ext x * (f x * Real.log (f x))|)
        ≤ (1 / A_log) * (M_V * Real.sqrt (M f)) :=
          mul_le_mul_of_nonneg_left hCS1 (by positivity)
      _ = (M_V / A_log) * Real.sqrt (M f) := by ring
      _ ≤ (ε / 2) * Real.sqrt (M f) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hterm2 : (∫ x : X, |V_hi x * (f x - B x)|) ≤ (ε / 2) * Real.sqrt (M f) := by
    have hsqrt_Vhi : Real.sqrt (∫ x : X, (V_hi x) ^ 2) ≤ ε / (2 * (Real.sqrt 56 + 1)) := by
      rw [hVhi_sq]
      exact (Real.sqrt_le_sqrt htail.le).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_sub : Real.sqrt (∫ x : X, (f x - B x) ^ 2) ≤ Real.sqrt 56 * Real.sqrt (M f) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 56)]
      exact Real.sqrt_le_sqrt hL2
    have h1 := mul_le_mul hsqrt_Vhi hsqrt_sub (Real.sqrt_nonneg _) (by positivity)
    have hfac : Real.sqrt 56 / (Real.sqrt 56 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : (ε / (2 * (Real.sqrt 56 + 1))) * (Real.sqrt 56 * Real.sqrt (M f)) ≤
        (ε / 2) * Real.sqrt (M f) := by
      calc
        _ = (ε / 2) * (Real.sqrt 56 / (Real.sqrt 56 + 1)) * Real.sqrt (M f) := by
            have hden : Real.sqrt 56 + 1 ≠ 0 := by positivity
            field_simp [hden]
        _ ≤ (ε / 2) * 1 * Real.sqrt (M f) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac (by positivity)) (Real.sqrt_nonneg _)
        _ = (ε / 2) * Real.sqrt (M f) := by ring
    linarith
  have hterm3 : (L / η) * (∫ x : X, (f x - B x) ^ 2) ≤ (56 * L / η) * M f := by
    have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ L / η)
    exact this.trans_eq (by ring)
  linarith

/-! ## Master Upper Bound via Completed Square -/

lemma master_upper_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 < s → ∀ f : X → ℝ, A f → centered f →
      s * (Tf093.F s f - Tf093.J B) ≤
        2 * Tf093.c - (1 / 2) * (∫ x : X, (s * f x * Real.log (f x) - 2 * Q x) ^ 2) -
          s * (H (fun x => f x - B x)).toReal / (2 * σ) +
          ε * (s * Real.sqrt (M f)) + K * (s * M f) := by
  obtain ⟨C₁, hC₁, h_int⟩ := interior_linear_error (ε := ε / 4) (by positivity)
  obtain ⟨C₂, hC₂, h_ext⟩ := exterior_linear_bound (ε := ε / 4) (by positivity)
  obtain ⟨C_J, hCJ, h_Jsub⟩ := J_sub_B_upper
  obtain ⟨C_W, hCW, h_W⟩ := centered_weighted_L2_sub_B_le
  refine ⟨2 * C₁ + 2 * C₂ + 56 * |Tf093.J B| + C_J * C_W + 1, by positivity,
    fun s hs f hf hfc => ?_⟩
  have hEf := espace_of_A hf
  have hEB := espace_B
  have hEh := espace_sub hEf hEB
  have hnh := nr_integrable_sub hEf.1 hEB.1 (nr_integrable_of_A hf) Tf093.nice_B.near
  have hfl_mem : MemLp (fun x : X => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  have hQ_mem : MemLp Q 2 volume := Tf093.Q_memLp
  -- Step 1: Expand J f around B
  have hexp := J_expand_around_B hf
  -- Step 2: Decompose 2 * ∫ V_B * (f - B) into interior Q*(f log f) + interior error + JB term + exterior
  have hdecomp : 2 * (∫ x : X, V_B x * (f x - B x)) =
      2 * (∫ x : X, Q x * (f x * Real.log (f x))) +
        2 * (∫ x : X, Q x * ((f x - 1) - f x * Real.log (f x))) -
        Tf093.J B * (∫ x : X, (f x - B x) ^ 2) +
        2 * (∫ x : X, (1 - B x) * V_B x * f x) := by
    have hV_split : (fun x : X => V_B x * (f x - B x)) =
        fun x => Q x * (f x * Real.log (f x)) +
          Q x * ((f x - 1) - f x * Real.log (f x)) +
          Tf093.J B * (B x * (f x - B x)) +
          (1 - B x) * V_B x * f x := by
      funext x
      by_cases hx : ‖x‖ < R
      · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
        have hVx : V_B x = Tf093.K x := V_B_eq_K hx
        have hQx : Q x = Tf093.K x - Tf093.J B := by unfold Q Tf093.Q; change B x * (Tf093.K x - Tf093.J B) = _; rw [hBx, one_mul]
        rw [hBx, hVx, hQx]; ring
      · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
        have hQx : Q x = 0 := by unfold Q Tf093.Q; change B x * _ = 0; rw [hBx, zero_mul]
        rw [hBx, hQx]; ring
    have hi1 : Integrable (fun x : X => Q x * (f x * Real.log (f x))) volume :=
      hQ_mem.integrable_mul hfl_mem
    have hi2 : Integrable (fun x : X => Q x * ((f x - 1) - f x * Real.log (f x))) volume := by
      have hsub := hQ_mem.integrable_mul (hEh.1.sub hfl_mem)
      refine hsub.congr (.of_forall fun x => ?_)
      change Q x * ((f x - B x) - f x * Real.log (f x)) = Q x * ((f x - 1) - f x * Real.log (f x))
      by_cases hx : ‖x‖ < R
      · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
        rw [hBx]
      · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
        have hQx : Q x = 0 := by unfold Q Tf093.Q; change B x * _ = 0; rw [hBx, zero_mul]
        rw [hQx, zero_mul, zero_mul]
    have hi3 : Integrable (fun x : X => Tf093.J B * (B x * (f x - B x))) volume :=
      (hEB.1.integrable_mul hEh.1).const_mul _
    have hi4 : Integrable (fun x : X => (1 - B x) * V_B x * f x) volume := by
      have hB_meas : Measurable B := by
        change Measurable Tf093.B
        rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
      have hVext_mem : MemLp (fun x : X => (1 - B x) * V_B x) 2 volume := by
        have hm_ext : AEStronglyMeasurable (fun x : X => (1 - B x) * V_B x) volume :=
          (measurable_const.sub hB_meas).aestronglyMeasurable.mul V_B_aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq hm_ext]
        refine V_B_ext_sq_integrable.congr (.of_forall fun x => ?_)
        change (1 - B x) * V_B x ^ 2 = ((1 - B x) * V_B x) ^ 2
        by_cases hx : ‖x‖ < R
        · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hx
          rw [hBx]; ring
        · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
          rw [hBx]; ring
      exact hVext_mem.integrable_mul hEf.1
    have hi12 : Integrable (fun x : X => Q x * (f x * Real.log (f x)) +
        Q x * ((f x - 1) - f x * Real.log (f x))) volume := hi1.add hi2
    have hi123 : Integrable (fun x : X => Q x * (f x * Real.log (f x)) +
        Q x * ((f x - 1) - f x * Real.log (f x)) + Tf093.J B * (B x * (f x - B x))) volume :=
      hi12.add hi3
    rw [hV_split, integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2, integral_const_mul]
    have hBsub := integral_B_mul_sub_B hf
    have hJmul : 2 * (Tf093.J B * ∫ x : X, B x * (f x - B x)) =
        -Tf093.J B * ∫ x : X, (f x - B x) ^ 2 := by
      calc
        2 * (Tf093.J B * ∫ x : X, B x * (f x - B x))
          = Tf093.J B * (2 * ∫ x : X, B x * (f x - B x)) := by ring
        _ = Tf093.J B * -(∫ x : X, (f x - B x) ^ 2) := by rw [hBsub]
        _ = -Tf093.J B * ∫ x : X, (f x - B x) ^ 2 := by ring
    linarith
  -- Step 3: Complete the square:
  -- s * (2 * ∫ Q * (f log f) - s * M f / 2) = 2 * c - (1/2) * ∫ (s f log f - 2 Q)²
  have hsq_id : s * (2 * (∫ x : X, Q x * (f x * Real.log (f x))) - s * M f / 2) =
      2 * Tf093.c - (1 / 2) * (∫ x : X, (s * f x * Real.log (f x) - 2 * Q x) ^ 2) := by
    have h1 : Integrable (fun x : X => (s * f x * Real.log (f x)) ^ 2) volume :=
      (hfl_mem.integrable_sq.const_mul (s ^ 2)).congr (.of_forall fun x => by ring)
    have h2 : Integrable (fun x : X => 4 * s * (Q x * (f x * Real.log (f x)))) volume :=
      (hQ_mem.integrable_mul hfl_mem).const_mul (4 * s)
    have h3 : Integrable (fun x : X => 4 * (Q x) ^ 2) volume :=
      Tf093.Q_sq_integrable.const_mul 4
    have hpt : (fun x : X => (s * f x * Real.log (f x) - 2 * Q x) ^ 2) =
        fun x => s ^ 2 * (f x * Real.log (f x)) ^ 2 -
          4 * s * (Q x * (f x * Real.log (f x))) + 4 * (Q x) ^ 2 := by
      funext x; ring
    have h1' : Integrable (fun x : X => s ^ 2 * (f x * Real.log (f x)) ^ 2) volume :=
      hfl_mem.integrable_sq.const_mul (s ^ 2)
    have h12' : Integrable (fun x : X => s ^ 2 * (f x * Real.log (f x)) ^ 2 -
        4 * s * (Q x * (f x * Real.log (f x)))) volume := h1'.sub h2
    rw [hpt, integral_add h12' h3, integral_sub h1' h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    change _ = 2 * Tf093.c - (1 / 2) * (s ^ 2 * M f - 4 * s * (∫ x, Q x * (f x * Real.log (f x))) +
      4 * Tf093.c)
    ring
  -- Step 4: Combine all bounds
  have h1 := (le_abs_self _).trans (h_int f hf hfc)
  have h2 := h_ext f hf hfc
  have h3 := h_Jsub (fun x => f x - B x) hEh hnh
  have h4 := h_W f hf hfc
  have h5 := centered_L2_sub_B_le hf hfc
  have hL2_nn : 0 ≤ ∫ x : X, (f x - B x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hJB_term : -Tf093.J B * (∫ x : X, (f x - B x) ^ 2) ≤ 56 * |Tf093.J B| * M f := by
    have ha : -Tf093.J B ≤ |Tf093.J B| := neg_le_abs _
    have hb : -Tf093.J B * (∫ x : X, (f x - B x) ^ 2) ≤
        |Tf093.J B| * (∫ x : X, (f x - B x) ^ 2) := mul_le_mul_of_nonneg_right ha hL2_nn
    have hc : |Tf093.J B| * (∫ x : X, (f x - B x) ^ 2) ≤ |Tf093.J B| * (56 * M f) :=
      mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    linarith
  have hMnn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hF_le : Tf093.F s f - Tf093.J B ≤
      (2 * (∫ x : X, Q x * (f x * Real.log (f x))) - s * M f / 2) -
        (H (fun x => f x - B x)).toReal / (2 * σ) +
        ε * Real.sqrt (M f) +
        (2 * C₁ + 2 * C₂ + 56 * |Tf093.J B| + C_J * C_W + 1) * M f := by
    unfold Tf093.F
    have hCJW : C_J * (∫ x : X, W x * (f x - B x) ^ 2) ≤ C_J * C_W * M f := by
      have := mul_le_mul_of_nonneg_left h4 hCJ.le; linarith
    have hrem : Tf093.J f - s * Tf093.M f / 2 - Tf093.J B =
        (2 * (∫ x : X, Q x * (f x * Real.log (f x))) - s * M f / 2) +
          2 * (∫ x : X, Q x * ((f x - 1) - f x * Real.log (f x))) -
          Tf093.J B * (∫ x : X, (f x - B x) ^ 2) +
          2 * (∫ x : X, (1 - B x) * V_B x * f x) +
          Tf093.J (fun x => f x - B x) := by
      rw [hexp, hdecomp]; ring
    rw [hrem]
    have hH_eq : -(H (fun x => f x - B x)).toReal / (2 * σ) =
        -((H (fun x => f x - B x)).toReal / (2 * σ)) := by ring
    linarith [h1, h2, h3, hCJW, hJB_term, hH_eq, Real.sqrt_nonneg (M f)]
  have hmul := mul_le_mul_of_nonneg_left hF_le hs.le
  calc
    s * (Tf093.F s f - Tf093.J B) ≤ _ := hmul
    _ = s * (2 * (∫ x : X, Q x * (f x * Real.log (f x))) - s * M f / 2) -
          s * (H (fun x => f x - B x)).toReal / (2 * σ) +
          ε * (s * Real.sqrt (M f)) +
          (2 * C₁ + 2 * C₂ + 56 * |Tf093.J B| + C_J * C_W + 1) * (s * M f) := by ring
    _ = _ := by rw [hsq_id]

/-! ## Uniform Rate, Sharp Limit, and Sequence Responses -/

lemma uniform_s_sqrt_M_bound :
    ∃ B₀ s₀ : ℝ, 0 < B₀ ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ f : X → ℝ, G s f →
      s * Real.sqrt (M f) ≤ B₀ := by
  obtain ⟨K, hK, hmaster⟩ := master_upper_bound (ε := 1) zero_lt_one
  have hlow := Tf093.sharp_lower_bound (e := Tf093.c) Tf093.c_pos
  rw [Filter.eventually_atTop] at hlow
  obtain ⟨s₁, hs₁⟩ := hlow
  let s₀ : ℝ := max (max s₁ 1) (8 * K)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 8 * K) (le_max_right _ _)
  let B₀ : ℝ := 8 + 4 * Real.sqrt (2 * Tf093.c + 4)
  refine ⟨B₀, s₀, by positivity, hs₀_pos, fun s hs f hf => ?_⟩
  have hs_pos : 0 < s := hs₀_pos.trans_le hs
  have hs_ge1 : s₁ ≤ s := ((le_max_left s₁ 1).trans (le_max_left _ _)).trans hs
  have hs_geK : 8 * K ≤ s := (le_max_right _ _).trans hs
  have hS_low : Tf093.c ≤ s * (Tf093.S s - Tf093.J B) := by
    have := hs₁ s hs_ge1; linarith
  have hFS : Tf093.F s f = Tf093.S s := F_eq_S_of_G hf
  have hm := hmaster s hs_pos f hf.1 hf.2.1
  rw [hFS] at hm
  -- Lower bound ∫ (s f log f - 2 Q)² ≥ (1/2) * s² M f - 4 c
  have hsq_low : (1 / 2) * (s ^ 2 * M f) - 4 * Tf093.c ≤
      ∫ x : X, (s * f x * Real.log (f x) - 2 * Q x) ^ 2 := by
    have hfl_mem : MemLp (fun x : X => f x * Real.log (f x)) 2 volume :=
      (memLp_two_iff_integrable_sq (hf.1.1.mul hf.1.1.log).aestronglyMeasurable).mpr
        hf.1.2.2.2.2.2.2
    have hdiff_int : Integrable (fun x : X => (s * f x * Real.log (f x) - 2 * Q x) ^ 2) volume :=
      ((hfl_mem.const_mul s).sub (Tf093.Q_memLp.const_mul 2)).integrable_sq.congr
        (.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
    have hmono : (∫ x : X, (1 / 2) * (s ^ 2 * (f x * Real.log (f x)) ^ 2) - 4 * (Q x) ^ 2) ≤
        ∫ x : X, (s * f x * Real.log (f x) - 2 * Q x) ^ 2 := by
      refine integral_mono (((hfl_mem.integrable_sq.const_mul (s ^ 2)).const_mul (1 / 2)).sub
        (Tf093.Q_sq_integrable.const_mul 4)) hdiff_int fun x => ?_
      nlinarith [sq_nonneg (s * f x * Real.log (f x) - 4 * Q x)]
    rw [integral_sub ((hfl_mem.integrable_sq.const_mul (s ^ 2)).const_mul (1 / 2))
      (Tf093.Q_sq_integrable.const_mul 4), integral_const_mul, integral_const_mul,
      integral_const_mul] at hmono
    exact hmono
  have hH_nn : 0 ≤ s * (H (fun x => f x - B x)).toReal / (2 * σ) :=
    div_nonneg (mul_nonneg hs_pos.le ENNReal.toReal_nonneg) (by linarith [Tf093.σ_pos])
  have hMnn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hK_le : K * (s * M f) ≤ (1 / 8) * (s ^ 2 * M f) := by
    have : K * s ≤ (1 / 8) * s ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hMnn
    linarith
  set u := s * Real.sqrt (M f)
  have hu2 : u ^ 2 = s ^ 2 * M f := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt hMnn]
  -- Combine: c ≤ 2c - (1/4) u² + 2c + u + (1/8) u² ⇒ (1/8) u² - u ≤ 3c ≤ 4c
  have hquad : (1 / 8) * u ^ 2 - u ≤ 4 * Tf093.c := by
    linarith [hS_low, hm, hsq_low, hH_nn, hK_le, hu2, Tf093.c_pos]
  -- (u - 4)² = u² - 8 u + 16 ≤ 32 c + 16 = 16 * (2 c + 1) ≤ 16 * (2 c + 4)
  have hcomp : (u - 4) ^ 2 ≤ (4 * Real.sqrt (2 * Tf093.c + 4)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [Tf093.c_pos])]
    linarith
  have habs : u - 4 ≤ 4 * Real.sqrt (2 * Tf093.c + 4) := by
    nlinarith [sq_nonneg (u - 4 - 4 * Real.sqrt (2 * Tf093.c + 4)),
      Real.sqrt_nonneg (2 * Tf093.c + 4)]
  dsimp [B₀]
  linarith

/-- Sharp first-order limit: s * (S s - J B) → 2 * c as s → ∞. -/
theorem tendsto_s_S_sub_JB :
    Tendsto (fun s : ℝ => s * (Tf093.S s - Tf093.J B)) atTop (nhds (2 * Tf093.c)) := by
  obtain ⟨B₀, s₀, hB₀, hs₀, hbound⟩ := uniform_s_sqrt_M_bound
  rw [Metric.tendsto_atTop]
  intro e he
  have hlow := Tf093.sharp_lower_bound (e := e / 2) (by positivity)
  rw [Filter.eventually_atTop] at hlow
  obtain ⟨s₁, hs₁⟩ := hlow
  obtain ⟨K, hK, hmaster⟩ := master_upper_bound (ε := e / (4 * B₀)) (by positivity)
  let s₂ : ℝ := max (max s₀ s₁) (4 * K * B₀ ^ 2 / e)
  refine ⟨s₂, fun s hs => ?_⟩
  have hs_ge0 : s₀ ≤ s := ((le_max_left s₀ s₁).trans (le_max_left _ _)).trans hs
  have hs_ge1 : s₁ ≤ s := ((le_max_right s₀ s₁).trans (le_max_left _ _)).trans hs
  have hs_geK : 4 * K * B₀ ^ 2 / e ≤ s := (le_max_right _ _).trans hs
  have hs_pos : 0 < s := hs₀.trans_le hs_ge0
  obtain ⟨f, hf⟩ := exists_maximizer s hs_pos
  have hFS := F_eq_S_of_G hf
  have hB_f := hbound s hs_ge0 f hf
  have hMnn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
  have hu2 : s ^ 2 * M f ≤ B₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hB_f 2
    rw [mul_pow, Real.sq_sqrt hMnn] at h1
    exact h1
  have hm := hmaster s hs_pos f hf.1 hf.2.1
  rw [hFS] at hm
  have hsq_nn : 0 ≤ ∫ x : X, (s * f x * Real.log (f x) - 2 * Q x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hH_nn : 0 ≤ s * (H (fun x => f x - B x)).toReal / (2 * σ) :=
    div_nonneg (mul_nonneg hs_pos.le ENNReal.toReal_nonneg) (by linarith [Tf093.σ_pos])
  have hterm1 : (e / (4 * B₀)) * (s * Real.sqrt (M f)) ≤ e / 4 := by
    calc
      (e / (4 * B₀)) * (s * Real.sqrt (M f)) ≤ (e / (4 * B₀)) * B₀ :=
        mul_le_mul_of_nonneg_left hB_f (by positivity)
      _ = e / 4 := by field_simp [hB₀.ne']
  have hterm2 : K * (s * M f) ≤ e / 4 := by
    have h1 : K * (s * M f) = (K / s) * (s ^ 2 * M f) := by field_simp [hs_pos.ne']
    rw [h1]
    have h2 : (K / s) * (s ^ 2 * M f) ≤ (K / s) * B₀ ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h3 : (K / s) * B₀ ^ 2 ≤ e / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
      have hmul := mul_le_mul_of_nonneg_left hs_geK (by positivity : (0 : ℝ) ≤ e / 4)
      have hsimp : (e / 4) * (4 * K * B₀ ^ 2 / e) = K * B₀ ^ 2 := by field_simp [he.ne']
      linarith
    linarith
  have hup : s * (Tf093.S s - Tf093.J B) ≤ 2 * Tf093.c + e / 2 := by linarith
  have hlo : 2 * Tf093.c - e / 2 ≤ s * (Tf093.S s - Tf093.J B) := (hs₁ s hs_ge1).le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Helper: relate (eLpNorm h 2 μW).toReal to √(∫ W * h²). -/
lemma eLpNorm_two_μW_toReal_eq {h : X → ℝ} (hm : AEStronglyMeasurable h volume)
    (hint : Integrable (fun x : X => W x * (h x) ^ 2) volume) :
    (eLpNorm h 2 μW).toReal = Real.sqrt (∫ x : X, W x * (h x) ^ 2) := by
  have hW_meas : Measurable (fun x : X => ENNReal.ofReal (W x)) :=
    (measurable_const.add (measurable_const.add measurable_norm).log).ennreal_ofReal
  have hW_nn : ∀ x : X, 0 ≤ W x := fun x => by linarith [W_ge_one x]
  have hm_μW : AEStronglyMeasurable h μW := by
    unfold μW
    exact hm.mono_ac (withDensity_absolutelyContinuous volume _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm_μW]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  congr 1
  unfold μW
  rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable]
  swap
  · exact hm.enorm.pow_const (2 : ℝ)
  have hpt : (fun x : X => ENNReal.ofReal (W x) * ‖h x‖ₑ ^ (2 : ℝ)) =
      fun x => ENNReal.ofReal (W x * (h x) ^ 2) := by
    funext x
    rw [ENNReal.ofReal_mul (hW_nn x)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [Pi.mul_apply]
  rw [hpt]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun x =>
    mul_nonneg (hW_nn x) (sq_nonneg _)) hint.aestronglyMeasurable).symm

/-- Uniform weighted L²(μW) rate: ∃ C s₀ > 0, ∀ s ≥ s₀, ∀ f, G s f → ‖f - B‖_{L²(μW)} ≤ C / s. -/
theorem uniform_weighted_L2_rate :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ f : X → ℝ, G s f →
      (eLpNorm (fun x => f x - B x) 2 μW).toReal ≤ C / s := by
  obtain ⟨B₀, s₀, hB₀, hs₀, hbound⟩ := uniform_s_sqrt_M_bound
  obtain ⟨C_W, hCW, hW⟩ := centered_weighted_L2_sub_B_le
  refine ⟨Real.sqrt C_W * B₀, s₀, by positivity, hs₀, fun s hs f hf => ?_⟩
  have hs_pos : 0 < s := hs₀.trans_le hs
  have hEf := espace_of_A hf.1
  have hEh := espace_sub hEf espace_B
  have hW_int : Integrable (fun x : X => W x * (f x - B x) ^ 2) volume := by
    refine hEh.2.congr (.of_forall fun x => ?_); unfold W Tf093.W; ring
  rw [eLpNorm_two_μW_toReal_eq hEh.1.aestronglyMeasurable hW_int]
  have h1 : Real.sqrt (∫ x : X, W x * (f x - B x) ^ 2) ≤ Real.sqrt C_W * Real.sqrt (M f) := by
    rw [← Real.sqrt_mul hCW.le]
    exact Real.sqrt_le_sqrt (hW f hf.1 hf.2.1)
  have h2 : Real.sqrt (M f) ≤ B₀ / s := by
    rw [le_div_iff₀ hs_pos, mul_comm]; exact hbound s hs f hf
  calc
    Real.sqrt (∫ x : X, W x * (f x - B x) ^ 2) ≤ Real.sqrt C_W * Real.sqrt (M f) := h1
    _ ≤ Real.sqrt C_W * (B₀ / s) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = Real.sqrt C_W * B₀ / s := by ring

/-- Sequence strong L² limit of s_j * f_j * log(f_j) → 2 * Q and s_j * H(f_j - B) → 0. -/
lemma seq_L2_and_H_limits {s : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hs : Tendsto s atTop atTop) (hG : ∀ j, 0 < s j ∧ G (s j) (f j)) :
    Tendsto (fun j => ∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2) atTop (nhds 0) ∧
    Tendsto (fun j => s j * (H (fun x => f j x - B x)).toReal) atTop (nhds 0) := by
  obtain ⟨B₀, s₀, hB₀, hs₀, hbound⟩ := uniform_s_sqrt_M_bound
  have hsum : Tendsto (fun j =>
      (1 / 2) * (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2) +
        s j * (H (fun x => f j x - B x)).toReal / (2 * σ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨K, hK, hmaster⟩ := master_upper_bound (ε := e / (4 * B₀)) (by positivity)
    have htS : Tendsto (fun j => s j * (Tf093.S (s j) - Tf093.J B)) atTop (nhds (2 * Tf093.c)) :=
      tendsto_s_S_sub_JB.comp hs
    have hev1 : ∀ᶠ j in atTop, s₀ ≤ s j := hs.eventually (Filter.Ici_mem_atTop s₀)
    have hev2 : ∀ᶠ j in atTop, 4 * K * B₀ ^ 2 / e ≤ s j :=
      hs.eventually (Filter.Ici_mem_atTop (4 * K * B₀ ^ 2 / e))
    have hev3 : ∀ᶠ j in atTop, 2 * Tf093.c - e / 4 ≤ s j * (Tf093.S (s j) - Tf093.J B) := by
      have h := (Metric.tendsto_atTop.mp htS) (e / 4) (by positivity)
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun j hj => ?_⟩
      have h1 := hN j hj
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hev := (hev1.and hev2).and hev3
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨⟨hj0, hjK⟩, hjS⟩ := hN j hj
    have hsj_pos := (hG j).1
    have hGj := (hG j).2
    have hFS := F_eq_S_of_G hGj
    have hBf := hbound (s j) hj0 (f j) hGj
    have hMnn : 0 ≤ M (f j) := integral_nonneg fun _ => sq_nonneg _
    have hu2 : (s j) ^ 2 * M (f j) ≤ B₀ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hBf 2
      rw [mul_pow, Real.sq_sqrt hMnn] at h1
      exact h1
    have hm := hmaster (s j) hsj_pos (f j) hGj.1 hGj.2.1
    rw [hFS] at hm
    have hterm1 : (e / (4 * B₀)) * (s j * Real.sqrt (M (f j))) ≤ e / 4 := by
      calc
        _ ≤ (e / (4 * B₀)) * B₀ := mul_le_mul_of_nonneg_left hBf (by positivity)
        _ = e / 4 := by field_simp [hB₀.ne']
    have hterm2 : K * (s j * M (f j)) ≤ e / 4 := by
      have h1 : K * (s j * M (f j)) = (K / s j) * ((s j) ^ 2 * M (f j)) := by
        field_simp [hsj_pos.ne']
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ K / s j)
      have h3 : (K / s j) * B₀ ^ 2 ≤ e / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hsj_pos]
        have hmul := mul_le_mul_of_nonneg_left hjK (by positivity : (0 : ℝ) ≤ e / 4)
        have hsimp : (e / 4) * (4 * K * B₀ ^ 2 / e) = K * B₀ ^ 2 := by field_simp [he.ne']
        linarith
      linarith
    have hnn1 : 0 ≤ (1 / 2) * (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2) :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
    have hnn2 : 0 ≤ s j * (H (fun x => f j x - B x)).toReal / (2 * σ) :=
      div_nonneg (mul_nonneg hsj_pos.le ENNReal.toReal_nonneg) (by linarith [Tf093.σ_pos])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg hnn1 hnn2)]
    linarith
  have h1 : Tendsto (fun j => ∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2)
      atTop (nhds 0) := by
    have hsq := squeeze_zero
      (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (integral_nonneg fun _ => sq_nonneg _))
      (fun j => le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (hG j).1.le ENNReal.toReal_nonneg) (by linarith [Tf093.σ_pos])))
      hsum
    have hmul := hsq.const_mul 2
    simpa [mul_assoc] using hmul
  have h2 : Tendsto (fun j => s j * (H (fun x => f j x - B x)).toReal) atTop (nhds 0) := by
    have hsq := squeeze_zero
      (fun j => div_nonneg (mul_nonneg (hG j).1.le ENNReal.toReal_nonneg)
        (by linarith [Tf093.σ_pos]))
      (fun j => le_add_of_nonneg_left
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (integral_nonneg fun _ => sq_nonneg _)))
      hsum
    have hmul := hsq.const_mul (2 * σ)
    rw [mul_zero] at hmul
    have hσ := Tf093.σ_pos.ne'
    refine hmul.congr' (.of_forall fun j => ?_)
    field_simp [hσ]
  exact ⟨h1, h2⟩

theorem seq_strong_log_limit {s : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hs : Tendsto s atTop atTop) (hG : ∀ j, 0 < s j ∧ G (s j) (f j)) :
    Tendsto (fun j => eLpNorm (fun x => s j * f j x * Real.log (f j x) - 2 * Q x)
      (ENNReal.ofReal 2) volume) atTop (nhds 0) := by
  have hL2 := (seq_L2_and_H_limits hs hG).1
  have hsqrt : Tendsto (fun j =>
      Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hL2
  have hofReal : Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2)))
      atTop (nhds 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
  refine hofReal.congr fun j => ?_
  have hGj := (hG j).2
  have hfl_mem : MemLp (fun x : X => f j x * Real.log (f j x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hGj.1.1.mul hGj.1.1.log).aestronglyMeasurable).mpr
      hGj.1.2.2.2.2.2.2
  have hdiff_mem : MemLp (fun x : X => s j * f j x * Real.log (f j x) - 2 * Q x) 2 volume := by
    have h1 : MemLp (fun x : X => s j * f j x * Real.log (f j x)) 2 volume :=
      (hfl_mem.const_mul (s j)).ae_eq (.of_forall fun x => by ring)
    exact h1.sub (Tf093.Q_memLp.const_mul 2)
  have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [h2eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hdiff_mem.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    hdiff_mem.integrable_sq.aestronglyMeasurable]
  rw [ENNReal.ofReal_toReal]
  · refine lintegral_congr fun x => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mp hdiff_mem.integrable_sq.hasFiniteIntegral).ne

theorem seq_M_limit {s : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hs : Tendsto s atTop atTop) (hG : ∀ j, 0 < s j ∧ G (s j) (f j)) :
    Tendsto (fun j => (s j) ^ 2 * M (f j)) atTop (nhds (4 * Tf093.c)) := by
  have hL2 := (seq_L2_and_H_limits hs hG).1
  have hsqrt : Tendsto (fun j =>
      Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hL2
  -- By triangle inequality in L²: |√(s² M f) - √(4 c)| ≤ √(∫ (s f log f - 2 Q)²) → 0
  have hnorm_t : Tendsto (fun j => Real.sqrt ((s j) ^ 2 * M (f j)))
      atTop (nhds (Real.sqrt (4 * Tf093.c))) := by
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsqrt) e he
    refine ⟨N, fun j hj => ?_⟩
    have hGj := (hG j).2
    have hfl_mem : MemLp (fun x : X => f j x * Real.log (f j x)) 2 volume :=
      (memLp_two_iff_integrable_sq (hGj.1.1.mul hGj.1.1.log).aestronglyMeasurable).mpr
        hGj.1.2.2.2.2.2.2
    let u : X → ℝ := fun x => s j * f j x * Real.log (f j x)
    let v : X → ℝ := fun x => 2 * Q x
    have hu_mem : MemLp u 2 volume :=
      (hfl_mem.const_mul (s j)).ae_eq (.of_forall fun x => by dsimp [u]; ring)
    have hv_mem : MemLp v 2 volume := Tf093.Q_memLp.const_mul 2
    have hu_sq : (∫ x : X, (u x) ^ 2) = (s j) ^ 2 * M (f j) := by
      have hpt : (fun x : X => (u x) ^ 2) = fun x => (s j) ^ 2 * (f j x * Real.log (f j x)) ^ 2 := by
        funext x; dsimp [u]; ring
      rw [hpt, integral_const_mul]; rfl
    have hv_sq : (∫ x : X, (v x) ^ 2) = 4 * Tf093.c := by
      have hpt : (fun x : X => (v x) ^ 2) = fun x => 4 * (Q x) ^ 2 := by
        funext x; dsimp [v]; ring
      rw [hpt, integral_const_mul]; rfl
    -- Reverse triangle inequality for L² norms via Cauchy-Schwarz
    have hdiff_mem : MemLp (fun x => u x - v x) 2 volume := hu_mem.sub hv_mem
    have htri1 : Real.sqrt (∫ x : X, (u x) ^ 2) ≤
        Real.sqrt (∫ x : X, (v x) ^ 2) + Real.sqrt (∫ x : X, (u x - v x) ^ 2) := by
      have h1 : (∫ x : X, (u x) ^ 2) =
          (∫ x : X, (v x) ^ 2) + 2 * (∫ x : X, v x * (u x - v x)) +
            (∫ x : X, (u x - v x) ^ 2) := by
        have hpt : (fun x : X => (u x) ^ 2) =
            fun x => (v x) ^ 2 + 2 * (v x * (u x - v x)) + (u x - v x) ^ 2 := by funext x; ring
        have ha : Integrable (fun x : X => (v x) ^ 2) volume := hv_mem.integrable_sq
        have hb : Integrable (fun x : X => 2 * (v x * (u x - v x))) volume :=
          (hv_mem.integrable_mul hdiff_mem).const_mul 2
        have hc : Integrable (fun x : X => (u x - v x) ^ 2) volume := hdiff_mem.integrable_sq
        have hab : Integrable (fun x : X => (v x) ^ 2 + 2 * (v x * (u x - v x))) volume := ha.add hb
        rw [hpt, integral_add hab hc, integral_add ha hb, integral_const_mul]
      have hcs := (abs_integral_le_integral_abs).trans
        (integral_mul_le_sqrt_mul_sqrt hv_mem hdiff_mem)
      have hle : (∫ x : X, (u x) ^ 2) ≤
          (Real.sqrt (∫ x : X, (v x) ^ 2) + Real.sqrt (∫ x : X, (u x - v x) ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        linarith [(le_abs_self _).trans hcs]
      exact (Real.sqrt_le_sqrt hle).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have htri2 : Real.sqrt (∫ x : X, (v x) ^ 2) ≤
        Real.sqrt (∫ x : X, (u x) ^ 2) + Real.sqrt (∫ x : X, (u x - v x) ^ 2) := by
      have h1 : (∫ x : X, (v x) ^ 2) =
          (∫ x : X, (u x) ^ 2) - 2 * (∫ x : X, u x * (u x - v x)) +
            (∫ x : X, (u x - v x) ^ 2) := by
        have hpt : (fun x : X => (v x) ^ 2) =
            fun x => (u x) ^ 2 - 2 * (u x * (u x - v x)) + (u x - v x) ^ 2 := by funext x; ring
        have ha : Integrable (fun x : X => (u x) ^ 2) volume := hu_mem.integrable_sq
        have hb : Integrable (fun x : X => 2 * (u x * (u x - v x))) volume :=
          (hu_mem.integrable_mul hdiff_mem).const_mul 2
        have hc : Integrable (fun x : X => (u x - v x) ^ 2) volume := hdiff_mem.integrable_sq
        have hab : Integrable (fun x : X => (u x) ^ 2 - 2 * (u x * (u x - v x))) volume := ha.sub hb
        rw [hpt, integral_add hab hc, integral_sub ha hb, integral_const_mul]
      have hcs := (abs_integral_le_integral_abs).trans
        (integral_mul_le_sqrt_mul_sqrt hu_mem hdiff_mem)
      have hle : (∫ x : X, (v x) ^ 2) ≤
          (Real.sqrt (∫ x : X, (u x) ^ 2) + Real.sqrt (∫ x : X, (u x - v x) ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        linarith [(neg_le_abs _).trans hcs]
      exact (Real.sqrt_le_sqrt hle).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hNj := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hNj
    rw [Real.dist_eq, ← hu_sq, ← hv_sq, abs_lt]
    constructor <;> linarith
  have hsq := (continuous_pow 2).continuousAt.tendsto.comp hnorm_t
  rw [Real.sq_sqrt (by linarith [Tf093.c_pos])] at hsq
  refine hsq.congr fun j => ?_
  exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

/-- Weighted weak L²(μW) convergence for bounded, compactly supported test functions. -/
lemma seq_weak_L2_bounded_compact {s : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hs : Tendsto s atTop atTop) (hG : ∀ j, 0 < s j ∧ G (s j) (f j))
    {g : X → ℝ} (hg_meas : AEStronglyMeasurable g volume) {L : ℝ} (hL : 0 < L)
    (hg_bdd : ∀ x : X, |g x| ≤ L) (hg_supp : ∀ x : X, L ≤ ‖x‖ → g x = 0) :
    Tendsto (fun j => ∫ x : X, s j * (f j x - B x) * g x ∂μW) atTop
      (nhds (∫ x : X, 2 * Q x * g x ∂μW)) := by
  have hL2_log := (seq_L2_and_H_limits hs hG).1
  have hM_lim := seq_M_limit hs hG
  have hW_meas : Measurable W := measurable_const.add (measurable_const.add measurable_norm).log
  have hW_nn : ∀ x : X, 0 ≤ W x := fun x => by linarith [W_ge_one x]
  -- Rewrite μW integrals as volume integrals with weight W
  have hW_bdd : ∀ x : X, |g x * W x| ≤ L * (1 + Real.log (2 + L)) := by
    intro x
    by_cases hx : ‖x‖ < L
    · rw [abs_mul, abs_of_nonneg (hW_nn x)]
      have hWx : W x ≤ 1 + Real.log (2 + L) := by
        unfold W Tf093.W
        have := Real.log_le_log (by linarith [norm_nonneg x]) (by linarith : 2 + ‖x‖ ≤ 2 + L)
        linarith
      exact mul_le_mul (hg_bdd x) hWx (hW_nn x) hL.le
    · rw [hg_supp x (not_lt.mp hx), zero_mul, abs_zero]
      have : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
      positivity
  let C_g : ℝ := L * (1 + Real.log (2 + L))
  have hCg_pos : 0 < C_g := by
    have : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
    positivity
  have hgW_mem : MemLp (fun x : X => g x * W x) 2 volume := by
    have hball_int : Integrable ((closedBall (0 : X) L).indicator (fun _ : X => C_g ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hm_gW : AEStronglyMeasurable (fun x : X => g x * W x) volume :=
      hg_meas.mul hW_meas.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm_gW]
    refine hball_int.mono' ((hg_meas.mul hW_meas.aestronglyMeasurable).pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : ‖x‖ ≤ L
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd x) 2
    · rw [hg_supp x (not_le.mp hx).le, zero_mul, zero_pow (by decide)]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hμW_eq : ∀ u : X → ℝ, Integrable (fun x : X => u x * W x) volume →
      (∫ x : X, u x ∂μW) = ∫ x : X, u x * W x := by
    intro u hu
    unfold μW
    rw [integral_withDensity_eq_integral_toReal_smul hW_meas.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext x
    rw [ENNReal.toReal_ofReal (hW_nn x), smul_eq_mul, mul_comm]
  have hQ_int : Integrable (fun x : X => (2 * Q x * g x) * W x) volume := by
    refine ((Tf093.Q_memLp.const_mul 2).integrable_mul hgW_mem).congr (.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]; ring
  rw [hμW_eq _ hQ_int]
  have h_rewrite : ∀ j, (∫ x : X, s j * (f j x - B x) * g x ∂μW) =
      ∫ x : X, s j * (f j x - B x) * (g x * W x) := by
    intro j
    have hGj := (hG j).2
    have hEh := espace_sub (espace_of_A hGj.1) espace_B
    have hint : Integrable (fun x : X => (s j * (f j x - B x) * g x) * W x) volume := by
      refine ((hEh.1.const_mul (s j)).integrable_mul hgW_mem).congr (.of_forall fun x => ?_)
      dsimp only [Pi.mul_apply]; ring
    rw [hμW_eq _ hint]
    congr 1; funext x; ring
  simp_rw [h_rewrite]
  -- Bound |∫ (s_j (f_j - B) - 2 Q) * (g * W)| by 3 terms that all → 0:
  -- 1. |∫ (s_j f_j log f_j - 2 Q) * (B * g * W)| ≤ ‖s_j f_j log f_j - 2 Q‖₂ * ‖g * W‖₂ → 0
  -- 2. |∫_{B_R} s_j ((f_j - 1) - f_j log f_j) * (g * W)| ≤ C_g * s_j * ∫ (f_j - B)² ≤ 56 C_g * s_j M(f_j) → 0
  -- 3. |∫_{R ≤ ‖x‖ < L} s_j f_j * (g * W)| ≤ C_g * (2 * 56 * s_j M(f_j) + (2 * √(vol B_L)) * ‖s_j f_j log f_j - 2 Q‖₂) → 0
  have hB_meas : Measurable B := by
    change Measurable Tf093.B
    rw [← Tf093.ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hball_mem : MemLp ((closedBall (0 : X) L).indicator (fun _ : X => (1 : ℝ))) 2 volume := by
    rw [memLp_two_iff_integrable_sq
      (aestronglyMeasurable_const.indicator measurableSet_closedBall)]
    have h1 : (fun x : X => ((closedBall (0 : X) L).indicator (fun _ : X => (1 : ℝ)) x) ^ 2) =
        (closedBall (0 : X) L).indicator (fun _ : X => (1 : ℝ)) := by
      funext x; by_cases hx : x ∈ closedBall (0 : X) L <;> simp [hx]
    rw [h1]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  let V_L : ℝ := Real.sqrt (∫ x : X, ((closedBall (0 : X) L).indicator (fun _ : X => (1 : ℝ)) x) ^ 2)
  let N_gW : ℝ := Real.sqrt (∫ x : X, (g x * W x) ^ 2)
  -- Since (s j)^2 * M (f j) → 4c and s j → ∞, we have s j * M (f j) = ((s j)^2 M (f j)) / s j → 0!
  have hsM_zero : Tendsto (fun j => s j * M (f j)) atTop (nhds 0) := by
    have hinv : Tendsto (fun j => (s j)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp hs
    have hmul := hM_lim.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hs.eventually (Filter.Ioi_mem_atTop 0)] with j hj
    field_simp [hj.ne']
  have hsqrt_log : Tendsto (fun j =>
      Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hL2_log
  have hdom_t : Tendsto (fun j =>
      (N_gW + 2 * C_g * V_L) *
        Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2) +
        (168 * C_g) * (s j * M (f j))) atTop (nhds 0) := by
    simpa using ((hsqrt_log.const_mul _).add (hsM_zero.const_mul _))
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdom_t) e he
  refine ⟨N, fun j hj => ?_⟩
  have hsj_pos := (hG j).1
  have hGj := (hG j).2
  have hEh := espace_sub (espace_of_A hGj.1) espace_B
  have hfl_mem : MemLp (fun x : X => f j x * Real.log (f j x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hGj.1.1.mul hGj.1.1.log).aestronglyMeasurable).mpr
      hGj.1.2.2.2.2.2.2
  have hdiff_log_mem : MemLp (fun x : X => s j * f j x * Real.log (f j x) - 2 * Q x) 2 volume :=
    ((hfl_mem.const_mul (s j)).ae_eq (.of_forall fun x => by ring)).sub (Tf093.Q_memLp.const_mul 2)
  have h1_int : Integrable (fun x : X => s j * (f j x - B x) * (g x * W x)) volume :=
    (hEh.1.const_mul (s j)).integrable_mul hgW_mem
  have h2_int : Integrable (fun x : X => 2 * Q x * (g x * W x)) volume :=
    (Tf093.Q_memLp.const_mul 2).integrable_mul hgW_mem
  have hQ_eq : (∫ x : X, 2 * Q x * g x * W x) = ∫ x : X, 2 * Q x * (g x * W x) := by
    congr 1; funext x; ring
  rw [Real.dist_eq, hQ_eq, ← integral_sub h1_int h2_int]
  -- Pointwise bound on |(s_j (f_j - B) - 2 Q) * (g * W)|
  have hdom_int : Integrable (fun x : X =>
      |(s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x)| +
        (2 * C_g) * |(s j * f j x * Real.log (f j x) - 2 * Q x) *
          (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x| +
        (3 * C_g * s j) * (f j x - B x) ^ 2) volume :=
    ((hdiff_log_mem.integrable_mul hgW_mem).abs.add
      ((hdiff_log_mem.integrable_mul hball_mem).abs.const_mul (2 * C_g))).add
      (hEh.1.integrable_sq.const_mul (3 * C_g * s j))
  have hpt : ∀ᵐ x ∂volume,
      |s j * (f j x - B x) * (g x * W x) - 2 * Q x * (g x * W x)| ≤
        |(s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x)| +
          (2 * C_g) * |(s j * f j x * Real.log (f j x) - 2 * Q x) *
            (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x| +
          (3 * C_g * s j) * (f j x - B x) ^ 2 := by
    filter_upwards [hGj.1.2.1] with x hfx
    have hfac : s j * (f j x - B x) * (g x * W x) - 2 * Q x * (g x * W x) =
        (s j * (f j x - B x) - 2 * Q x) * (g x * W x) := by ring
    rw [hfac]
    by_cases hxR : ‖x‖ < R
    · have hBx : B x = 1 := by unfold B Tf093.B; exact if_pos hxR
      have hdecomp : s j * (f j x - B x) - 2 * Q x =
          (s j * f j x * Real.log (f j x) - 2 * Q x) +
            s j * (f j x - 1 - f j x * Real.log (f j x)) := by rw [hBx]; ring
      rw [hdecomp, add_mul]
      have htri := abs_add_le
        ((s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x))
        (s j * (f j x - 1 - f j x * Real.log (f j x)) * (g x * W x))
      have hrem : |s j * (f j x - 1 - f j x * Real.log (f j x)) * (g x * W x)| ≤
          (3 * C_g * s j) * (f j x - B x) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hsj_pos, hBx]
        have h1 := abs_sub_one_sub_mul_log_le_sq_nonneg hfx
        have h2 := hW_bdd x
        have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hsj_pos.le) h2 (abs_nonneg _)
          (by positivity)
        have hsq_nn : 0 ≤ (f j x - 1) ^ 2 := sq_nonneg _
        calc
          s j * |f j x - 1 - f j x * Real.log (f j x)| * |g x * W x|
            ≤ s j * (f j x - 1) ^ 2 * C_g := h3
          _ ≤ (3 * C_g * s j) * (f j x - 1) ^ 2 := by
              have hnn : 0 ≤ C_g * s j * (f j x - 1) ^ 2 := by positivity
              linarith
      have hnn2 : 0 ≤ (2 * C_g) * |(s j * f j x * Real.log (f j x) - 2 * Q x) *
          (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x| := by positivity
      linarith
    · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hxR
      have hQx : Q x = 0 := by unfold Q Tf093.Q; change B x * _ = 0; rw [hBx, zero_mul]
      rw [hBx, hQx, sub_zero, mul_zero, sub_zero]
      by_cases hxL : ‖x‖ ≤ L
      · by_cases hfhalf : f j x ≤ 1 / 2
        · -- f j x ≤ 2 * |f j x * log (f j x)|
          have hsm := small_le_two_mul_abs_log hfx hfhalf
          rw [abs_mul, abs_mul, abs_of_pos hsj_pos, abs_of_nonneg hfx]
          have hind : (closedBall (0 : X) L).indicator (fun _ : X => (1 : ℝ)) x = 1 :=
            indicator_of_mem (mem_closedBall_zero_iff.mpr hxL) _
          rw [hind, mul_one]
          have h1 : s j * f j x * |g x * W x| ≤
              (2 * C_g) * |s j * f j x * Real.log (f j x) - 0| := by
            rw [sub_zero]
            have hEq : |s j * f j x * Real.log (f j x)| = s j * |f j x * Real.log (f j x)| := by
              rw [mul_assoc, abs_mul, abs_of_pos hsj_pos]
            rw [hEq]
            have ha : s j * f j x ≤ 2 * (s j * |f j x * Real.log (f j x)|) := by
              nlinarith [hsj_pos]
            have hb := mul_le_mul ha (hW_bdd x) (abs_nonneg _) (by positivity)
            exact hb.trans_eq (by ring)
          have hnn1 : 0 ≤ |(s j * f j x * Real.log (f j x) - 0) * (g x * W x)| := abs_nonneg _
          have hnn3 : 0 ≤ (3 * C_g * s j) * (f j x) ^ 2 := by positivity
          linarith
        · -- f j x > 1/2 ⇒ f j x ≤ 2 * (f j x)²
          have hfgt : (1 / 2 : ℝ) < f j x := not_le.mp hfhalf
          rw [abs_mul, abs_mul, abs_of_pos hsj_pos, abs_of_nonneg hfx]
          have h1 : s j * f j x * |g x * W x| ≤ (3 * C_g * s j) * (f j x) ^ 2 := by
            have ha : f j x ≤ 2 * (f j x) ^ 2 := by nlinarith
            have hb : s j * f j x * |g x * W x| ≤ (s j * (2 * (f j x) ^ 2)) * C_g :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha hsj_pos.le) (hW_bdd x) (abs_nonneg _)
                (by positivity)
            calc
              s j * f j x * |g x * W x| ≤ (s j * (2 * (f j x) ^ 2)) * C_g := hb
              _ ≤ (3 * C_g * s j) * (f j x) ^ 2 := by
                  have hnn : 0 ≤ C_g * s j * (f j x) ^ 2 := by positivity
                  linarith
          have hnn1 : 0 ≤ |(s j * f j x * Real.log (f j x) - 0) * (g x * W x)| := abs_nonneg _
          have hnn2 : 0 ≤ (2 * C_g) * |(s j * f j x * Real.log (f j x) - 0) *
              (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x| := by positivity
          linarith
      · rw [hg_supp x (not_le.mp hxL).le, zero_mul, mul_zero, abs_zero]
        positivity
  have hstep1 : |∫ x : X, (s j * (f j x - B x) * (g x * W x) - 2 * Q x * (g x * W x))| ≤
      (∫ x : X, |(s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x)|) +
        (2 * C_g) * (∫ x : X, |(s j * f j x * Real.log (f j x) - 2 * Q x) *
          (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x|) +
        (3 * C_g * s j) * (∫ x : X, (f j x - B x) ^ 2) := by
    calc
      _ ≤ ∫ x : X, |s j * (f j x - B x) * (g x * W x) - 2 * Q x * (g x * W x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : X, (|(s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x)| +
            (2 * C_g) * |(s j * f j x * Real.log (f j x) - 2 * Q x) *
              (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x| +
            (3 * C_g * s j) * (f j x - B x) ^ 2) :=
          integral_mono_ae (h1_int.sub h2_int).abs hdom_int hpt
      _ = _ := by
          have ha : Integrable (fun x : X => |(s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x)|) volume :=
            (hdiff_log_mem.integrable_mul hgW_mem).abs
          have hb : Integrable (fun x : X => (2 * C_g) * |(s j * f j x * Real.log (f j x) - 2 * Q x) *
              (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x|) volume :=
            (hdiff_log_mem.integrable_mul hball_mem).abs.const_mul (2 * C_g)
          have hc : Integrable (fun x : X => (3 * C_g * s j) * (f j x - B x) ^ 2) volume :=
            hEh.1.integrable_sq.const_mul (3 * C_g * s j)
          have hab : Integrable (fun x : X => |(s j * f j x * Real.log (f j x) - 2 * Q x) * (g x * W x)| +
              (2 * C_g) * |(s j * f j x * Real.log (f j x) - 2 * Q x) *
                (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x|) volume := ha.add hb
          rw [integral_add hab hc, integral_add ha hb, integral_const_mul, integral_const_mul]
  have hCS1 := integral_mul_le_sqrt_mul_sqrt hdiff_log_mem hgW_mem
  have hCS2 := integral_mul_le_sqrt_mul_sqrt hdiff_log_mem hball_mem
  have hL2f := centered_L2_sub_B_le hGj.1 hGj.2.1
  have hNj := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have h1 : 0 ≤ (N_gW + 2 * C_g * V_L) *
        Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2) := by
      have : 0 ≤ N_gW := Real.sqrt_nonneg _
      have : 0 ≤ V_L := Real.sqrt_nonneg _
      positivity
    have h2 : 0 ≤ (168 * C_g) * (s j * M (f j)) := by
      have : 0 ≤ M (f j) := integral_nonneg fun _ => sq_nonneg _
      positivity
    linarith)] at hNj
  have h3 : (3 * C_g * s j) * (∫ x : X, (f j x - B x) ^ 2) ≤ (168 * C_g) * (s j * M (f j)) := by
    have := mul_le_mul_of_nonneg_left hL2f (by positivity : (0 : ℝ) ≤ 3 * C_g * s j)
    linarith
  have h2 : (2 * C_g) * (∫ x : X, |(s j * f j x * Real.log (f j x) - 2 * Q x) *
      (closedBall (0 : X) L).indicator (fun _ => (1 : ℝ)) x|) ≤
      (2 * C_g * V_L) * Real.sqrt (∫ x : X, (s j * f j x * Real.log (f j x) - 2 * Q x) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hCS2 (by positivity : (0 : ℝ) ≤ 2 * C_g)
    linarith
  linarith

/-- Full weighted weak L²(μW) convergence for any g ∈ L²(μW). -/
theorem seq_weak_L2_limit {s : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hs : Tendsto s atTop atTop) (hG : ∀ j, 0 < s j ∧ G (s j) (f j))
    {g : X → ℝ} (hg : MemLp g 2 μW) :
    Tendsto (fun j => ∫ x : X, s j * (f j x - B x) * g x ∂μW) atTop
      (nhds (∫ x : X, 2 * Q x * g x ∂μW)) := by
  obtain ⟨C, s₀, hC, hs₀, hrate⟩ := uniform_weighted_L2_rate
  have hW_meas : Measurable W := measurable_const.add (measurable_const.add measurable_norm).log
  have hW_nn : ∀ x : X, 0 ≤ W x := fun x => by linarith [W_ge_one x]
  have hW_pos : ∀ x : X, 0 < W x := fun x => by linarith [W_ge_one x]
  -- Extract volume AEStronglyMeasurable and ∫ W * g² < ∞ from MemLp g 2 μW
  have hg_vol_meas : AEStronglyMeasurable g volume := by
    have hac : volume ≪ μW := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hμ => ?_
      unfold μW at hμ
      rw [withDensity_apply _ hs, lintegral_eq_zero_iff hW_meas.ennreal_ofReal] at hμ
      have hae : ∀ᵐ x ∂(volume.restrict s), False := by
        filter_upwards [hμ] with x hx
        exact (ENNReal.ofReal_pos.mpr (hW_pos x)).ne' hx
      rw [ae_iff] at hae
      simpa using hae
    exact hg.aestronglyMeasurable.mono_ac hac
  have hg_W_int : Integrable (fun x : X => W x * (g x) ^ 2) volume := by
    have hsq : Integrable (fun x : X => (g x) ^ 2) μW := hg.integrable_sq
    unfold μW at hsq
    rw [integrable_withDensity_iff_integrable_smul₀' hW_meas.ennreal_ofReal.aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hsq
    refine hsq.congr (.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hW_nn x), smul_eq_mul]
  -- Q ∈ L²(μW)
  have hQ_W_int : Integrable (fun x : X => W x * (2 * Q x) ^ 2) volume := by
    have hdom : Integrable (fun x : X => (4 * (1 + Real.log (2 + R))) * (Q x) ^ 2) volume :=
      Tf093.Q_sq_integrable.const_mul _
    refine hdom.mono' (hW_meas.aestronglyMeasurable.mul
      ((Tf093.Q_memLp.const_mul 2).aestronglyMeasurable.pow 2)) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn x) (sq_nonneg _))]
    by_cases hx : ‖x‖ < R
    · have hWx : W x ≤ 1 + Real.log (2 + R) := by
        unfold W Tf093.W
        have := Real.log_le_log (by linarith [norm_nonneg x]) (by linarith : 2 + ‖x‖ ≤ 2 + R)
        linarith
      nlinarith [sq_nonneg (Q x)]
    · have hBx : B x = 0 := by unfold B Tf093.B; exact if_neg hx
      have hQx : Q x = 0 := by unfold Q Tf093.Q; change B x * _ = 0; rw [hBx, zero_mul]
      rw [hQx]; simp
  let C_Q : ℝ := Real.sqrt (∫ x : X, W x * (2 * Q x) ^ 2)
  -- Truncations g_L(x) = if ‖x‖ < L ∧ |g x| ≤ L then g x else 0 satisfy ∫ W * (g - g_L)² → 0 as L → ∞
  let trunc : ℝ → X → ℝ := fun L x => if ‖x‖ < L ∧ |g x| ≤ L then g x else 0
  have htrunc_t : Tendsto (fun L : ℝ => ∫ x : X, W x * (g x - trunc L x) ^ 2) atTop (nhds 0) := by
    have h0 : nhds (0 : ℝ) = nhds (∫ _x : X, (0 : ℝ)) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => W x * (g x) ^ 2) ?_ ?_
      hg_W_int ?_
    · refine .of_forall fun L => ?_
      let g' := hg_vol_meas.mk g
      have hg'_meas : Measurable g' := hg_vol_meas.stronglyMeasurable_mk.measurable
      have hset : MeasurableSet {x : X | ‖x‖ < L ∧ |g' x| ≤ L} :=
        (measurableSet_lt measurable_norm measurable_const).inter
          (measurableSet_le hg'_meas.abs measurable_const)
      have htm : AEStronglyMeasurable (trunc L) volume := by
        have hm' : AEStronglyMeasurable ({x : X | ‖x‖ < L ∧ |g' x| ≤ L}.indicator g') volume :=
          hg'_meas.aestronglyMeasurable.indicator hset
        refine hm'.congr ?_
        filter_upwards [hg_vol_meas.ae_eq_mk] with x hx
        dsimp [trunc, g']; simp [Set.indicator, hx]
      exact hW_meas.aestronglyMeasurable.mul ((hg_vol_meas.sub htm).pow 2)
    · refine .of_forall fun L => .of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn x) (sq_nonneg _))]
      dsimp [trunc]; split_ifs
      · simp [mul_nonneg (hW_nn x) (sq_nonneg (g x))]
      · simp
    · refine .of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.Ioi_mem_atTop (max ‖x‖ |g x|)] with L hL
      have h1 : ‖x‖ < L := lt_of_le_of_lt (le_max_left _ _) hL
      have h2 : |g x| ≤ L := (lt_of_le_of_lt (le_max_right _ _) hL).le
      dsimp [trunc]; rw [if_pos ⟨h1, h2⟩, sub_self, zero_pow (by decide), mul_zero]
  rw [Metric.tendsto_atTop]
  intro e he
  let M_tot : ℝ := C + C_Q + 1
  have hMtot_pos : 0 < M_tot := by
    have : 0 ≤ C_Q := Real.sqrt_nonneg _
    positivity
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp htrunc_t) ((e / (3 * M_tot)) ^ 2) (by positivity)
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_L : Real.sqrt (∫ x : X, W x * (g x - trunc L x) ^ 2) ≤ e / (3 * M_tot) := by
    have h1 := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x =>
      mul_nonneg (hW_nn x) (sq_nonneg _))] at h1
    exact (Real.sqrt_le_sqrt h1.le).trans_eq (Real.sqrt_sq (by positivity))
  -- Apply bounded compactly supported lemma to g_L = trunc L
  have hgL_meas : AEStronglyMeasurable (trunc L) volume := by
    let g' := hg_vol_meas.mk g
    have hg'_meas : Measurable g' := hg_vol_meas.stronglyMeasurable_mk.measurable
    have hsetL : MeasurableSet {x : X | ‖x‖ < L ∧ |g' x| ≤ L} :=
      (measurableSet_lt measurable_norm measurable_const).inter
        (measurableSet_le hg'_meas.abs measurable_const)
    have hm' : AEStronglyMeasurable ({x : X | ‖x‖ < L ∧ |g' x| ≤ L}.indicator g') volume :=
      hg'_meas.aestronglyMeasurable.indicator hsetL
    refine hm'.congr ?_
    filter_upwards [hg_vol_meas.ae_eq_mk] with x hx
    dsimp [trunc, g']; simp [Set.indicator, hx]
  have hgL_bdd : ∀ x : X, |trunc L x| ≤ L := by
    intro x; dsimp [trunc]; split_ifs with h
    · exact h.2
    · rw [abs_zero]; exact hL_pos.le
  have hgL_supp : ∀ x : X, L ≤ ‖x‖ → trunc L x = 0 := by
    intro x hx; dsimp [trunc]; exact if_neg (fun h => not_lt.mpr hx h.1)
  have ht_trunc := seq_weak_L2_bounded_compact hs hG hgL_meas hL_pos hgL_bdd hgL_supp
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht_trunc) (e / 3) (by positivity)
  have hev0 := hs.eventually (Filter.Ici_mem_atTop s₀)
  rw [Filter.eventually_atTop] at hev0
  obtain ⟨N₂, hN₂⟩ := hev0
  refine ⟨max N₁ N₂, fun j hj => ?_⟩
  have hj1 : N₁ ≤ j := (le_max_left _ _).trans hj
  have hj2 : N₂ ≤ j := (le_max_right _ _).trans hj
  have hsj_ge : s₀ ≤ s j := hN₂ j hj2
  have hsj_pos := (hG j).1
  have hGj := (hG j).2
  have hEh := espace_sub (espace_of_A hGj.1) espace_B
  have hW_h_int : Integrable (fun x : X => W x * (f j x - B x) ^ 2) volume := by
    refine hEh.2.congr (.of_forall fun x => ?_); unfold W Tf093.W; ring
  have hrate_j := hrate (s j) hsj_ge (f j) hGj
  rw [eLpNorm_two_μW_toReal_eq hEh.1.aestronglyMeasurable hW_h_int, le_div_iff₀ hsj_pos] at hrate_j
  -- Cauchy-Schwarz in L²(μW) for u * (g - g_L)
  have hμW_cs : ∀ u : X → ℝ, AEStronglyMeasurable u volume →
      Integrable (fun x : X => W x * (u x) ^ 2) volume →
      |∫ x : X, u x * g x ∂μW - ∫ x : X, u x * trunc L x ∂μW| ≤
        Real.sqrt (∫ x : X, W x * (u x) ^ 2) *
          Real.sqrt (∫ x : X, W x * (g x - trunc L x) ^ 2) := by
    intro u hu_m hu_W
    have hsqrtW_m : Measurable (fun x : X => Real.sqrt (W x)) := hW_meas.sqrt
    have hu_mem : MemLp (fun x : X => Real.sqrt (W x) * u x) 2 volume := by
      have hm : AEStronglyMeasurable (fun x : X => Real.sqrt (W x) * u x) volume :=
        hsqrtW_m.aestronglyMeasurable.mul hu_m
      rw [memLp_two_iff_integrable_sq hm]
      refine hu_W.congr (.of_forall fun x => ?_)
      dsimp only; rw [mul_pow, Real.sq_sqrt (hW_nn x)]
    have hdiff_W : Integrable (fun x : X => W x * (g x - trunc L x) ^ 2) volume := by
      refine hg_W_int.mono' (hW_meas.aestronglyMeasurable.mul ((hg_vol_meas.sub hgL_meas).pow 2))
        (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn x) (sq_nonneg _))]
      dsimp [trunc]; split_ifs
      · simp [mul_nonneg (hW_nn x) (sq_nonneg (g x))]
      · simp
    have hgd_mem : MemLp (fun x : X => Real.sqrt (W x) * (g x - trunc L x)) 2 volume := by
      have hm : AEStronglyMeasurable (fun x : X => Real.sqrt (W x) * (g x - trunc L x)) volume :=
        hsqrtW_m.aestronglyMeasurable.mul (hg_vol_meas.sub hgL_meas)
      rw [memLp_two_iff_integrable_sq hm]
      refine hdiff_W.congr (.of_forall fun x => ?_)
      dsimp only; rw [mul_pow, Real.sq_sqrt (hW_nn x)]
    have hg_mem : MemLp (fun x : X => Real.sqrt (W x) * g x) 2 volume := by
      have hm : AEStronglyMeasurable (fun x : X => Real.sqrt (W x) * g x) volume :=
        hsqrtW_m.aestronglyMeasurable.mul hg_vol_meas
      rw [memLp_two_iff_integrable_sq hm]
      refine hg_W_int.congr (.of_forall fun x => ?_)
      dsimp only; rw [mul_pow, Real.sq_sqrt (hW_nn x)]
    have hgL_mem : MemLp (fun x : X => Real.sqrt (W x) * trunc L x) 2 volume := by
      refine hg_mem.mono (hsqrtW_m.aestronglyMeasurable.mul hgL_meas) (.of_forall fun x => ?_)
      dsimp [trunc]; split_ifs
      · exact le_rfl
      · simp; positivity
    have hμ_rw : ∀ v : X → ℝ, MemLp (fun x : X => Real.sqrt (W x) * v x) 2 volume →
        (∫ x : X, u x * v x ∂μW) = ∫ x : X, (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * v x) := by
      intro v hv_mem
      unfold μW
      rw [integral_withDensity_eq_integral_toReal_smul hW_meas.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x
      rw [ENNReal.toReal_ofReal (hW_nn x), smul_eq_mul]
      calc
        W x * (u x * v x) = (Real.sqrt (W x) * Real.sqrt (W x)) * (u x * v x) := by
          rw [Real.mul_self_sqrt (hW_nn x)]
        _ = (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * v x) := by ring
    have hint_g : Integrable (fun x : X => (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * g x)) volume :=
      hu_mem.integrable_mul hg_mem
    have hint_gL : Integrable (fun x : X => (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * trunc L x)) volume :=
      hu_mem.integrable_mul hgL_mem
    rw [hμ_rw g hg_mem, hμ_rw (trunc L) hgL_mem, ← integral_sub hint_g hint_gL]
    have hpt : (fun x : X => (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * g x) -
        (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * trunc L x)) =
        fun x => (Real.sqrt (W x) * u x) * (Real.sqrt (W x) * (g x - trunc L x)) := by
      funext x; ring
    rw [hpt]
    have hcs := (abs_integral_le_integral_abs).trans (integral_mul_le_sqrt_mul_sqrt hu_mem hgd_mem)
    have heq1 : (∫ x : X, (Real.sqrt (W x) * u x) ^ 2) = ∫ x : X, W x * (u x) ^ 2 := by
      congr 1; funext x; rw [mul_pow, Real.sq_sqrt (hW_nn x)]
    have heq2 : (∫ x : X, (Real.sqrt (W x) * (g x - trunc L x)) ^ 2) =
        ∫ x : X, W x * (g x - trunc L x) ^ 2 := by
      congr 1; funext x; rw [mul_pow, Real.sq_sqrt (hW_nn x)]
    rw [heq1, heq2] at hcs
    exact hcs
  have hCS_f := hμW_cs (fun x => s j * (f j x - B x))
    (hEh.1.aestronglyMeasurable.const_mul (s j))
    ((hW_h_int.const_mul ((s j) ^ 2)).congr (.of_forall fun x => by ring))
  have hCS_Q := hμW_cs (fun x => 2 * Q x) (Tf093.Q_memLp.const_mul 2).aestronglyMeasurable hQ_W_int
  have hsqrt_sf : Real.sqrt (∫ x : X, W x * (s j * (f j x - B x)) ^ 2) ≤ C := by
    have heq : (∫ x : X, W x * (s j * (f j x - B x)) ^ 2) =
        (s j) ^ 2 * (∫ x : X, W x * (f j x - B x) ^ 2) := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsj_pos.le]
    linarith
  have herr1 : |∫ x : X, s j * (f j x - B x) * g x ∂μW -
      ∫ x : X, s j * (f j x - B x) * trunc L x ∂μW| ≤ e / 3 := by
    have h1 := mul_le_mul hsqrt_sf htail_L (Real.sqrt_nonneg _) hC.le
    have h2 : C * (e / (3 * M_tot)) ≤ e / 3 := by
      have hCM : C ≤ M_tot := by dsimp [M_tot]; linarith [Real.sqrt_nonneg (∫ x, W x * (2 * Q x) ^ 2)]
      calc
        C * (e / (3 * M_tot)) ≤ M_tot * (e / (3 * M_tot)) :=
          mul_le_mul_of_nonneg_right hCM (by positivity)
        _ = e / 3 := by field_simp [hMtot_pos.ne']
    linarith
  have herr2 : |∫ x : X, 2 * Q x * g x ∂μW - ∫ x : X, 2 * Q x * trunc L x ∂μW| ≤ e / 3 := by
    have h1 := mul_le_mul_of_nonneg_left htail_L (Real.sqrt_nonneg (∫ x : X, W x * (2 * Q x) ^ 2))
    have h2 : C_Q * (e / (3 * M_tot)) ≤ e / 3 := by
      have hCM : C_Q ≤ M_tot := by dsimp [M_tot]; linarith
      calc
        C_Q * (e / (3 * M_tot)) ≤ M_tot * (e / (3 * M_tot)) :=
          mul_le_mul_of_nonneg_right hCM (by positivity)
        _ = e / 3 := by field_simp [hMtot_pos.ne']
    linarith
  have herr3 : |∫ x : X, s j * (f j x - B x) * trunc L x ∂μW -
      ∫ x : X, 2 * Q x * trunc L x ∂μW| < e / 3 := by
    simpa [Real.dist_eq] using hN₁ j hj1
  rw [Real.dist_eq]
  have htri : |∫ x : X, s j * (f j x - B x) * g x ∂μW - ∫ x : X, 2 * Q x * g x ∂μW| ≤
      |∫ x : X, s j * (f j x - B x) * g x ∂μW - ∫ x : X, s j * (f j x - B x) * trunc L x ∂μW| +
      |∫ x : X, s j * (f j x - B x) * trunc L x ∂μW - ∫ x : X, 2 * Q x * trunc L x ∂μW| +
      |∫ x : X, 2 * Q x * g x ∂μW - ∫ x : X, 2 * Q x * trunc L x ∂μW| := by
    have := abs_add_le
      ((∫ x, s j * (f j x - B x) * g x ∂μW - ∫ x, s j * (f j x - B x) * trunc L x ∂μW) +
        (∫ x, s j * (f j x - B x) * trunc L x ∂μW - ∫ x, 2 * Q x * trunc L x ∂μW))
      (-(∫ x, 2 * Q x * g x ∂μW - ∫ x, 2 * Q x * trunc L x ∂μW))
    have h2 := abs_add_le
      (∫ x, s j * (f j x - B x) * g x ∂μW - ∫ x, s j * (f j x - B x) * trunc L x ∂μW)
      (∫ x, s j * (f j x - B x) * trunc L x ∂μW - ∫ x, 2 * Q x * trunc L x ∂μW)
    rw [abs_neg] at this
    have heq : (∫ x, s j * (f j x - B x) * g x ∂μW - ∫ x, s j * (f j x - B x) * trunc L x ∂μW) +
        (∫ x, s j * (f j x - B x) * trunc L x ∂μW - ∫ x, 2 * Q x * trunc L x ∂μW) +
        -(∫ x, 2 * Q x * g x ∂μW - ∫ x, 2 * Q x * trunc L x ∂μW) =
        ∫ x, s j * (f j x - B x) * g x ∂μW - ∫ x, 2 * Q x * g x ∂μW := by ring
    rw [heq] at this
    linarith
  linarith

end Tf095
