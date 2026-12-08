import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1

namespace KCDevAdd

open Complex Real MeasureTheory Set Filter
open scoped Topology Interval

noncomputable section

private lemma b2_quinticStep_bounds (s : ℝ) : 0 ≤ quinticStep s ∧ quinticStep s ≤ 1 := by
  unfold quinticStep
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    have h0 : 0 ≤ s := h1.le
    have h1s : 0 ≤ 1 - s := by linarith
    constructor
    · have : 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 = s ^ 3 * (6 * (1 - s) ^ 2 + 3 * (1 - s) + 1) := by ring
      rw [this]
      positivity
    · have : 1 - (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) =
          (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) := by ring
      have hnn : 0 ≤ (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) := by positivity
      linarith

private def b2_quinticDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if 1 ≤ s then 0
  else 30 * s ^ 2 * (1 - s) ^ 2

private def b2_quinticDeriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if 1 ≤ s then 0
  else 60 * s * (1 - s) * (1 - 2 * s)

private lemma b2_quinticStep_of_nonpos {s : ℝ} (h : s ≤ 0) : quinticStep s = 0 := by
  unfold quinticStep; split_ifs; rfl

private lemma b2_quinticStep_of_one_le {s : ℝ} (h : 1 ≤ s) : quinticStep s = 1 := by
  unfold quinticStep; split_ifs <;> first | rfl | linarith

private lemma b2_quinticDeriv_of_nonpos {s : ℝ} (h : s ≤ 0) : b2_quinticDeriv s = 0 := by
  unfold b2_quinticDeriv; split_ifs; rfl

private lemma b2_quinticDeriv_of_one_le {s : ℝ} (h : 1 ≤ s) : b2_quinticDeriv s = 0 := by
  unfold b2_quinticDeriv; split_ifs <;> rfl

private lemma b2_quinticDeriv2_of_one_le {s : ℝ} (h : 1 ≤ s) : b2_quinticDeriv2 s = 0 := by
  unfold b2_quinticDeriv2; split_ifs <;> rfl

private lemma b2_quinticStep_hasDerivAt (s : ℝ) : HasDerivAt quinticStep (b2_quinticDeriv s) s := by
  by_cases hneg : s < 0
  · have hev : quinticStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hneg] with x hx
      simp [quinticStep, hx.le]
    have hd : b2_quinticDeriv s = 0 := by simp [b2_quinticDeriv, hneg.le]
    rw [hd]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  by_cases hgt1 : 1 < s
  · have hev : quinticStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hgt1] with x hx
      have hx0 : ¬ x ≤ 0 := by linarith
      simp [quinticStep, hx0, hx.le]
    have hd : b2_quinticDeriv s = 0 := by
      have h0 : ¬ s ≤ 0 := by linarith
      simp [b2_quinticDeriv, h0, hgt1.le]
    rw [hd]
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  by_cases hmid : 0 < s ∧ s < 1
  · have hev : quinticStep =ᶠ[𝓝 s] fun x => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 := by
      filter_upwards [(lt_mem_nhds hmid.1).and (gt_mem_nhds hmid.2)] with x hx
      have h1 : ¬ x ≤ 0 := not_le.mpr hx.1
      have h2 : ¬ 1 ≤ x := not_le.mpr hx.2
      simp [quinticStep, h1, h2]
    have hd : b2_quinticDeriv s = 30 * s ^ 2 * (1 - s) ^ 2 := by
      have h1 : ¬ s ≤ 0 := not_le.mpr hmid.1
      have h2 : ¬ 1 ≤ s := not_le.mpr hmid.2
      simp [b2_quinticDeriv, h1, h2]
    rw [hd]
    have hpoly : HasDerivAt (fun x : ℝ => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
        (30 * s ^ 2 * (1 - s) ^ 2) s := by
      have h3 := (hasDerivAt_pow 3 s).const_mul 10
      have h4 := (hasDerivAt_pow 4 s).const_mul 15
      have h5 := (hasDerivAt_pow 5 s).const_mul 6
      convert (h3.sub h4).add h5 using 1
      ring
    exact hpoly.congr_of_eventuallyEq hev
  · have hcase : s = 0 ∨ s = 1 := by
      push Not at hneg hgt1 hmid
      rcases eq_or_lt_of_le hneg with rfl | hpos
      · left; rfl
      · right; linarith [hmid hpos]
    rcases hcase with rfl | rfl
    · have hd : b2_quinticDeriv 0 = 0 := by simp [b2_quinticDeriv]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ => 31 * t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h : ContinuousAt (fun t : ℝ => 31 * t ^ 2) 0 := by fun_prop
        simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      refine squeeze_zero_norm' (a := fun t => 31 * t ^ 2) ?_ hlim
      filter_upwards [(nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num))),
        self_mem_nhdsWithin] with t ht hne
      have ht_lt1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hq0 : quinticStep 0 = 0 := by simp [quinticStep]
      rw [zero_add, hq0, sub_zero, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
      unfold quinticStep
      split_ifs with hle1 hge1
      · simp; positivity
      · exfalso; linarith [(abs_lt.mp ht_lt1).2]
      · push Not at hle1 hge1
        have h1 : |10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5| ≤ 31 * |t| ^ 3 := by
          have ht0 : 0 ≤ t := hle1.le
          rw [abs_of_nonneg ht0]
          have htri : |10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5| ≤
              |10 * t ^ 3| + |15 * t ^ 4| + |6 * t ^ 5| := by
            have h := abs_add_le (10 * t ^ 3 - 15 * t ^ 4) (6 * t ^ 5)
            have h' := abs_sub (10 * t ^ 3) (15 * t ^ 4)
            linarith
          have ha3 : |10 * t ^ 3| = 10 * t ^ 3 := abs_of_nonneg (by positivity)
          have ha4 : |15 * t ^ 4| = 15 * t ^ 4 := abs_of_nonneg (by positivity)
          have ha5 : |6 * t ^ 5| = 6 * t ^ 5 := abs_of_nonneg (by positivity)
          rw [ha3, ha4, ha5] at htri
          have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
          have ht4 : t ^ 4 ≤ t ^ 3 := by
            have : t ^ 3 - t ^ 4 = t ^ 3 * (1 - t) := by ring
            nlinarith
          have ht5 : t ^ 5 ≤ t ^ 3 := by
            have : t ^ 3 - t ^ 5 = t ^ 3 * (1 - t) * (1 + t) := by ring
            have h1' : 0 ≤ t ^ 3 * (1 - t) := by nlinarith
            nlinarith
          linarith
        have h2 : |t| * (31 * t ^ 2) = 31 * |t| ^ 3 := by rw [← sq_abs]; ring
        linarith
    · have hd : b2_quinticDeriv 1 = 0 := by simp [b2_quinticDeriv]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ => 31 * t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h : ContinuousAt (fun t : ℝ => 31 * t ^ 2) 0 := by fun_prop
        simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      refine squeeze_zero_norm' (a := fun t => 31 * t ^ 2) ?_ hlim
      filter_upwards [(nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num))),
        self_mem_nhdsWithin] with t ht hne
      have ht_lt1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hq1 : quinticStep 1 = 1 := by simp [quinticStep]
      rw [hq1, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
      unfold quinticStep
      split_ifs with hle0 hge1
      · exfalso; linarith [(abs_lt.mp ht_lt1).1]
      · simp; positivity
      · push Not at hle0 hge1
        have hpoly : 10 * (1 + t) ^ 3 - 15 * (1 + t) ^ 4 + 6 * (1 + t) ^ 5 - 1 =
            t ^ 3 * (10 + 15 * t + 6 * t ^ 2) := by ring
        rw [hpoly, abs_mul, abs_pow]
        have hfac : |10 + 15 * t + 6 * t ^ 2| ≤ 31 := by
          have h1 := abs_add_le (10 + 15 * t) (6 * t ^ 2)
          have h2 := abs_add_le (10 : ℝ) (15 * t)
          have h3 : |15 * t| ≤ 15 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15)]; linarith
          have h4 : |6 * t ^ 2| ≤ 6 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
            have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
            linarith
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h2
          linarith
        have h2 : |t| * (31 * t ^ 2) = 31 * |t| ^ 3 := by rw [← sq_abs]; ring
        rw [h2]
        nlinarith [pow_nonneg (abs_nonneg t) 3]

private lemma b2_quinticDeriv_hasDerivAt (s : ℝ) :
    HasDerivAt b2_quinticDeriv (b2_quinticDeriv2 s) s := by
  by_cases hneg : s < 0
  · have hev : b2_quinticDeriv =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hneg] with x hx
      simp [b2_quinticDeriv, hx.le]
    have hd : b2_quinticDeriv2 s = 0 := by simp [b2_quinticDeriv2, hneg.le]
    rw [hd]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  by_cases hgt1 : 1 < s
  · have hev : b2_quinticDeriv =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hgt1] with x hx
      have hx0 : ¬ x ≤ 0 := by linarith
      simp [b2_quinticDeriv, hx0, hx.le]
    have hd : b2_quinticDeriv2 s = 0 := by
      have h0 : ¬ s ≤ 0 := by linarith
      simp [b2_quinticDeriv2, h0, hgt1.le]
    rw [hd]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  by_cases hmid : 0 < s ∧ s < 1
  · have hev : b2_quinticDeriv =ᶠ[𝓝 s] fun x => 30 * x ^ 2 * (1 - x) ^ 2 := by
      filter_upwards [(lt_mem_nhds hmid.1).and (gt_mem_nhds hmid.2)] with x hx
      have h1 : ¬ x ≤ 0 := not_le.mpr hx.1
      have h2 : ¬ 1 ≤ x := not_le.mpr hx.2
      simp [b2_quinticDeriv, h1, h2]
    have hd : b2_quinticDeriv2 s = 60 * s * (1 - s) * (1 - 2 * s) := by
      have h1 : ¬ s ≤ 0 := not_le.mpr hmid.1
      have h2 : ¬ 1 ≤ s := not_le.mpr hmid.2
      simp [b2_quinticDeriv2, h1, h2]
    rw [hd]
    have hpoly : HasDerivAt (fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2)
        (60 * s * (1 - s) * (1 - 2 * s)) s := by
      have h1 : HasDerivAt (fun x : ℝ => 30 * x ^ 2) (60 * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul 30 using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - s)) s := by
        have h2a := ((hasDerivAt_id' s).const_sub 1).pow 2
        have hfun : (fun x : ℝ => (1 - x) ^ 2) = (fun x : ℝ => 1 - x) ^ 2 := by
          ext x; simp
        rw [hfun]
        convert h2a using 1; simp
      have hmul := h1.mul h2
      have hfun : (fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2) =
          (fun x : ℝ => 30 * x ^ 2) * (fun x : ℝ => (1 - x) ^ 2) := by
        ext x; simp
      rw [hfun]
      convert hmul using 1; ring
    exact hpoly.congr_of_eventuallyEq hev
  · have hcase : s = 0 ∨ s = 1 := by
      push Not at hneg hgt1 hmid
      rcases eq_or_lt_of_le hneg with rfl | hpos
      · left; rfl
      · right; linarith [hmid hpos]
    rcases hcase with rfl | rfl
    · have hd : b2_quinticDeriv2 0 = 0 := by simp [b2_quinticDeriv2]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ => 30 * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h : ContinuousAt (fun t : ℝ => 30 * |t|) 0 := by fun_prop
        simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      refine squeeze_zero_norm' (a := fun t => 30 * |t|) ?_ hlim
      filter_upwards [(nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num))),
        self_mem_nhdsWithin] with t ht hne
      have ht_lt1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hq0 : b2_quinticDeriv 0 = 0 := by simp [b2_quinticDeriv]
      rw [zero_add, hq0, sub_zero, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
      unfold b2_quinticDeriv
      split_ifs with hle1 hge1
      · simp; positivity
      · exfalso; linarith [(abs_lt.mp ht_lt1).2]
      · push Not at hle1 hge1
        rw [abs_of_nonneg (by positivity : 0 ≤ 30 * t ^ 2 * (1 - t) ^ 2)]
        have h1 : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have h2 : |t| * (30 * |t|) = 30 * t ^ 2 := by rw [← sq_abs]; ring
        nlinarith [sq_nonneg t]
    · have hd : b2_quinticDeriv2 1 = 0 := by simp [b2_quinticDeriv2]
      rw [hd, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ => 30 * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h : ContinuousAt (fun t : ℝ => 30 * |t|) 0 := by fun_prop
        simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      refine squeeze_zero_norm' (a := fun t => 30 * |t|) ?_ hlim
      filter_upwards [(nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num))),
        self_mem_nhdsWithin] with t ht hne
      have ht_lt1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hq1 : b2_quinticDeriv 1 = 0 := by simp [b2_quinticDeriv]
      rw [hq1, sub_zero, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
      unfold b2_quinticDeriv
      split_ifs with hle0 hge1
      · exfalso; linarith [(abs_lt.mp ht_lt1).1]
      · simp; positivity
      · push Not at hle0 hge1
        have h1 : 30 * (1 + t) ^ 2 * (1 - (1 + t)) ^ 2 = 30 * t ^ 2 * (1 + t) ^ 2 := by ring
        rw [h1, abs_of_nonneg (by positivity)]
        have h1t : (1 + t) ^ 2 ≤ 1 := by nlinarith
        have h2 : |t| * (30 * |t|) = 30 * t ^ 2 := by rw [← sq_abs]; ring
        nlinarith [sq_nonneg t]

private lemma b2_quinticDeriv2_continuous : Continuous b2_quinticDeriv2 := by
  have h1 : b2_quinticDeriv2 = fun s =>
      60 * max 0 (min 1 s) * (1 - max 0 (min 1 s)) * (1 - 2 * max 0 (min 1 s)) := by
    funext s
    unfold b2_quinticDeriv2
    split_ifs with hle0 hge1
    · have : min 1 s = s := min_eq_right (by linarith)
      rw [this, max_eq_left hle0]; ring
    · have : min 1 s = 1 := min_eq_left hge1
      rw [this, max_eq_right (by norm_num)]; ring
    · push Not at hle0 hge1
      rw [min_eq_right hge1.le, max_eq_right hle0.le]
  rw [h1]
  fun_prop

private lemma b2_quintic_deriv_bounds (s : ℝ) :
    |b2_quinticDeriv s| ≤ 30 ∧ |b2_quinticDeriv2 s| ≤ 60 := by
  constructor
  · unfold b2_quinticDeriv
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · push Not at h1 h2
      rw [abs_of_nonneg (by positivity)]
      have hs : s ^ 2 ≤ 1 := by nlinarith
      have h1s : (1 - s) ^ 2 ≤ 1 := by nlinarith
      nlinarith
  · unfold b2_quinticDeriv2
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · push Not at h1 h2
      have h12 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 60 * s * (1 - s))]
      have hprod : s * (1 - s) ≤ 1 := by nlinarith
      have h60 : 0 ≤ 60 * s * (1 - s) := by positivity
      have hstep : 60 * s * (1 - s) * |1 - 2 * s| ≤ 60 * s * (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left h12 h60
      linarith

private lemma b2_endpoints_order :
    Real.log (53 / 100 : ℝ) < 0 ∧ (0 : ℝ) < Real.log (201 / 100 : ℝ) ∧
      Real.log (201 / 100 : ℝ) < Real.log (3 : ℝ) := by
  refine ⟨Real.log_neg (by norm_num) (by norm_num),
    Real.log_pos (by norm_num),
    Real.log_lt_log (by norm_num) (by norm_num)⟩

theorem kappaBump_props (t : ℝ) :
    0 ≤ kappaBump t ∧ kappaBump t ≤ 1 ∧
      (t ∈ Set.Icc (0 : ℝ) (Real.log (201 / 100 : ℝ)) → kappaBump t = 1) ∧
      (t ∉ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)) → kappaBump t = 0) := by
  obtain ⟨ha, hb, hbc⟩ := b2_endpoints_order
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [kappaBump]
    split_ifs
    · exact (b2_quinticStep_bounds _).1
    · exact zero_le_one
    · exact (b2_quinticStep_bounds _).1
  · dsimp only [kappaBump]
    split_ifs
    · exact (b2_quinticStep_bounds _).2
    · exact le_rfl
    · exact (b2_quinticStep_bounds _).2
  · intro ht
    dsimp only [kappaBump]
    split_ifs with h1 h2
    · have ht0 : t = 0 := le_antisymm h1 ht.1
      subst ht0
      have hne : (0 : ℝ) - Real.log (53 / 100 : ℝ) ≠ 0 := by linarith
      rw [div_self hne]
      simp [quinticStep]
    · rfl
    · exact absurd ht.2 h2
  · intro ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    dsimp only [kappaBump]
    rcases ht with hlt | hgt
    · split_ifs with h1 h2
      · exact b2_quinticStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      · linarith
      · linarith
    · split_ifs with h1 h2
      · linarith
      · linarith
      · exact b2_quinticStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private def b2_kappaDeriv (t : ℝ) : ℝ :=
  let a := Real.log (53 / 100 : ℝ)
  let b := Real.log (201 / 100 : ℝ)
  let c := Real.log (3 : ℝ)
  if t ≤ 0 then b2_quinticDeriv ((t - a) / (0 - a)) / (0 - a)
  else if t ≤ b then 0
  else -b2_quinticDeriv ((c - t) / (c - b)) / (c - b)

private def b2_kappaDeriv2 (t : ℝ) : ℝ :=
  let a := Real.log (53 / 100 : ℝ)
  let b := Real.log (201 / 100 : ℝ)
  let c := Real.log (3 : ℝ)
  if t ≤ 0 then b2_quinticDeriv2 ((t - a) / (0 - a)) / (0 - a) ^ 2
  else if t ≤ b then 0
  else b2_quinticDeriv2 ((c - t) / (c - b)) / (c - b) ^ 2

private lemma b2_kappaBump_eq_mul (t : ℝ) :
    let a := Real.log (53 / 100 : ℝ)
    let b := Real.log (201 / 100 : ℝ)
    let c := Real.log (3 : ℝ)
    kappaBump t = quinticStep ((t - a) / (0 - a)) * quinticStep ((c - t) / (c - b)) := by
  obtain ⟨ha, hb, hbc⟩ := b2_endpoints_order
  dsimp only [kappaBump]
  split_ifs with h1 h2
  · have hge1 : 1 ≤ (Real.log 3 - t) / (Real.log 3 - Real.log (201 / 100 : ℝ)) :=
      (one_le_div (by linarith)).mpr (by linarith)
    rw [b2_quinticStep_of_one_le hge1, mul_one]
  · have hgeL : 1 ≤ (t - Real.log (53 / 100 : ℝ)) / (0 - Real.log (53 / 100 : ℝ)) :=
      (one_le_div (by linarith)).mpr (by linarith)
    have hgeR : 1 ≤ (Real.log 3 - t) / (Real.log 3 - Real.log (201 / 100 : ℝ)) :=
      (one_le_div (by linarith)).mpr (by linarith)
    rw [b2_quinticStep_of_one_le hgeL, b2_quinticStep_of_one_le hgeR, mul_one]
  · have hgeL : 1 ≤ (t - Real.log (53 / 100 : ℝ)) / (0 - Real.log (53 / 100 : ℝ)) :=
      (one_le_div (by linarith)).mpr (by linarith)
    rw [b2_quinticStep_of_one_le hgeL, one_mul]

private lemma b2_kappaBump_a0_zero : kappaBump (Real.log (53 / 100 : ℝ)) = 0 := by
  obtain ⟨ha, _, _⟩ := b2_endpoints_order
  dsimp only [kappaBump]
  split_ifs with h1 h2
  · exact b2_quinticStep_of_nonpos (by rw [sub_self, zero_div])
  · linarith
  · linarith

private lemma b2_kappaBump_c0_zero : kappaBump (Real.log (3 : ℝ)) = 0 := by
  obtain ⟨_, hb, hbc⟩ := b2_endpoints_order
  dsimp only [kappaBump]
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact b2_quinticStep_of_nonpos (by rw [sub_self, zero_div])

private lemma b2_kappaBump_C2 :
    (∀ t : ℝ, HasDerivAt kappaBump (b2_kappaDeriv t) t) ∧
    (∀ t : ℝ, HasDerivAt b2_kappaDeriv (b2_kappaDeriv2 t) t) ∧
    Continuous b2_kappaDeriv2 ∧
    b2_kappaDeriv (Real.log (53 / 100 : ℝ)) = 0 ∧
    b2_kappaDeriv (Real.log (3 : ℝ)) = 0 ∧
    (∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |b2_kappaDeriv t| ≤ M ∧ |b2_kappaDeriv2 t| ≤ M) := by
  obtain ⟨ha, hb, hbc⟩ := b2_endpoints_order
  let a := Real.log (53 / 100 : ℝ)
  let b := Real.log (201 / 100 : ℝ)
  let c := Real.log (3 : ℝ)
  have h0a : 0 < 0 - a := by linarith
  have hcb : 0 < c - b := by linarith
  let L (t : ℝ) : ℝ := (t - a) / (0 - a)
  let R (t : ℝ) : ℝ := (c - t) / (c - b)
  have hL_d (t : ℝ) : HasDerivAt L (1 / (0 - a)) t := by
    have := ((hasDerivAt_id t).sub_const a).div_const (0 - a)
    simpa [L] using this
  have hR_d (t : ℝ) : HasDerivAt R (-1 / (c - b)) t := by
    have := ((hasDerivAt_id t).const_sub c).div_const (c - b)
    simpa [R] using this
  have hD1_eq (t : ℝ) :
      b2_kappaDeriv t =
        b2_quinticDeriv (L t) * (1 / (0 - a)) * quinticStep (R t) +
        quinticStep (L t) * (b2_quinticDeriv (R t) * (-1 / (c - b))) := by
    dsimp only [b2_kappaDeriv]
    split_ifs with h1 h2
    · have hR1 : 1 ≤ R t := (one_le_div hcb).mpr (by dsimp [c, b]; linarith)
      rw [b2_quinticStep_of_one_le hR1, b2_quinticDeriv_of_one_le hR1]
      dsimp only [L]; ring
    · have hL1 : 1 ≤ L t := (one_le_div h0a).mpr (by dsimp [a]; linarith)
      have hR1 : 1 ≤ R t := (one_le_div hcb).mpr (by dsimp [c, b]; linarith)
      rw [b2_quinticDeriv_of_one_le hL1, b2_quinticDeriv_of_one_le hR1]
      ring
    · have hL1 : 1 ≤ L t := (one_le_div h0a).mpr (by dsimp [a]; linarith)
      rw [b2_quinticStep_of_one_le hL1, b2_quinticDeriv_of_one_le hL1]
      dsimp only [R]; ring
  have hD1_sum (t : ℝ) :
      b2_kappaDeriv t =
        b2_quinticDeriv (L t) * (1 / (0 - a)) + b2_quinticDeriv (R t) * (-1 / (c - b)) := by
    dsimp only [b2_kappaDeriv]
    split_ifs with h1 h2
    · have hR1 : 1 ≤ R t := (one_le_div hcb).mpr (by dsimp [c, b]; linarith)
      rw [b2_quinticDeriv_of_one_le hR1]
      dsimp only [L]; ring
    · have hL1 : 1 ≤ L t := (one_le_div h0a).mpr (by dsimp [a]; linarith)
      have hR1 : 1 ≤ R t := (one_le_div hcb).mpr (by dsimp [c, b]; linarith)
      rw [b2_quinticDeriv_of_one_le hL1, b2_quinticDeriv_of_one_le hR1]
      ring
    · have hL1 : 1 ≤ L t := (one_le_div h0a).mpr (by dsimp [a]; linarith)
      rw [b2_quinticDeriv_of_one_le hL1]
      dsimp only [R]; ring
  have hD2_sum (t : ℝ) :
      b2_kappaDeriv2 t =
        b2_quinticDeriv2 (L t) * (1 / (0 - a)) * (1 / (0 - a)) +
        b2_quinticDeriv2 (R t) * (-1 / (c - b)) * (-1 / (c - b)) := by
    dsimp only [b2_kappaDeriv2]
    split_ifs with h1 h2
    · have hR1 : 1 ≤ R t := (one_le_div hcb).mpr (by dsimp [c, b]; linarith)
      rw [b2_quinticDeriv2_of_one_le hR1]
      dsimp only [L]; field_simp [h0a.ne']; ring
    · have hL1 : 1 ≤ L t := (one_le_div h0a).mpr (by dsimp [a]; linarith)
      have hR1 : 1 ≤ R t := (one_le_div hcb).mpr (by dsimp [c, b]; linarith)
      rw [b2_quinticDeriv2_of_one_le hL1, b2_quinticDeriv2_of_one_le hR1]
      ring
    · have hL1 : 1 ≤ L t := (one_le_div h0a).mpr (by dsimp [a]; linarith)
      rw [b2_quinticDeriv2_of_one_le hL1]
      dsimp only [R]; field_simp [hcb.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hfun : kappaBump = fun x => quinticStep (L x) * quinticStep (R x) := funext b2_kappaBump_eq_mul
    rw [hfun, hD1_eq]
    exact ((b2_quinticStep_hasDerivAt (L t)).comp t (hL_d t)).mul
      ((b2_quinticStep_hasDerivAt (R t)).comp t (hR_d t))
  · intro t
    have hfun : b2_kappaDeriv = fun x =>
        b2_quinticDeriv (L x) * (1 / (0 - a)) + b2_quinticDeriv (R x) * (-1 / (c - b)) :=
      funext hD1_sum
    rw [hfun, hD2_sum]
    exact (((b2_quinticDeriv_hasDerivAt (L t)).comp t (hL_d t)).mul_const _).add
      (((b2_quinticDeriv_hasDerivAt (R t)).comp t (hR_d t)).mul_const _)
  · have hfun : b2_kappaDeriv2 = fun x =>
        b2_quinticDeriv2 (L x) * (1 / (0 - a)) * (1 / (0 - a)) +
        b2_quinticDeriv2 (R x) * (-1 / (c - b)) * (-1 / (c - b)) :=
      funext hD2_sum
    rw [hfun]
    have hLcont : Continuous L := by unfold L; fun_prop
    have hRcont : Continuous R := by unfold R; fun_prop
    exact (((b2_quinticDeriv2_continuous.comp hLcont).mul continuous_const).mul continuous_const).add
      (((b2_quinticDeriv2_continuous.comp hRcont).mul continuous_const).mul continuous_const)
  · dsimp only [b2_kappaDeriv]
    split_ifs with h1 h2
    · rw [b2_quinticDeriv_of_nonpos (by rw [sub_self, zero_div]), zero_div]
    · linarith
    · linarith
  · dsimp only [b2_kappaDeriv]
    split_ifs with h1 h2
    · linarith
    · linarith
    · rw [b2_quinticDeriv_of_nonpos (by rw [sub_self, zero_div]), neg_zero, zero_div]
  · let M : ℝ := max (30 / (0 - a) + 30 / (c - b)) (60 / (0 - a) ^ 2 + 60 / (c - b) ^ 2) + 1
    refine ⟨M, by dsimp [M]; positivity, fun t => ?_⟩
    obtain ⟨hd1L, hd2L⟩ := b2_quintic_deriv_bounds (L t)
    obtain ⟨hd1R, hd2R⟩ := b2_quintic_deriv_bounds (R t)
    constructor
    · rw [hD1_sum]
      calc
        |b2_quinticDeriv (L t) * (1 / (0 - a)) + b2_quinticDeriv (R t) * (-1 / (c - b))|
            ≤ |b2_quinticDeriv (L t) * (1 / (0 - a))| + |b2_quinticDeriv (R t) * (-1 / (c - b))| :=
              abs_add_le _ _
        _ = |b2_quinticDeriv (L t)| / (0 - a) + |b2_quinticDeriv (R t)| / (c - b) := by
              rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr h0a),
                show -1 / (c - b) = -(1 / (c - b)) by ring, abs_neg,
                abs_of_pos (one_div_pos.mpr hcb), mul_one_div, mul_one_div]
        _ ≤ 30 / (0 - a) + 30 / (c - b) := by gcongr
        _ ≤ M := by
              have hm := le_max_left (30 / (0 - a) + 30 / (c - b)) (60 / (0 - a) ^ 2 + 60 / (c - b) ^ 2)
              dsimp [M]; linarith
    · rw [hD2_sum]
      calc
        |b2_quinticDeriv2 (L t) * (1 / (0 - a)) * (1 / (0 - a)) +
            b2_quinticDeriv2 (R t) * (-1 / (c - b)) * (-1 / (c - b))|
            ≤ |b2_quinticDeriv2 (L t) * (1 / (0 - a)) * (1 / (0 - a))| +
              |b2_quinticDeriv2 (R t) * (-1 / (c - b)) * (-1 / (c - b))| := abs_add_le _ _
        _ = |b2_quinticDeriv2 (L t)| / (0 - a) ^ 2 + |b2_quinticDeriv2 (R t)| / (c - b) ^ 2 := by
              have e1 : b2_quinticDeriv2 (L t) * (1 / (0 - a)) * (1 / (0 - a)) =
                  b2_quinticDeriv2 (L t) / (0 - a) ^ 2 := by field_simp [h0a.ne']
              have e2 : b2_quinticDeriv2 (R t) * (-1 / (c - b)) * (-1 / (c - b)) =
                  b2_quinticDeriv2 (R t) / (c - b) ^ 2 := by field_simp [hcb.ne']
              rw [e1, e2, abs_div, abs_div, abs_of_pos (sq_pos_of_pos h0a),
                abs_of_pos (sq_pos_of_pos hcb)]
        _ ≤ 60 / (0 - a) ^ 2 + 60 / (c - b) ^ 2 := by gcongr
        _ ≤ M := by
              have hm := le_max_right (30 / (0 - a) + 30 / (c - b)) (60 / (0 - a) ^ 2 + 60 / (c - b) ^ 2)
              dsimp [M]; linarith

private lemma b2_xVar_bounds {T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    1 / (6 * Real.pi * T) ≤ xVar T t ∧ xVar T t ≤ 1 / (3 * T) ∧ xVar T t ≤ 1 / 3 := by
  have hexp_lo : (53 / 100 : ℝ) ≤ Real.exp t := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 53 / 100)]
    exact Real.exp_le_exp.mpr ht.1
  have hexp_hi : Real.exp t ≤ 3 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_le_exp.mpr ht.2
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < 2 * Real.pi * T * Real.exp t := by positivity
  have hlo : 1 / (6 * Real.pi * T) ≤ xVar T t := by
    unfold xVar
    rw [one_div]
    exact inv_anti₀ hden_pos (by nlinarith)
  have hhiT : xVar T t ≤ 1 / (3 * T) := by
    unfold xVar
    rw [one_div]
    have h2pi : (3 : ℝ) ≤ 2 * Real.pi * Real.exp t := by nlinarith
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hhi : xVar T t ≤ 1 / 3 := hhiT.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  exact ⟨hlo, hhiT, hhi⟩

private lemma b2_xVar_pos {T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    0 < xVar T t :=
  lt_of_lt_of_le (by positivity) (b2_xVar_bounds hT ht).1

private lemma b2_one_sub_xVar_sq {T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    (8 / 9 : ℝ) ≤ 1 - (xVar T t) ^ 2 := by
  have hx0 := (b2_xVar_pos hT ht).le
  have hxh := (b2_xVar_bounds hT ht).2.2
  nlinarith

theorem wLap_uOf_props {N U T t : ℝ} (hN : 0 < N) (hU : 0 < U) (hTU : T = N * U) (hT : 1 ≤ T)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    0 < uOf U T t ∧
      ‖wLap N (uOf U T t)‖ = 2 * Real.pi * U * Real.exp t ∧
      ‖wLap N (-(uOf U T t))‖ = 2 * Real.pi * U * Real.exp t ∧
      (wLap N (uOf U T t)).arg = -(Real.pi / 2 - yAng T t) ∧
      (wLap N (-(uOf U T t))).arg = Real.pi / 2 - yAng T t ∧
      0 < yAng T t ∧ (1 / (6 * Real.pi * T)) ≤ yAng T t ∧
      0 < hJac T t ∧ hJac T t ≤ 1 := by
  obtain ⟨hx_lo, hx_hiT, hx_hi⟩ := b2_xVar_bounds hT ht
  have hx_pos : 0 < xVar T t := lt_of_lt_of_le (by positivity) hx_lo
  have h1mx2 : (8 / 9 : ℝ) ≤ 1 - (xVar T t) ^ 2 := by nlinarith
  have hrad_eq : Real.exp (2 * t) - (2 * Real.pi * T) ^ (-2 : ℤ) =
      Real.exp (2 * t) * (1 - (xVar T t) ^ 2) := by
    unfold xVar
    rw [zpow_neg, zpow_two, inv_pow, mul_sub, mul_one, mul_pow, mul_inv,
      (show Real.exp (2 * t) = (Real.exp t) ^ 2 by rw [← Real.exp_nat_mul, Nat.cast_ofNat])]
    field_simp
  have hrad_pos : 0 < Real.exp (2 * t) - (2 * Real.pi * T) ^ (-2 : ℤ) := by
    rw [hrad_eq]
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hu_pos : 0 < uOf U T t := mul_pos hU (Real.sqrt_pos.mpr hrad_pos)
  have hu_sq : (uOf U T t) ^ 2 = U ^ 2 * (Real.exp (2 * t) - (2 * Real.pi * T) ^ (-2 : ℤ)) := by
    unfold uOf
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  have hnorm_sq (u : ℝ) : ‖wLap N u‖ ^ 2 = (N⁻¹) ^ 2 + (2 * Real.pi * u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [wLap, Complex.mul_re, Complex.mul_im]
    ring
  have hnorm_eq : ‖wLap N (uOf U T t)‖ = 2 * Real.pi * U * Real.exp t := by
    have hsq : ‖wLap N (uOf U T t)‖ ^ 2 = (2 * Real.pi * U * Real.exp t) ^ 2 := by
      rw [hnorm_sq, mul_pow, hu_sq]
      have h2 : (2 * Real.pi) ^ 2 * (U ^ 2 * (2 * Real.pi * T) ^ (-2 : ℤ)) = (N⁻¹) ^ 2 := by
        rw [zpow_neg, zpow_two, hTU]
        field_simp
      have hexp2 : Real.exp (2 * t) = (Real.exp t) ^ 2 := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      rw [mul_sub, hexp2]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hnorm_neg : ‖wLap N (-(uOf U T t))‖ = 2 * Real.pi * U * Real.exp t := by
    have hsq : ‖wLap N (-(uOf U T t))‖ ^ 2 = ‖wLap N (uOf U T t)‖ ^ 2 := by
      rw [hnorm_sq, hnorm_sq]; ring
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hnorm_eq
  have hy_lo : xVar T t ≤ yAng T t := by
    unfold yAng
    have hmem : Real.arcsin (xVar T t) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arcsin_nonneg.mpr hx_pos.le, Real.arcsin_le_pi_div_two _⟩
    have hsin : Real.sin (Real.arcsin (xVar T t)) = xVar T t :=
      Real.sin_arcsin (by linarith) (by linarith)
    linarith [Real.sin_le hmem.1, hsin]
  have hy_pos : 0 < yAng T t := lt_of_lt_of_le hx_pos hy_lo
  have hy_lt : yAng T t < Real.pi / 2 := by
    unfold yAng
    exact (Real.arcsin_lt_pi_div_two).mpr (by linarith)
  have harg_pos : (wLap N (-(uOf U T t))).arg = Real.pi / 2 - yAng T t := by
    let z := wLap N (-(uOf U T t))
    have hz_re : z.re = N⁻¹ := by simp [z, wLap, Complex.mul_re, Complex.mul_im]
    have hz_im : z.im = 2 * Real.pi * uOf U T t := by simp [z, wLap, Complex.mul_re, Complex.mul_im]
    have hz_ne : z ≠ 0 := by
      intro h; have := congrArg Complex.re h; rw [hz_re, zero_re] at this; exact (inv_pos.mpr hN).ne' this
    have hcos : Real.cos z.arg = Real.cos (Real.pi / 2 - yAng T t) := by
      rw [Complex.cos_arg hz_ne, hz_re, hnorm_neg, Real.cos_pi_div_two_sub, yAng,
        Real.sin_arcsin (by linarith) (by linarith), xVar, hTU]
      field_simp
    have harg_mem : z.arg ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨?_, Complex.arg_le_pi z⟩
      exact Complex.arg_nonneg_iff.mpr (by rw [hz_im]; positivity)
    have hrhs_mem : Real.pi / 2 - yAng T t ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith, by linarith⟩
    exact Real.injOn_cos harg_mem hrhs_mem hcos
  have harg_neg : (wLap N (uOf U T t)).arg = -(Real.pi / 2 - yAng T t) := by
    have hconj : wLap N (uOf U T t) = starRingEnd ℂ (wLap N (-(uOf U T t))) := by
      apply Complex.ext <;> simp [wLap, Complex.mul_re, Complex.mul_im]
    rw [hconj, Complex.arg_conj, harg_pos]
    split_ifs with h
    · linarith
    · rfl
  have hh_pos : 0 < hJac T t := by
    unfold hJac
    exact inv_pos.mpr (mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith)))
  have hh_le1 : hJac T t ≤ 1 := by
    unfold hJac
    have hsq : (2 / 3 : ℝ) ≤ Real.sqrt (1 - (xVar T t) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hpi := Real.pi_gt_three
    have hden : 1 ≤ 2 * Real.pi * Real.sqrt (1 - (xVar T t) ^ 2) := by nlinarith
    exact inv_le_one_of_one_le₀ hden
  exact ⟨hu_pos, hnorm_eq, hnorm_neg, harg_neg, harg_pos, hy_pos, hx_lo.trans hy_lo, hh_pos, hh_le1⟩

theorem dyadic_u_to_t_bound {U T : ℝ} (hU : 0 < U) (hT : 1 ≤ T) (g : ℝ → ℝ)
    (hg_nonneg : ∀ u : ℝ, 0 ≤ g u) (hg_cont : ContinuousOn g (Set.Ici (U / 2))) :
    (∫ u : ℝ in U..(2 * U), g u) ≤
      ∫ t : ℝ in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
        kappaBump t * g (uOf U T t) * (2 * Real.pi * U * Real.exp t * hJac T t) := by
  let a := Real.log (53 / 100 : ℝ)
  let b := Real.log (201 / 100 : ℝ)
  let c := Real.log (3 : ℝ)
  let δ : ℝ := (2 * Real.pi * T) ^ (-2 : ℤ)
  have hT_pos : 0 < T := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 36 := by
    dsimp [δ]
    rw [zpow_neg, zpow_two, one_div]
    have h6 : (6 : ℝ) ≤ 2 * Real.pi * T := by nlinarith
    exact inv_anti₀ (by norm_num) (by nlinarith)
  let t1 : ℝ := (1 / 2) * Real.log (1 + δ)
  let t2 : ℝ := (1 / 2) * Real.log (4 + δ)
  have ht1_pos : 0 < t1 := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have ht1_lt_t2 : t1 < t2 :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (by linarith)) (by norm_num)
  have ht2_lt_b : t2 < b := by
    have h4 : 4 + δ < (201 / 100 : ℝ) ^ 2 := by norm_num; linarith
    have hlog := Real.log_lt_log (by linarith) h4
    rw [Real.log_pow] at hlog
    push_cast at hlog
    dsimp [t2, b]; linarith
  obtain ⟨ha0, hb0, hbc⟩ := b2_endpoints_order
  have hu_t1 : uOf U T t1 = U := by
    unfold uOf
    have h2t1 : 2 * t1 = Real.log (1 + δ) := by dsimp [t1]; ring
    rw [h2t1, Real.exp_log (by linarith)]
    simp [δ]
  have hu_t2 : uOf U T t2 = 2 * U := by
    unfold uOf
    have h2t2 : 2 * t2 = Real.log (4 + δ) := by dsimp [t2]; ring
    rw [h2t2, Real.exp_log (by linarith)]
    have h4 : (4 : ℝ) + δ - δ = 4 := by ring
    rw [show (4 : ℝ) + δ - (2 * Real.pi * T) ^ (-2 : ℤ) = 4 by dsimp [δ]; ring]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hu_ge_half : ∀ t ∈ Set.Icc a c, U / 2 ≤ uOf U T t := by
    intro t ht
    have hexp2 : (53 / 100 : ℝ) ^ 2 ≤ Real.exp (2 * t) := by
      have h1 : (53 / 100 : ℝ) ≤ Real.exp t := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 53 / 100)]
        exact Real.exp_le_exp.mpr ht.1
      have h2 := pow_le_pow_left₀ (by norm_num) h1 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
    have hrad : (1 / 4 : ℝ) ≤ Real.exp (2 * t) - δ := by norm_num at hexp2 ⊢; linarith
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (Real.exp (2 * t) - δ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    unfold uOf
    nlinarith
  have hu_deriv : ∀ t ∈ Set.Icc a c,
      HasDerivAt (uOf U T) (2 * Real.pi * U * Real.exp t * hJac T t) t := by
    intro t ht
    obtain ⟨hx_lo, _, hx_hi⟩ := b2_xVar_bounds hT ht
    have hrad_eq : Real.exp (2 * t) - δ = Real.exp (2 * t) * (1 - (xVar T t) ^ 2) := by
      unfold xVar; dsimp [δ]
      rw [zpow_neg, zpow_two, inv_pow, mul_sub, mul_one, mul_pow, mul_inv,
        (show Real.exp (2 * t) = (Real.exp t) ^ 2 by rw [← Real.exp_nat_mul, Nat.cast_ofNat])]
      field_simp
    have hrad_pos : 0 < Real.exp (2 * t) - δ := by
      rw [hrad_eq]
      exact mul_pos (Real.exp_pos _) (by linarith [b2_one_sub_xVar_sq hT ht])
    have hinner : HasDerivAt (fun s => Real.exp (2 * s) - δ) (2 * Real.exp (2 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul 2).exp.sub_const δ
      convert h1 using 1; ring
    have hsq := (hinner.sqrt hrad_pos.ne').const_mul U
    have hval : U * (2 * Real.exp (2 * t) / (2 * Real.sqrt (Real.exp (2 * t) - δ))) =
        2 * Real.pi * U * Real.exp t * hJac T t := by
      rw [hrad_eq, Real.sqrt_mul (Real.exp_pos _).le,
        show Real.exp (2 * t) = (Real.exp t) ^ 2 by rw [← Real.exp_nat_mul, Nat.cast_ofNat],
        Real.sqrt_sq (Real.exp_pos t).le]
      unfold hJac
      have h1 : 0 < Real.sqrt (1 - (xVar T t) ^ 2) :=
        Real.sqrt_pos.mpr (by linarith [b2_one_sub_xVar_sq hT ht])
      field_simp
    rw [hval] at hsq
    exact hsq
  have hjac_cont : ContinuousOn (fun t => 2 * Real.pi * U * Real.exp t * hJac T t) (Set.Icc a c) := by
    intro t ht
    have hx_cont : ContinuousAt (xVar T) t := by
      unfold xVar
      exact (continuousAt_const.mul (Real.continuous_exp.continuousAt)).inv₀ (by dsimp; positivity)
    have hsq_pos : 0 < Real.sqrt (1 - (xVar T t) ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [b2_one_sub_xVar_sq hT ht])
    have hh_cont : ContinuousAt (hJac T) t := by
      unfold hJac
      exact (continuousAt_const.mul
        ((continuousAt_const.sub (hx_cont.pow 2)).sqrt)).inv₀ (by dsimp; positivity)
    exact ((continuousAt_const.mul Real.continuous_exp.continuousAt).mul hh_cont).continuousWithinAt
  have hcomp :
      (∫ u : ℝ in U..(2 * U), g u) =
        ∫ t : ℝ in t1..t2, g (uOf U T t) * (2 * Real.pi * U * Real.exp t * hJac T t) := by
    have hsub :
        (∫ t : ℝ in t1..t2, g (uOf U T t) * (2 * Real.pi * U * Real.exp t * hJac T t)) =
          ∫ u : ℝ in (uOf U T t1)..(uOf U T t2), g u := by
      refine intervalIntegral.integral_comp_mul_deriv'
        (f := uOf U T) (f' := fun t => 2 * Real.pi * U * Real.exp t * hJac T t) (g := g)
        (a := t1) (b := t2) ?_ ?_ ?_
      · intro t ht
        rw [Set.uIcc_of_le ht1_lt_t2.le] at ht
        exact hu_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact hjac_cont.mono (by
          rw [Set.uIcc_of_le ht1_lt_t2.le]
          intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      · refine hg_cont.mono ?_
        intro u hu
        rcases hu with ⟨t, ht, rfl⟩
        rw [Set.uIcc_of_le ht1_lt_t2.le] at ht
        exact hu_ge_half t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hu_t1, hu_t2] at hsub
    exact hsub.symm
  let F (t : ℝ) : ℝ := kappaBump t * g (uOf U T t) * (2 * Real.pi * U * Real.exp t * hJac T t)
  have hF_nn : ∀ t ∈ Set.Icc a c, 0 ≤ F t := by
    intro t ht
    have hh : 0 ≤ hJac T t := by
      have h1mx : 0 < 1 - (xVar T t) ^ 2 := by linarith [b2_one_sub_xVar_sq hT ht]
      unfold hJac; positivity
    exact mul_nonneg (mul_nonneg (kappaBump_props t).1 (hg_nonneg _)) (by positivity)
  have hF_cont : ContinuousOn F (Set.Icc a c) := by
    have hk : ContinuousOn kappaBump (Set.Icc a c) :=
      (continuous_iff_continuousAt.mpr fun t => (b2_kappaBump_C2.1 t).continuousAt).continuousOn
    have hu_cont : ContinuousOn (uOf U T) (Set.Icc a c) :=
      fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
    have hgu : ContinuousOn (fun t => g (uOf U T t)) (Set.Icc a c) :=
      hg_cont.comp hu_cont (fun t ht => hu_ge_half t ht)
    exact (hk.mul hgu).mul hjac_cont
  have hEq12 :
      (∫ t : ℝ in t1..t2, g (uOf U T t) * (2 * Real.pi * U * Real.exp t * hJac T t)) =
        ∫ t : ℝ in t1..t2, F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ht1_lt_t2.le] at ht
    have hk1 : kappaBump t = 1 := (kappaBump_props t).2.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [F, hk1]
  rw [hcomp, hEq12]
  have hInt_at1 : IntervalIntegrable F volume a t1 :=
    (hF_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hInt_t1t2 : IntervalIntegrable F volume t1 t2 :=
    (hF_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc ht1_lt_t2.le
  have hInt_t2c : IntervalIntegrable F volume t2 c :=
    (hF_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hInt_at2 : IntervalIntegrable F volume a t2 :=
    (hF_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hInt_at1 hInt_t1t2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hInt_at2 hInt_t2c
  have hnn1 : 0 ≤ ∫ t in a..t1, F t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => hF_nn t ⟨ht.1, by linarith [ht.2]⟩)
  have hnn2 : 0 ≤ ∫ t in t2..c, F t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => hF_nn t ⟨by linarith [ht.1], ht.2⟩)
  linarith

private def b2_sq (T t : ℝ) : ℝ :=
  Real.sqrt (1 - (xVar T t) ^ 2)

private def b2_h1 (T t : ℝ) : ℝ :=
  -((xVar T t) ^ 2) / (2 * Real.pi * (b2_sq T t) ^ 3)

private def b2_h2 (T t : ℝ) : ℝ :=
  (2 * (xVar T t) ^ 2 / (b2_sq T t) ^ 3 + 3 * (xVar T t) ^ 4 / (b2_sq T t) ^ 5) / (2 * Real.pi)

private def b2_y1 (T t : ℝ) : ℝ :=
  -(xVar T t) / b2_sq T t

private def b2_y2 (T t : ℝ) : ℝ :=
  (xVar T t) / (b2_sq T t) ^ 3

private lemma b2_yAng_lower {T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    1 / (6 * Real.pi * T) ≤ yAng T t := by
  obtain ⟨hx_lo, _, hx_hi⟩ := b2_xVar_bounds hT ht
  have hx_pos : 0 < xVar T t := b2_xVar_pos hT ht
  have hmem : Real.arcsin (xVar T t) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr hx_pos.le, Real.arcsin_le_pi_div_two _⟩
  have hsin : Real.sin (Real.arcsin (xVar T t)) = xVar T t :=
    Real.sin_arcsin (by linarith) (by linarith)
  have : xVar T t ≤ yAng T t := by unfold yAng; linarith [Real.sin_le hmem.1, hsin]
  exact hx_lo.trans this

private lemma b2_exp_alpha_le {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 5)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    Real.exp (α * t) ≤ 3 := by
  have h1 : α * t ≤ Real.log 3 := by
    have : t ≤ Real.log 3 := ht.2
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    nlinarith
  calc
    Real.exp (α * t) ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr h1
    _ = 3 := Real.exp_log (by norm_num)

private lemma b2_crossKernel_triv {α T a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 5)
    (hT : 1 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖crossKernel α T a b‖ ≤
      (Real.log (3 : ℝ) - Real.log (53 / 100 : ℝ)) * 3 *
        Real.exp (-(a + b) / (6 * Real.pi * T)) := by
  obtain ⟨ha0, hb0, hbc⟩ := b2_endpoints_order
  let a0 := Real.log (53 / 100 : ℝ)
  let c0 := Real.log (3 : ℝ)
  have hlen_pos : 0 < c0 - a0 := by dsimp [a0, c0]; linarith
  have ha0_le_c0 : a0 ≤ c0 := by linarith
  have hS : 0 ≤ a + b := by linarith
  have hbd : ∀ t ∈ Set.uIoc a0 c0,
      ‖((kappaTilt α t * hJac T t * Real.exp (-(a + b) * yAng T t) : ℝ) : ℂ) *
          Complex.exp (((a - b) * t : ℝ) * I)‖ ≤
        3 * Real.exp (-(a + b) / (6 * Real.pi * T)) := by
    intro t ht
    rw [Set.uIoc_of_le ha0_le_c0] at ht
    have htIcc : t ∈ Set.Icc a0 c0 := ⟨ht.1.le, ht.2⟩
    have h1mx : (8 / 9 : ℝ) ≤ 1 - (xVar T t) ^ 2 := b2_one_sub_xVar_sq hT htIcc
    have hh_pos : 0 < hJac T t := by
      unfold hJac; exact inv_pos.mpr (mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith)))
    have hh_le1 : hJac T t ≤ 1 := by
      unfold hJac
      have hsq : (2 / 3 : ℝ) ≤ Real.sqrt (1 - (xVar T t) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hpi := Real.pi_gt_three
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hexp_y : Real.exp (-(a + b) * yAng T t) ≤ Real.exp (-(a + b) / (6 * Real.pi * T)) := by
      apply Real.exp_le_exp.mpr
      have hy := b2_yAng_lower hT htIcc
      have h1 : (a + b) * (1 / (6 * Real.pi * T)) ≤ (a + b) * yAng T t :=
        mul_le_mul_of_nonneg_left hy hS
      rw [neg_mul, neg_div]
      linarith [show (a + b) * (1 / (6 * Real.pi * T)) = (a + b) / (6 * Real.pi * T) by ring]
    have hkt_nn : 0 ≤ kappaTilt α t := mul_nonneg (kappaBump_props t).1 (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hkt_nn hh_pos.le) (Real.exp_pos _).le)]
    have hkt : kappaTilt α t ≤ 3 := by
      unfold kappaTilt
      have h1 := (kappaBump_props t).2.1
      have h2 := b2_exp_alpha_le hα0 hα1 htIcc
      nlinarith [Real.exp_pos (α * t)]
    calc
      kappaTilt α t * hJac T t * Real.exp (-(a + b) * yAng T t)
          ≤ 3 * 1 * Real.exp (-(a + b) / (6 * Real.pi * T)) :=
            mul_le_mul (mul_le_mul hkt hh_le1 hh_pos.le (by norm_num)) hexp_y
              (Real.exp_pos _).le (by norm_num)
      _ = 3 * Real.exp (-(a + b) / (6 * Real.pi * T)) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  change ‖crossKernel α T a b‖ ≤ _ at hint
  rw [abs_of_pos hlen_pos] at hint
  linarith [show 3 * Real.exp (-(a + b) / (6 * Real.pi * T)) * (c0 - a0) =
    (c0 - a0) * 3 * Real.exp (-(a + b) / (6 * Real.pi * T)) by ring]

private lemma b2_hJac_yAng_C2 {T : ℝ} (hT : 1 ≤ T) :
    let a0 := Real.log (53 / 100 : ℝ)
    let c0 := Real.log (3 : ℝ)
    (∀ t ∈ Set.Icc a0 c0, HasDerivAt (hJac T) (b2_h1 T t) t) ∧
    (∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_h1 T) (b2_h2 T t) t) ∧
    ContinuousOn (b2_h2 T) (Set.Icc a0 c0) ∧
    (∀ t ∈ Set.Icc a0 c0, HasDerivAt (yAng T) (b2_y1 T t) t) ∧
    (∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_y1 T) (b2_y2 T t) t) ∧
    ContinuousOn (b2_y2 T) (Set.Icc a0 c0) := by
  dsimp only
  let a0 := Real.log (53 / 100 : ℝ)
  let c0 := Real.log (3 : ℝ)
  have hT_pos : 0 < T := by linarith
  have hx1 (t : ℝ) : HasDerivAt (xVar T) (-xVar T t) t := by
    have h1 := ((hasDerivAt_id' t).exp.const_mul (2 * Real.pi * T)).inv (by positivity)
    have hfun : xVar T = (fun s => 2 * Real.pi * T * Real.exp s)⁻¹ := by
      ext s; simp [xVar]
    rw [hfun]
    convert h1 using 1
    dsimp [xVar]
    have h2 : 2 * Real.pi * T * Real.exp t ≠ 0 := by positivity
    field_simp
  have hsq_pos : ∀ t ∈ Set.Icc a0 c0, 0 < 1 - (xVar T t) ^ 2 ∧ 0 < b2_sq T t := by
    intro t ht
    have hpos : 0 < 1 - (xVar T t) ^ 2 := by linarith [b2_one_sub_xVar_sq hT ht]
    exact ⟨hpos, Real.sqrt_pos.mpr hpos⟩
  have hsq_d : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_sq T) ((xVar T t) ^ 2 / b2_sq T t) t := by
    intro t ht
    have hpos := (hsq_pos t ht).1
    have hinner : HasDerivAt (fun s => 1 - (xVar T s) ^ 2) (2 * (xVar T t) ^ 2) t := by
      have h := ((hx1 t).pow 2).const_sub 1
      convert h using 1; ring
    have hfun : b2_sq T = fun s => Real.sqrt (1 - (xVar T s) ^ 2) := rfl
    rw [hfun]
    have := hinner.sqrt hpos.ne'
    convert this using 1; dsimp [b2_sq]; ring
  have hh1 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (hJac T) (b2_h1 T t) t := by
    intro t ht
    have hpos := (hsq_pos t ht).2
    have hden := (hsq_d t ht).const_mul (2 * Real.pi)
    have hinv := hden.inv (by positivity)
    have hfun : hJac T = (fun s => 2 * Real.pi * b2_sq T s)⁻¹ := by
      ext s; simp [hJac, b2_sq]
    rw [hfun]
    convert hinv using 1
    dsimp [b2_h1, b2_sq]; field_simp
  have hh2 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_h1 T) (b2_h2 T t) t := by
    intro t ht
    have hpos := (hsq_pos t ht).2
    have hnum : HasDerivAt (fun s => -((xVar T s) ^ 2)) (2 * (xVar T t) ^ 2) t := by
      have := ((hx1 t).pow 2).neg; convert this using 1; ring
    have hden : HasDerivAt (fun s => 2 * Real.pi * (b2_sq T s) ^ 3)
        (2 * Real.pi * (3 * (b2_sq T t) ^ 2 * ((xVar T t) ^ 2 / b2_sq T t))) t := by
      have := ((hsq_d t ht).pow 3).const_mul (2 * Real.pi)
      convert this using 1
    have hfun : b2_h1 T = (fun s => -((xVar T s) ^ 2)) / (fun s => 2 * Real.pi * (b2_sq T s) ^ 3) := rfl
    rw [hfun]
    have hq := hnum.div hden (by positivity)
    convert hq using 1
    dsimp [b2_h2]
    field_simp [hpos.ne', Real.pi_ne_zero]
    ring
  have hy1 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (yAng T) (b2_y1 T t) t := by
    intro t ht
    obtain ⟨_, _, hx_hi⟩ := b2_xVar_bounds hT ht
    have hx_pos : 0 < xVar T t := b2_xVar_pos hT ht
    have h := (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp t (hx1 t)
    have hfun : yAng T = Real.arcsin ∘ xVar T := rfl
    rw [hfun]
    convert h using 1
    dsimp [b2_y1, b2_sq]; ring
  have hy2 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_y1 T) (b2_y2 T t) t := by
    intro t ht
    have hpos := (hsq_pos t ht).2
    have hsq2 : (b2_sq T t) ^ 2 = 1 - (xVar T t) ^ 2 := Real.sq_sqrt (hsq_pos t ht).1.le
    have hfun : b2_y1 T = (-(xVar T)) / (b2_sq T) := rfl
    rw [hfun]
    have hq := (hx1 t).neg.div (hsq_d t ht) hpos.ne'
    convert hq using 1
    simp only [Pi.neg_apply]
    dsimp [b2_y2]
    have hnum : - -xVar T t * b2_sq T t - -xVar T t * ((xVar T t) ^ 2 / b2_sq T t) =
        xVar T t * ((b2_sq T t) ^ 2 + (xVar T t) ^ 2) / b2_sq T t := by
      field_simp [hpos.ne']; ring
    have hsum1 : (b2_sq T t) ^ 2 + (xVar T t) ^ 2 = 1 := by rw [hsq2]; ring
    rw [hnum, hsum1]
    field_simp [hpos.ne']
  have hx_c : ContinuousOn (xVar T) (Set.Icc a0 c0) :=
    fun t _ => (hx1 t).continuousAt.continuousWithinAt
  have hsq_c : ContinuousOn (b2_sq T) (Set.Icc a0 c0) :=
    fun t ht => (hsq_d t ht).continuousAt.continuousWithinAt
  have hh2_c : ContinuousOn (b2_h2 T) (Set.Icc a0 c0) := by
    refine (ContinuousOn.add ?_ ?_).div_const _
    · exact (continuousOn_const.mul (hx_c.pow 2)).div (hsq_c.pow 3)
        (fun t ht => pow_ne_zero 3 (hsq_pos t ht).2.ne')
    · exact (continuousOn_const.mul (hx_c.pow 4)).div (hsq_c.pow 5)
        (fun t ht => pow_ne_zero 5 (hsq_pos t ht).2.ne')
  have hy2_c : ContinuousOn (b2_y2 T) (Set.Icc a0 c0) :=
    hx_c.div (hsq_c.pow 3) (fun t ht => pow_ne_zero 3 (hsq_pos t ht).2.ne')
  exact ⟨hh1, hh2, hh2_c, hy1, hy2, hy2_c⟩

private lemma b2_hJac_yAng_bounds {T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    |hJac T t| ≤ 1 ∧ |b2_h1 T t| ≤ 1 ∧ |b2_h2 T t| ≤ 1 ∧
      |b2_y1 T t| ≤ 1 / T ∧ |b2_y2 T t| ≤ 2 / T := by
  have hT_pos : 0 < T := by linarith
  obtain ⟨_, hx_hiT, hx_hi⟩ := b2_xVar_bounds hT ht
  have hx_pos : 0 < xVar T t := b2_xVar_pos hT ht
  have hxT : xVar T t * T ≤ 1 / 3 := by
    have h1 : xVar T t * (3 * T) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 3 * T)).mp hx_hiT
    linarith
  have hsq_ge : (2 / 3 : ℝ) ≤ b2_sq T t := by
    unfold b2_sq
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    exact Real.sqrt_le_sqrt (by linarith [b2_one_sub_xVar_sq hT ht])
  have hsq_p : 0 < b2_sq T t := by linarith
  have hsq3 : (8 / 27 : ℝ) ≤ (b2_sq T t) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hsq_ge 3
    norm_num at h; exact h
  have hsq5 : (32 / 243 : ℝ) ≤ (b2_sq T t) ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hsq_ge 5
    norm_num at h; exact h
  have hpi := Real.pi_gt_three
  have hh0 : |hJac T t| ≤ 1 := by
    have hpos : 0 < hJac T t := by
      unfold hJac; exact inv_pos.mpr (mul_pos (by positivity) hsq_p)
    rw [abs_of_pos hpos]
    unfold hJac
    have hden : 1 ≤ 2 * Real.pi * b2_sq T t := by nlinarith
    exact inv_le_one_of_one_le₀ hden
  have hh1_bd : |b2_h1 T t| ≤ 1 := by
    unfold b2_h1
    have hden_pos : 0 < 2 * Real.pi * (b2_sq T t) ^ 3 := mul_pos (by positivity) (pow_pos hsq_p 3)
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos hden_pos, div_le_one hden_pos]
    nlinarith
  have hh2_bd : |b2_h2 T t| ≤ 1 := by
    unfold b2_h2
    have hsq3_pos : 0 < (b2_sq T t) ^ 3 := pow_pos hsq_p 3
    have hsq5_pos : 0 < (b2_sq T t) ^ 5 := pow_pos hsq_p 5
    have hnum_pos : 0 < 2 * (xVar T t) ^ 2 / (b2_sq T t) ^ 3 + 3 * (xVar T t) ^ 4 / (b2_sq T t) ^ 5 := by
      positivity
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_of_pos hnum_pos, abs_of_pos h2pi_pos, div_le_one h2pi_pos]
    have h1 : 2 * (xVar T t) ^ 2 / (b2_sq T t) ^ 3 ≤ 1 := by
      rw [div_le_one hsq3_pos]; nlinarith
    have h2' : 3 * (xVar T t) ^ 4 / (b2_sq T t) ^ 5 ≤ 1 := by
      rw [div_le_one hsq5_pos]
      have : (xVar T t) ^ 4 ≤ (1 / 81 : ℝ) := by
        have h := pow_le_pow_left₀ hx_pos.le hx_hi 4
        norm_num at h; exact h
      nlinarith
    linarith
  have hy1_bd : |b2_y1 T t| ≤ 1 / T := by
    unfold b2_y1
    rw [abs_div, abs_neg, abs_of_pos hx_pos, abs_of_pos hsq_p, div_le_div_iff₀ hsq_p hT_pos]
    linarith
  have hy2_bd : |b2_y2 T t| ≤ 2 / T := by
    unfold b2_y2
    have hsq3_pos : 0 < (b2_sq T t) ^ 3 := pow_pos hsq_p 3
    rw [abs_div, abs_of_pos hx_pos, abs_of_pos hsq3_pos, div_le_div_iff₀ hsq3_pos hT_pos]
    linarith
  exact ⟨hh0, hh1_bd, hh2_bd, hy1_bd, hy2_bd⟩

private def b2_kt1 (α t : ℝ) : ℝ :=
  (b2_kappaDeriv t + α * kappaBump t) * Real.exp (α * t)

private def b2_kt2 (α t : ℝ) : ℝ :=
  (b2_kappaDeriv2 t + 2 * α * b2_kappaDeriv t + α ^ 2 * kappaBump t) * Real.exp (α * t)

private def b2_kh (α T t : ℝ) : ℝ :=
  kappaTilt α t * hJac T t

private def b2_kh1 (α T t : ℝ) : ℝ :=
  b2_kt1 α t * hJac T t + kappaTilt α t * b2_h1 T t

private def b2_kh2 (α T t : ℝ) : ℝ :=
  b2_kt2 α t * hJac T t + 2 * b2_kt1 α t * b2_h1 T t + kappaTilt α t * b2_h2 T t

private def b2_Psi (α T s t : ℝ) : ℝ :=
  b2_kh α T t * Real.exp (-s * yAng T t)

private def b2_Psi1 (α T s t : ℝ) : ℝ :=
  (b2_kh1 α T t - s * b2_kh α T t * b2_y1 T t) * Real.exp (-s * yAng T t)

private def b2_Psi2 (α T s t : ℝ) : ℝ :=
  (b2_kh2 α T t - 2 * s * b2_kh1 α T t * b2_y1 T t +
    b2_kh α T t * (s ^ 2 * (b2_y1 T t) ^ 2 - s * b2_y2 T t)) * Real.exp (-s * yAng T t)

private lemma b2_Psi_C2 {α T s : ℝ} (hT : 1 ≤ T) :
    let a0 := Real.log (53 / 100 : ℝ)
    let c0 := Real.log (3 : ℝ)
    (∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_Psi α T s) (b2_Psi1 α T s t) t) ∧
    (∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_Psi1 α T s) (b2_Psi2 α T s t) t) ∧
    ContinuousOn (b2_Psi1 α T s) (Set.Icc a0 c0) ∧
    ContinuousOn (b2_Psi2 α T s) (Set.Icc a0 c0) := by
  dsimp only
  obtain ⟨hk1, hk2, hk2_cont, _, _, _⟩ := b2_kappaBump_C2
  obtain ⟨hh1, hh2, hh2_c, hy1, hy2, hy2_c⟩ := b2_hJac_yAng_C2 hT
  let a0 := Real.log (53 / 100 : ℝ)
  let c0 := Real.log (3 : ℝ)
  have hkt1 (t : ℝ) : HasDerivAt (kappaTilt α) (b2_kt1 α t) t := by
    have h := (hk1 t).mul (((hasDerivAt_id' t).const_mul α).exp)
    have hfun : kappaTilt α = kappaBump * fun u => Real.exp (α * u) := by
      ext u; simp [kappaTilt]
    rw [hfun]
    convert h using 1; unfold b2_kt1; ring
  have hkt2 (t : ℝ) : HasDerivAt (b2_kt1 α) (b2_kt2 α t) t := by
    have h := ((hk2 t).add ((hk1 t).const_mul α)).mul (((hasDerivAt_id' t).const_mul α).exp)
    have hfun : b2_kt1 α = (b2_kappaDeriv + fun u => α * kappaBump u) * fun u => Real.exp (α * u) := by
      ext u; simp [b2_kt1]
    rw [hfun]
    convert h using 1; unfold b2_kt2; simp; ring
  have hkh1 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_kh α T) (b2_kh1 α T t) t := by
    intro t ht
    have h := (hkt1 t).mul (hh1 t ht)
    have hfun : b2_kh α T = kappaTilt α * hJac T := rfl
    rw [hfun]
    exact h
  have hkh2 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_kh1 α T) (b2_kh2 α T t) t := by
    intro t ht
    have d1 := (hkt2 t).mul (hh1 t ht)
    have d2 := (hkt1 t).mul (hh2 t ht)
    have hfun : b2_kh1 α T = b2_kt1 α * hJac T + kappaTilt α * b2_h1 T := rfl
    rw [hfun]
    convert d1.add d2 using 1; unfold b2_kh2; ring
  have hPsi1 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_Psi α T s) (b2_Psi1 α T s t) t := by
    intro t ht
    have hey1 : HasDerivAt (fun u => Real.exp (-s * yAng T u))
        (-s * b2_y1 T t * Real.exp (-s * yAng T t)) t := by
      have := ((hy1 t ht).const_mul (-s)).exp
      convert this using 1; ring
    have h := (hkh1 t ht).mul hey1
    have hfun : b2_Psi α T s = b2_kh α T * fun u => Real.exp (-s * yAng T u) := rfl
    rw [hfun]
    convert h using 1; unfold b2_Psi1; ring
  have hPsi2 : ∀ t ∈ Set.Icc a0 c0, HasDerivAt (b2_Psi1 α T s) (b2_Psi2 α T s t) t := by
    intro t ht
    have hey1 : HasDerivAt (fun u => Real.exp (-s * yAng T u))
        (-s * b2_y1 T t * Real.exp (-s * yAng T t)) t := by
      have := ((hy1 t ht).const_mul (-s)).exp
      convert this using 1; ring
    have hfront : HasDerivAt (fun u => b2_kh1 α T u - s * b2_kh α T u * b2_y1 T u)
        (b2_kh2 α T t - s * (b2_kh1 α T t * b2_y1 T t + b2_kh α T t * b2_y2 T t)) t := by
      have d := ((hkh1 t ht).const_mul s).mul (hy2 t ht)
      have hfun : (fun u => b2_kh1 α T u - s * b2_kh α T u * b2_y1 T u) =
          b2_kh1 α T - (fun u => s * b2_kh α T u) * b2_y1 T := by
        ext u; simp
      rw [hfun]
      convert (hkh2 t ht).sub d using 1; ring
    have h := hfront.mul hey1
    have hfun : b2_Psi1 α T s = (fun u => b2_kh1 α T u - s * b2_kh α T u * b2_y1 T u) *
        fun u => Real.exp (-s * yAng T u) := rfl
    rw [hfun]
    convert h using 1; unfold b2_Psi2; ring
  have hPsi1_cont : ContinuousOn (b2_Psi1 α T s) (Set.Icc a0 c0) :=
    fun t ht => (hPsi2 t ht).continuousAt.continuousWithinAt
  have hPsi2_cont : ContinuousOn (b2_Psi2 α T s) (Set.Icc a0 c0) := by
    have hkt_c : ContinuousOn (kappaTilt α) (Set.Icc a0 c0) :=
      fun t _ => (hkt1 t).continuousAt.continuousWithinAt
    have hkt1_c : ContinuousOn (b2_kt1 α) (Set.Icc a0 c0) :=
      fun t _ => (hkt2 t).continuousAt.continuousWithinAt
    have hkt2_c : ContinuousOn (b2_kt2 α) (Set.Icc a0 c0) := by
      have hk0_c : Continuous kappaBump := continuous_iff_continuousAt.mpr fun t => (hk1 t).continuousAt
      have hk1_c : Continuous b2_kappaDeriv := continuous_iff_continuousAt.mpr fun t => (hk2 t).continuousAt
      exact ((hk2_cont.add (continuous_const.mul hk1_c)).add
        (continuous_const.mul hk0_c)).mul (by fun_prop) |>.continuousOn
    have hh_c : ContinuousOn (hJac T) (Set.Icc a0 c0) :=
      fun t ht => (hh1 t ht).continuousAt.continuousWithinAt
    have hh1_c : ContinuousOn (b2_h1 T) (Set.Icc a0 c0) :=
      fun t ht => (hh2 t ht).continuousAt.continuousWithinAt
    have hy1_c : ContinuousOn (b2_y1 T) (Set.Icc a0 c0) :=
      fun t ht => (hy2 t ht).continuousAt.continuousWithinAt
    have hey_c : ContinuousOn (fun u => Real.exp (-s * yAng T u)) (Set.Icc a0 c0) :=
      (continuousOn_const.mul (fun t ht => (hy1 t ht).continuousAt.continuousWithinAt)).rexp
    have hkh_c : ContinuousOn (b2_kh α T) (Set.Icc a0 c0) := hkt_c.mul hh_c
    have hkh1_c : ContinuousOn (b2_kh1 α T) (Set.Icc a0 c0) := (hkt1_c.mul hh_c).add (hkt_c.mul hh1_c)
    have hkh2_c : ContinuousOn (b2_kh2 α T) (Set.Icc a0 c0) :=
      ((hkt2_c.mul hh_c).add ((continuousOn_const.mul hkt1_c).mul hh1_c)).add (hkt_c.mul hh2_c)
    exact ((hkh2_c.sub ((continuousOn_const.mul hkh1_c).mul hy1_c)).add
      (hkh_c.mul ((continuousOn_const.mul (hy1_c.pow 2)).sub (continuousOn_const.mul hy2_c)))).mul hey_c
  exact ⟨hPsi1, hPsi2, hPsi1_cont, hPsi2_cont⟩

private lemma b2_absorb_sq_exp {S : ℝ} (hS : 0 ≤ S) :
    (1 + S) ^ 2 * Real.exp (-2 * (1 / (12 * Real.pi) * S)) ≤
      (1 + 24 * Real.pi) ^ 2 * Real.exp (-(1 / (12 * Real.pi)) * S) := by
  let r : ℝ := 1 / (12 * Real.pi) * S
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hSr : S = 12 * Real.pi * r := by dsimp [r]; field_simp
  have hlin : 1 + S ≤ (1 + 24 * Real.pi) * Real.exp (r / 2) := by
    have hex := Real.add_one_le_exp (r / 2)
    have h1 : (1 : ℝ) ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith)
    rw [hSr]
    nlinarith [Real.pi_pos]
  have hsq : (1 + S) ^ 2 ≤ (1 + 24 * Real.pi) ^ 2 * Real.exp r := by
    have h := pow_le_pow_left₀ (by linarith) hlin 2
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (r / 2) = r by ring] at h
    exact h
  have hex2 : Real.exp (-2 * r) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]; congr 1; ring
  have heq : -(1 / (12 * Real.pi)) * S = -r := by dsimp [r]; ring
  rw [heq]
  change (1 + S) ^ 2 * Real.exp (-2 * r) ≤ (1 + 24 * Real.pi) ^ 2 * Real.exp (-r)
  calc
    (1 + S) ^ 2 * Real.exp (-2 * r)
        ≤ ((1 + 24 * Real.pi) ^ 2 * Real.exp r) * (Real.exp (-r) * Real.exp (-r)) := by
          rw [hex2]; exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (1 + 24 * Real.pi) ^ 2 * Real.exp (-r) := by
          rw [mul_assoc, ← mul_assoc (Real.exp r), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_mul]

private lemma b2_Psi2_abs_bound {Mk α T s t : ℝ} (hMk : 0 < Mk)
    (hMk_bd : ∀ u : ℝ, |b2_kappaDeriv u| ≤ Mk ∧ |b2_kappaDeriv2 u| ≤ Mk)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 5) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (ht : t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) :
    |b2_Psi2 α T s t| ≤
      (3 * (Mk + 1) * 40) * (1 + 24 * Real.pi) ^ 2 * Real.exp (-(1 / (12 * Real.pi)) * s / T) := by
  have hT_pos : 0 < T := by linarith
  obtain ⟨hh0, hh1_bd, hh2_bd, hy1_bd, hy2_bd⟩ := b2_hJac_yAng_bounds hT ht
  have heα : Real.exp (α * t) ≤ 3 := b2_exp_alpha_le hα0 hα1 ht
  obtain ⟨hk1b, hk2b⟩ := hMk_bd t
  have hkt0 : |kappaTilt α t| ≤ 3 := by
    unfold kappaTilt
    rw [abs_of_nonneg (mul_nonneg (kappaBump_props t).1 (Real.exp_pos _).le)]
    nlinarith [(kappaBump_props t).2.1, Real.exp_pos (α * t)]
  have hkt1b : |b2_kt1 α t| ≤ 3 * (Mk + 1) := by
    unfold b2_kt1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |b2_kappaDeriv t + α * kappaBump t| ≤ Mk + 1 := by
      have := abs_add_le (b2_kappaDeriv t) (α * kappaBump t)
      rw [abs_mul, abs_of_nonneg hα0, abs_of_nonneg (kappaBump_props t).1] at this
      nlinarith [(kappaBump_props t).2.1]
    exact (mul_le_mul h1 heα (Real.exp_pos _).le (by positivity)).trans_eq (mul_comm _ _)
  have hkt2b : |b2_kt2 α t| ≤ 3 * (2 * Mk + 1) := by
    unfold b2_kt2
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |b2_kappaDeriv2 t + 2 * α * b2_kappaDeriv t + α ^ 2 * kappaBump t| ≤ 2 * Mk + 1 := by
      have t1 := abs_add_le (b2_kappaDeriv2 t + 2 * α * b2_kappaDeriv t) (α ^ 2 * kappaBump t)
      have t2 := abs_add_le (b2_kappaDeriv2 t) (2 * α * b2_kappaDeriv t)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α)] at t2
      rw [abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_nonneg (kappaBump_props t).1] at t1
      nlinarith [(kappaBump_props t).2.1]
    exact (mul_le_mul h1 heα (Real.exp_pos _).le (by positivity)).trans_eq (mul_comm _ _)
  have hkh0 : |b2_kh α T t| ≤ 3 := by
    unfold b2_kh; rw [abs_mul]
    exact (mul_le_mul hkt0 hh0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hkh1b : |b2_kh1 α T t| ≤ 3 * (Mk + 1) + 3 := by
    unfold b2_kh1
    have htri := abs_add_le (b2_kt1 α t * hJac T t) (kappaTilt α t * b2_h1 T t)
    have e1 : |b2_kt1 α t * hJac T t| = |b2_kt1 α t| * |hJac T t| := abs_mul _ _
    have e2 : |kappaTilt α t * b2_h1 T t| = |kappaTilt α t| * |b2_h1 T t| := abs_mul _ _
    have p1 := mul_le_mul hkt1b hh0 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hkt0 hh1_bd (abs_nonneg _) (by norm_num)
    linarith
  have hkh2b : |b2_kh2 α T t| ≤ 3 * (2 * Mk + 1) + 6 * (Mk + 1) + 3 := by
    unfold b2_kh2
    have t1 := abs_add_le (b2_kt2 α t * hJac T t + 2 * b2_kt1 α t * b2_h1 T t) (kappaTilt α t * b2_h2 T t)
    have t2 := abs_add_le (b2_kt2 α t * hJac T t) (2 * b2_kt1 α t * b2_h1 T t)
    have e1 : |b2_kt2 α t * hJac T t| = |b2_kt2 α t| * |hJac T t| := abs_mul _ _
    have e2 : |2 * b2_kt1 α t * b2_h1 T t| = 2 * |b2_kt1 α t| * |b2_h1 T t| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e3 : |kappaTilt α t * b2_h2 T t| = |kappaTilt α t| * |b2_h2 T t| := abs_mul _ _
    have p1 := mul_le_mul hkt2b hh0 (abs_nonneg _) (by positivity)
    have p2 : 2 * |b2_kt1 α t| * |b2_h1 T t| ≤ 6 * (Mk + 1) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hkt1b (by norm_num : (0 : ℝ) ≤ 2)) hh1_bd
        (abs_nonneg _) (by positivity)
      linarith
    have p3 := mul_le_mul hkt0 hh2_bd (abs_nonneg _) (by norm_num)
    linarith
  let S : ℝ := s / T
  have hS_nn : 0 ≤ S := div_nonneg hs hT_pos.le
  have hfront : |b2_kh2 α T t - 2 * s * b2_kh1 α T t * b2_y1 T t +
      b2_kh α T t * (s ^ 2 * (b2_y1 T t) ^ 2 - s * b2_y2 T t)| ≤ (3 * (Mk + 1) * 40) * (1 + S) ^ 2 := by
    have t1 := abs_add_le (b2_kh2 α T t - 2 * s * b2_kh1 α T t * b2_y1 T t)
      (b2_kh α T t * (s ^ 2 * (b2_y1 T t) ^ 2 - s * b2_y2 T t))
    have t2 := abs_sub (b2_kh2 α T t) (2 * s * b2_kh1 α T t * b2_y1 T t)
    have m1 : |2 * s * b2_kh1 α T t * b2_y1 T t| ≤ 2 * (3 * (Mk + 1) + 3) * S := by
      have e : |2 * s * b2_kh1 α T t * b2_y1 T t| = 2 * s * |b2_kh1 α T t| * |b2_y1 T t| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs]
      rw [e]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hkh1b (by positivity : 0 ≤ 2 * s))
        hy1_bd (abs_nonneg _) (by positivity)
      exact this.trans_eq (by dsimp [S]; ring)
    have m2 : |b2_kh α T t * (s ^ 2 * (b2_y1 T t) ^ 2 - s * b2_y2 T t)| ≤ 3 * (S ^ 2 + 2 * S) := by
      rw [abs_mul]
      have tin := abs_sub (s ^ 2 * (b2_y1 T t) ^ 2) (s * b2_y2 T t)
      have q1 : |s ^ 2 * (b2_y1 T t) ^ 2| ≤ S ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), ← sq_abs (b2_y1 T t)]
        have hsqy := pow_le_pow_left₀ (abs_nonneg _) hy1_bd 2
        have := mul_le_mul_of_nonneg_left hsqy (sq_nonneg s)
        exact this.trans_eq (by dsimp [S]; ring)
      have q2 : |s * b2_y2 T t| ≤ 2 * S := by
        rw [abs_mul, abs_of_nonneg hs]
        have := mul_le_mul_of_nonneg_left hy2_bd hs
        exact this.trans_eq (by dsimp [S]; ring)
      exact mul_le_mul hkh0 (by linarith) (abs_nonneg _) (by norm_num)
    have h1S : (1 : ℝ) ≤ (1 + S) ^ 2 := by nlinarith
    have hS1 : S ≤ (1 + S) ^ 2 := by nlinarith
    have hS2 : S ^ 2 ≤ (1 + S) ^ 2 := by nlinarith
    nlinarith [hkh2b, h1S, hS1, hS2]
  have hey_bd : Real.exp (-s * yAng T t) ≤ Real.exp (-2 * (1 / (12 * Real.pi) * S)) := by
    apply Real.exp_le_exp.mpr
    have hy := b2_yAng_lower hT ht
    have h1 : s * (1 / (6 * Real.pi * T)) ≤ s * yAng T t :=
      mul_le_mul_of_nonneg_left hy hs
    rw [neg_mul]
    linarith [show 2 * (1 / (12 * Real.pi) * S) = s * (1 / (6 * Real.pi * T)) by dsimp [S]; ring]
  have habs := b2_absorb_sq_exp hS_nn
  rw [show -(1 / (12 * Real.pi)) * S = -(1 / (12 * Real.pi)) * s / T by dsimp [S]; ring] at habs
  unfold b2_Psi2
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |b2_kh2 α T t - 2 * s * b2_kh1 α T t * b2_y1 T t +
        b2_kh α T t * (s ^ 2 * (b2_y1 T t) ^ 2 - s * b2_y2 T t)| * Real.exp (-s * yAng T t)
        ≤ ((3 * (Mk + 1) * 40) * (1 + S) ^ 2) * Real.exp (-2 * (1 / (12 * Real.pi) * S)) :=
          mul_le_mul hfront hey_bd (Real.exp_pos _).le (by positivity)
    _ = (3 * (Mk + 1) * 40) * ((1 + S) ^ 2 * Real.exp (-2 * (1 / (12 * Real.pi) * S))) := by ring
    _ ≤ (3 * (Mk + 1) * 40) * ((1 + 24 * Real.pi) ^ 2 * Real.exp (-(1 / (12 * Real.pi)) * s / T)) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (3 * (Mk + 1) * 40) * (1 + 24 * Real.pi) ^ 2 * Real.exp (-(1 / (12 * Real.pi)) * s / T) := by ring

private lemma b2_crossKernel_large_freq {Mk α T a b : ℝ} (hMk : 0 < Mk)
    (hMk_bd : ∀ t : ℝ, |b2_kappaDeriv t| ≤ Mk ∧ |b2_kappaDeriv2 t| ≤ Mk)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 5) (hT : 1 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hclose : 1 < |a - b|) :
    let a0 := Real.log (53 / 100 : ℝ)
    let c0 := Real.log (3 : ℝ)
    let cK : ℝ := 1 / (12 * Real.pi)
    let M_phi : ℝ := 3 * (Mk + 1) * 40
    let C_absorb : ℝ := (1 + 24 * Real.pi) ^ 2
    ‖crossKernel α T a b‖ ≤
      (2 * (c0 - a0) * M_phi * C_absorb) * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2) := by
  dsimp only
  obtain ⟨_, _, _, hk1_a, hk1_c, _⟩ := b2_kappaBump_C2
  obtain ⟨ha0, hb0, hbc⟩ := b2_endpoints_order
  obtain ⟨hPsi1, hPsi2, hPsi1_cont, hPsi2_cont⟩ := b2_Psi_C2 (α := α) (s := a + b) hT
  let a0 := Real.log (53 / 100 : ℝ)
  let c0 := Real.log (3 : ℝ)
  have hlen_pos : 0 < c0 - a0 := by dsimp [a0, c0]; linarith
  have ha0_le_c0 : a0 ≤ c0 := by linarith
  have hS : 0 ≤ a + b := by linarith
  have hω_ne : a - b ≠ 0 := by intro h; rw [h, abs_zero] at hclose; linarith
  have hωI_ne : (((a - b : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne) I_ne_zero
  have hPsi_a : b2_Psi α T (a + b) a0 = 0 := by
    simp [b2_Psi, b2_kh, kappaTilt, a0, b2_kappaBump_a0_zero]
  have hPsi_c : b2_Psi α T (a + b) c0 = 0 := by
    simp [b2_Psi, b2_kh, kappaTilt, c0, b2_kappaBump_c0_zero]
  have hPsi1_a : b2_Psi1 α T (a + b) a0 = 0 := by
    simp [b2_Psi1, b2_kh, b2_kh1, b2_kt1, kappaTilt, a0, b2_kappaBump_a0_zero, hk1_a]
  have hPsi1_c : b2_Psi1 α T (a + b) c0 = 0 := by
    simp [b2_Psi1, b2_kh, b2_kh1, b2_kt1, kappaTilt, c0, b2_kappaBump_c0_zero, hk1_c]
  let E (t : ℝ) : ℂ := Complex.exp (((a - b) * t : ℝ) * I)
  let Eanti (t : ℝ) : ℂ := E t / (((a - b : ℝ) : ℂ) * I)
  have hEanti (t : ℝ) : HasDerivAt Eanti (E t) t := by
    have h1 : HasDerivAt (fun u : ℝ => (((a - b) * u : ℝ) : ℂ) * I)
        ((((a - b : ℝ) : ℂ)) * I) t := by
      have hof := ((hasDerivAt_id' t).const_mul (a - b)).ofReal_comp
      simpa using hof.mul_const I
    have h2 := (h1.cexp).div_const ((((a - b : ℝ) : ℂ)) * I)
    convert h2 using 1
    dsimp [E]
    exact (mul_div_cancel_right₀ _ hωI_ne).symm
  have hE_cont : Continuous E := by unfold E; fun_prop
  have hibp1 :
      crossKernel α T a b =
        -(1 / ((((a - b : ℝ) : ℂ)) * I)) *
          ∫ t : ℝ in a0..c0, (b2_Psi1 α T (a + b) t : ℂ) * E t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => (b2_Psi α T (a + b) t : ℂ)) (u' := fun t => (b2_Psi1 α T (a + b) t : ℂ))
      (v := Eanti) (v' := E) (a := a0) (b := c0)
      (fun t ht => (hPsi1 t (Set.uIcc_of_le ha0_le_c0 ▸ ht)).ofReal_comp)
      (fun t _ => hEanti t)
      ((Complex.continuous_ofReal.comp_continuousOn hPsi1_cont).intervalIntegrable_of_Icc ha0_le_c0)
      (hE_cont.continuousOn.intervalIntegrable_of_Icc ha0_le_c0)
    rw [hPsi_c, hPsi_a] at h
    simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at h
    have hck : crossKernel α T a b = ∫ t : ℝ in a0..c0, (b2_Psi α T (a + b) t : ℂ) * E t := rfl
    rw [hck, h]
    have hpull : (∫ t in a0..c0, (b2_Psi1 α T (a + b) t : ℂ) * Eanti t) =
        (1 / ((((a - b : ℝ) : ℂ)) * I)) *
          ∫ t in a0..c0, (b2_Psi1 α T (a + b) t : ℂ) * E t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [Eanti]; ring
    rw [hpull]; ring
  have hibp2 :
      (∫ t : ℝ in a0..c0, (b2_Psi1 α T (a + b) t : ℂ) * E t) =
        -(1 / ((((a - b : ℝ) : ℂ)) * I)) *
          ∫ t : ℝ in a0..c0, (b2_Psi2 α T (a + b) t : ℂ) * E t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => (b2_Psi1 α T (a + b) t : ℂ)) (u' := fun t => (b2_Psi2 α T (a + b) t : ℂ))
      (v := Eanti) (v' := E) (a := a0) (b := c0)
      (fun t ht => (hPsi2 t (Set.uIcc_of_le ha0_le_c0 ▸ ht)).ofReal_comp)
      (fun t _ => hEanti t)
      ((Complex.continuous_ofReal.comp_continuousOn hPsi2_cont).intervalIntegrable_of_Icc ha0_le_c0)
      (hE_cont.continuousOn.intervalIntegrable_of_Icc ha0_le_c0)
    rw [hPsi1_c, hPsi1_a] at h
    simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at h
    rw [h]
    have hpull : (∫ t in a0..c0, (b2_Psi2 α T (a + b) t : ℂ) * Eanti t) =
        (1 / ((((a - b : ℝ) : ℂ)) * I)) *
          ∫ t in a0..c0, (b2_Psi2 α T (a + b) t : ℂ) * E t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [Eanti]; ring
    rw [hpull]; ring
  have hPsi2_bd : ∀ t ∈ Set.uIoc a0 c0,
      ‖(b2_Psi2 α T (a + b) t : ℂ) * E t‖ ≤
        (3 * (Mk + 1) * 40) * (1 + 24 * Real.pi) ^ 2 * Real.exp (-(1 / (12 * Real.pi)) * (a + b) / T) := by
    intro t ht
    rw [Set.uIoc_of_le ha0_le_c0] at ht
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact b2_Psi2_abs_bound hMk hMk_bd hα0 hα1 hT hS ⟨ht.1.le, ht.2⟩
  have hint2 := intervalIntegral.norm_integral_le_of_norm_le_const hPsi2_bd
  rw [abs_of_pos hlen_pos] at hint2
  have hnorm_fac : ‖(-(1 / ((((a - b : ℝ) : ℂ)) * I))) * (-(1 / ((((a - b : ℝ) : ℂ)) * I)))‖ =
      1 / (a - b) ^ 2 := by
    rw [norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, one_div, ← mul_inv, ← sq, sq_abs, one_div]
  have hcomb : crossKernel α T a b =
      ((-(1 / ((((a - b : ℝ) : ℂ)) * I))) * (-(1 / ((((a - b : ℝ) : ℂ)) * I)))) *
        ∫ t : ℝ in a0..c0, (b2_Psi2 α T (a + b) t : ℂ) * E t := by
    rw [hibp1, hibp2]; ring
  have h1ab : 1 + (a - b) ^ 2 ≤ 2 * (a - b) ^ 2 := by
    have : 1 < (a - b) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a - b)]
    linarith
  rw [hcomb, norm_mul, hnorm_fac, le_div_iff₀ (by positivity : 0 < 1 + (a - b) ^ 2)]
  calc
    1 / (a - b) ^ 2 * ‖∫ t in a0..c0, (b2_Psi2 α T (a + b) t : ℂ) * E t‖ * (1 + (a - b) ^ 2)
        ≤ 1 / (a - b) ^ 2 *
            ((3 * (Mk + 1) * 40) * (1 + 24 * Real.pi) ^ 2 *
              Real.exp (-(1 / (12 * Real.pi)) * (a + b) / T) * (c0 - a0)) *
            (2 * (a - b) ^ 2) := by
          gcongr
    _ = (2 * (c0 - a0) * (3 * (Mk + 1) * 40) * (1 + 24 * Real.pi) ^ 2) *
          Real.exp (-(1 / (12 * Real.pi)) * (a + b) / T) := by
          have hab2 : (a - b) ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne
          field_simp [hab2]

theorem crossKernel_bound :
    ∃ CK cK : ℝ, 0 < CK ∧ 0 < cK ∧ ∀ (α T a b : ℝ),
      0 ≤ α → α ≤ 1 / 5 → 1 ≤ T → 0 ≤ a → 0 ≤ b →
      ‖crossKernel α T a b‖ ≤ CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2) := by
  obtain ⟨_, _, _, _, _, ⟨Mk, hMk, hMk_bd⟩⟩ := b2_kappaBump_C2
  obtain ⟨ha0, hb0, hbc⟩ := b2_endpoints_order
  let a0 := Real.log (53 / 100 : ℝ)
  let c0 := Real.log (3 : ℝ)
  have hlen_pos : 0 < c0 - a0 := by dsimp [a0, c0]; linarith
  let cK : ℝ := 1 / (12 * Real.pi)
  have hcK : 0 < cK := by dsimp [cK]; positivity
  let M_phi : ℝ := 3 * (Mk + 1) * 40
  let C_absorb : ℝ := (1 + 24 * Real.pi) ^ 2
  let CK : ℝ := max (2 * (c0 - a0) * 3) (2 * (c0 - a0) * M_phi * C_absorb) + 1
  refine ⟨CK, cK, by dsimp [CK]; positivity, hcK, ?_⟩
  intro α T a b hα0 hα1 hT ha hb
  have hT_pos : 0 < T := by linarith
  have hS : 0 ≤ a + b := by linarith
  by_cases hclose : |a - b| ≤ 1
  · have htriv := b2_crossKernel_triv hα0 hα1 hT ha hb
    have hden : 1 + (a - b) ^ 2 ≤ 2 := by
      have : (a - b) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (a - b)]
      linarith
    have hexp_mono : Real.exp (-(a + b) / (6 * Real.pi * T)) ≤ Real.exp (-cK * (a + b) / T) := by
      apply Real.exp_le_exp.mpr
      have heq : -cK * (a + b) / T = -(a + b) / (12 * Real.pi * T) := by dsimp [cK]; ring
      rw [heq]
      have h1 : (a + b) / (12 * Real.pi * T) ≤ (a + b) / (6 * Real.pi * T) :=
        div_le_div_of_nonneg_left hS (by positivity) (by nlinarith [Real.pi_pos])
      rw [neg_div, neg_div]
      linarith
    have hCK1 : 2 * (c0 - a0) * 3 ≤ CK := by
      dsimp [CK]; linarith [le_max_left (2 * (c0 - a0) * 3) (2 * (c0 - a0) * M_phi * C_absorb)]
    rw [le_div_iff₀ (by positivity : 0 < 1 + (a - b) ^ 2)]
    calc
      ‖crossKernel α T a b‖ * (1 + (a - b) ^ 2)
          ≤ ((c0 - a0) * 3 * Real.exp (-(a + b) / (6 * Real.pi * T))) * 2 :=
            mul_le_mul htriv hden (by positivity) (by positivity)
      _ = (2 * (c0 - a0) * 3) * Real.exp (-(a + b) / (6 * Real.pi * T)) := by ring
      _ ≤ CK * Real.exp (-cK * (a + b) / T) :=
            mul_le_mul hCK1 hexp_mono (Real.exp_pos _).le (by dsimp [CK]; positivity)
  · push Not at hclose
    have hlarge := b2_crossKernel_large_freq hMk hMk_bd hα0 hα1 hT ha hb hclose
    have hCK2 : 2 * (c0 - a0) * M_phi * C_absorb ≤ CK := by
      dsimp [CK]; linarith [le_max_right (2 * (c0 - a0) * 3) (2 * (c0 - a0) * M_phi * C_absorb)]
    calc
      ‖crossKernel α T a b‖
          ≤ (2 * (c0 - a0) * M_phi * C_absorb) * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2) :=
            hlarge
      _ ≤ CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2) := by
            gcongr

end

end KCDevAdd
