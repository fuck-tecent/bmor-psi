import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPoissonDualFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionRadFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionLocal2FI

/-!
# Smooth Angular Bumps and Global Lipschitz 1D/2D Riemann Sum Error Bounds (FI 1998)

Core building blocks for `TypeIIDispersion2DPoissonFI.lean`:
1. `ContDiff ℝ 2` regularity and explicit `C¹`/`C²` derivative bounds for `smoothStep`.
2. Smooth `2π`-periodic angular lower/upper bumps `angBumpLo` and `angBumpHi` sandwiching
   the first-quadrant sector indicator `1_{cos θ > 0, sin θ ≥ δ_ang}`, with integral gap
   `≤ 8 * η`, `|deriv| ≤ 4 / η`, and `|deriv (deriv _)| ≤ 20 / η^2`.
3. Global Lipschitz 1D and 2D Riemann sum error bounds (`riemann_sum_1d_lipschitz_err`,
   `riemann_sum_2d_lipschitz_err`) on arithmetic progressions / shifted subgrids of mesh `M`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: `C²` Regularity and Derivative Bounds for `smoothStep` -/

/-- Explicit first derivative of `smoothStep`. -/
noncomputable def smoothStepD1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if 1 ≤ u then 0
  else 30 * u ^ 2 * (1 - u) ^ 2

/-- Explicit second derivative of `smoothStep`. -/
noncomputable def smoothStepD2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if 1 ≤ u then 0
  else 60 * u * (1 - u) * (1 - 2 * u)

private lemma smoothStep_poly_val (u : ℝ) :
    u ^ 3 * (10 - 15 * u + 6 * u ^ 2) = 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by ring

lemma smoothStep_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : smoothStep u = 0 := by
  unfold smoothStep; exact ite_eq_left_iff.mpr (fun h => (h hu).elim)

lemma smoothStep_eq_one_of_ge {u : ℝ} (hu : 1 ≤ u) : smoothStep u = 1 := by
  unfold smoothStep
  have h1 : ¬ u ≤ 0 := by linarith
  rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), ite_eq_left_iff.mpr (fun h => (h hu).elim)]

lemma smoothStepD1_continuous : Continuous smoothStepD1 := by
  have h0 : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Iic 0) := continuousOn_const
  have hmid : ContinuousOn (fun u : ℝ => 30 * u ^ 2 * (1 - u) ^ 2) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun u : ℝ => 30 * u ^ 2 * (1 - u) ^ 2).continuousOn
  have h1 : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 1) := continuousOn_const
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu0
  · have hnb : smoothStepD1 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hu] with t ht
      unfold smoothStepD1; exact ite_eq_left_iff.mpr (fun h => (h ht.le).elim)
    exact continuousAt_const.congr hnb.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (Real.sqrt (ε / 30)), lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)), ?_⟩
    intro t ht
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, show smoothStepD1 0 = 0 by unfold smoothStepD1; norm_num, sub_zero]
    unfold smoothStepD1
    split_ifs with h1t h2t
    · simpa using hε
    · simpa using hε
    · have ht0 : 0 < t := lt_of_not_ge h1t
      have ht1 : t < 1 := lt_of_not_ge h2t
      have ht_lt : t < Real.sqrt (ε / 30) := by
        have hlt := lt_of_lt_of_le ht (min_le_right _ _)
        rwa [abs_of_pos ht0] at hlt
      have ht2 : t ^ 2 < ε / 30 := by
        have := (Real.lt_sqrt ht0.le).mp ht_lt
        simpa [sq] using this
      have h1mt : (1 - t) ^ 2 ≤ 1 := by nlinarith
      rw [abs_of_nonneg (by positivity)]
      nlinarith
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hnb : smoothStepD1 =ᶠ[nhds u] fun t => 30 * t ^ 2 * (1 - t) ^ 2 := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        unfold smoothStepD1
        have h1t : ¬ t ≤ 0 := not_le.mpr ht.1
        have h2t : ¬ 1 ≤ t := not_le.mpr ht.2
        simp [h1t, h2t]
      exact (by fun_prop : Continuous fun t : ℝ => 30 * t ^ 2 * (1 - t) ^ 2).continuousAt.congr hnb.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (Real.sqrt (ε / 30)), lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)), ?_⟩
      intro t ht
      rw [Real.dist_eq] at ht ⊢
      rw [show smoothStepD1 1 = 0 by unfold smoothStepD1; norm_num, sub_zero]
      unfold smoothStepD1
      split_ifs with h1t h2t
      · simpa using hε
      · simpa using hε
      · have ht0 : 0 < t := lt_of_not_ge h1t
        have ht1 : t < 1 := lt_of_not_ge h2t
        have h1mt_lt : 1 - t < Real.sqrt (ε / 30) := by
          have hlt := lt_of_lt_of_le ht (min_le_right _ _)
          rw [abs_sub_comm, abs_of_pos (by linarith)] at hlt
          exact hlt
        have h1mt2 : (1 - t) ^ 2 < ε / 30 := by
          have := (Real.lt_sqrt (by linarith : 0 ≤ 1 - t)).mp h1mt_lt
          simpa [sq] using this
        have ht2 : t ^ 2 ≤ 1 := by nlinarith
        rw [abs_of_nonneg (by positivity)]
        nlinarith
    · have hnb : smoothStepD1 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1] with t ht
        unfold smoothStepD1
        have h1t : ¬ t ≤ 0 := by linarith
        have h2t : 1 ≤ t := ht.le
        simp [h1t, h2t]
      exact continuousAt_const.congr hnb.symm

lemma smoothStepD2_continuous : Continuous smoothStepD2 := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu0
  · have hnb : smoothStepD2 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hu] with t ht
      unfold smoothStepD2; exact ite_eq_left_iff.mpr (fun h => (h ht.le).elim)
    exact continuousAt_const.congr hnb.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 60), lt_min (by norm_num) (by positivity), ?_⟩
    intro t ht
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, show smoothStepD2 0 = 0 by unfold smoothStepD2; norm_num, sub_zero]
    unfold smoothStepD2
    split_ifs with h1t h2t
    · simpa using hε
    · simpa using hε
    · have ht0 : 0 < t := lt_of_not_ge h1t
      have ht1 : t < 1 := lt_of_not_ge h2t
      have ht_lt : t < ε / 60 := by
        have hlt := lt_of_lt_of_le ht (min_le_right _ _)
        rwa [abs_of_pos ht0] at hlt
      have h1 : |60 * t * (1 - t) * (1 - 2 * t)| ≤ 60 * t := by
        have h1mt : |1 - t| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
        have h1m2t : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc |60 * t * (1 - t) * (1 - 2 * t)|
            = (60 * t) * |1 - t| * |1 - 2 * t| := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 60 * t)]
          _ ≤ (60 * t) * 1 * 1 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h1mt (by linarith)) h1m2t (abs_nonneg _) (by linarith)
          _ = 60 * t := by ring
      linarith
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hnb : smoothStepD2 =ᶠ[nhds u] fun t => 60 * t * (1 - t) * (1 - 2 * t) := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        unfold smoothStepD2
        have h1t : ¬ t ≤ 0 := not_le.mpr ht.1
        have h2t : ¬ 1 ≤ t := not_le.mpr ht.2
        simp [h1t, h2t]
      exact (by fun_prop : Continuous fun t : ℝ => 60 * t * (1 - t) * (1 - 2 * t)).continuousAt.congr hnb.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 60), lt_min (by norm_num) (by positivity), ?_⟩
      intro t ht
      rw [Real.dist_eq] at ht ⊢
      rw [show smoothStepD2 1 = 0 by unfold smoothStepD2; norm_num, sub_zero]
      unfold smoothStepD2
      split_ifs with h1t h2t
      · simpa using hε
      · simpa using hε
      · have ht0 : 0 < t := lt_of_not_ge h1t
        have ht1 : t < 1 := lt_of_not_ge h2t
        have h1mt_lt : 1 - t < ε / 60 := by
          have hlt := lt_of_lt_of_le ht (min_le_right _ _)
          rw [abs_sub_comm, abs_of_pos (by linarith)] at hlt
          exact hlt
        have h1 : |60 * t * (1 - t) * (1 - 2 * t)| ≤ 60 * (1 - t) := by
          have ht_le : |t| ≤ 1 := by rw [abs_of_pos ht0]; linarith
          have h1m2t : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          calc |60 * t * (1 - t) * (1 - 2 * t)|
              = (60 * (1 - t)) * |t| * |1 - 2 * t| := by
                have heq : 60 * t * (1 - t) * (1 - 2 * t) = (60 * (1 - t)) * t * (1 - 2 * t) := by ring
                rw [heq, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 60 * (1 - t))]
            _ ≤ (60 * (1 - t)) * 1 * 1 := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by linarith)) h1m2t (abs_nonneg _) (by linarith)
            _ = 60 * (1 - t) := by ring
        linarith
    · have hnb : smoothStepD2 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1] with t ht
        unfold smoothStepD2
        have h1t : ¬ t ≤ 0 := by linarith
        have h2t : 1 ≤ t := ht.le
        simp [h1t, h2t]
      exact continuousAt_const.congr hnb.symm

lemma hasDerivAt_smoothStep (u : ℝ) : HasDerivAt smoothStep (smoothStepD1 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu0
  · have hnb : smoothStep =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hu] with t ht; exact smoothStep_eq_zero_of_le ht.le
    have hd : smoothStepD1 u = 0 := by
      unfold smoothStepD1; exact ite_eq_left_iff.mpr (fun h => (h hu.le).elim)
    rw [hd]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hnb
  · rw [show smoothStepD1 0 = 0 by unfold smoothStepD1; norm_num]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∩ {0}ᶜ ∩ Set.Ioo (-(Real.sqrt (ε / 16))) (Real.sqrt (ε / 16)),
      Filter.inter_mem
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) self_mem_nhdsWithin)
        (nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity)))
          (Real.sqrt_pos.mpr (by positivity)))), ?_⟩
    intro t ht
    rcases ht with ⟨⟨⟨ht_lo, ht_hi⟩, ht0⟩, ht_sq_lo, ht_sq_hi⟩
    rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add, smoothStep_eq_zero_of_le le_rfl, sub_zero]
    by_cases htle : t ≤ 0
    · rw [smoothStep_eq_zero_of_le htle, mul_zero, abs_zero]; exact hε
    · have ht_pos : 0 < t := lt_of_not_ge htle
      have ht_lt1 : t < 1 := by linarith
      have hval : smoothStep t = t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by
        unfold smoothStep; simp [htle, not_le.mpr ht_lt1]
      rw [hval]
      have hsimp : t⁻¹ * (t ^ 3 * (10 - 15 * t + 6 * t ^ 2)) = t ^ 2 * (10 - 15 * t + 6 * t ^ 2) := by
        field_simp [ht_pos.ne']
      rw [hsimp]
      have hpoly_le : |10 - 15 * t + 6 * t ^ 2| ≤ 16 := by
        rw [abs_le]; constructor <;> nlinarith
      have ht2_lt : t ^ 2 < ε / 16 := by
        have := (Real.lt_sqrt ht_pos.le).mp ht_sq_hi
        simpa [sq] using this
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      nlinarith
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hnb : smoothStep =ᶠ[nhds u] fun t => t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        unfold smoothStep; simp [not_le.mpr ht.1, not_le.mpr ht.2]
      have hd : smoothStepD1 u = 30 * u ^ 2 * (1 - u) ^ 2 := by
        unfold smoothStepD1; simp [not_le.mpr hu0, not_le.mpr hu1]
      rw [hd]
      have hpoly : HasDerivAt (fun t : ℝ => t ^ 3 * (10 - 15 * t + 6 * t ^ 2))
          (30 * u ^ 2 * (1 - u) ^ 2) u := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by
          simpa using hasDerivAt_pow 3 u
        have h2 : HasDerivAt (fun t : ℝ => 10 - 15 * t + 6 * t ^ 2) (-15 + 12 * u) u := by
          have ha : HasDerivAt (fun t : ℝ => (10 : ℝ) - 15 * t) (0 - 15 * 1) u :=
            (hasDerivAt_const u 10).sub ((hasDerivAt_id u).const_mul 15)
          have hb : HasDerivAt (fun t : ℝ => 6 * t ^ 2) (6 * (2 * u ^ 1)) u :=
            (hasDerivAt_pow 2 u).const_mul 6
          convert ha.add hb using 1; ring
        convert h1.mul h2 using 1; ring
      exact hpoly.congr_of_eventuallyEq hnb
    · rw [show smoothStepD1 1 = 0 by unfold smoothStepD1; norm_num]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∩ {0}ᶜ ∩ Set.Ioo (-(Real.sqrt (ε / 10))) (Real.sqrt (ε / 10)),
        Filter.inter_mem
          (Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) self_mem_nhdsWithin)
          (nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity)))
            (Real.sqrt_pos.mpr (by positivity)))), ?_⟩
      intro t ht
      rcases ht with ⟨⟨⟨ht_lo, ht_hi⟩, ht0⟩, ht_sq_lo, ht_sq_hi⟩
      rw [Real.dist_eq, sub_zero, smul_eq_mul, smoothStep_eq_one_of_ge le_rfl]
      by_cases htge : 0 ≤ t
      · rw [smoothStep_eq_one_of_ge (by linarith), sub_self, mul_zero, abs_zero]; exact hε
      · have ht_neg : t < 0 := lt_of_not_ge htge
        have h1pt_pos : 0 < 1 + t := by linarith
        have h1pt_lt1 : 1 + t < 1 := by linarith
        have hval : smoothStep (1 + t) = (1 + t) ^ 3 * (10 - 15 * (1 + t) + 6 * (1 + t) ^ 2) := by
          unfold smoothStep; simp [not_le.mpr h1pt_pos, not_le.mpr h1pt_lt1]
        rw [hval]
        have hfact : (1 + t) ^ 3 * (10 - 15 * (1 + t) + 6 * (1 + t) ^ 2) - 1 =
            t ^ 3 * (10 + 15 * t + 6 * t ^ 2) := by ring
        rw [hfact]
        have hsimp : t⁻¹ * (t ^ 3 * (10 + 15 * t + 6 * t ^ 2)) = t ^ 2 * (10 + 15 * t + 6 * t ^ 2) := by
          field_simp [ht_neg.ne]
        rw [hsimp]
        have hpoly_le : |10 + 15 * t + 6 * t ^ 2| ≤ 10 := by
          rw [abs_le]; constructor <;> nlinarith
        have ht2_lt : t ^ 2 < ε / 10 := by
          have habs : |t| < Real.sqrt (ε / 10) := abs_lt.mpr ⟨ht_sq_lo, ht_sq_hi⟩
          have := (Real.lt_sqrt (abs_nonneg t)).mp habs
          simpa [sq, sq_abs] using this
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        nlinarith
    · have hnb : smoothStep =ᶠ[nhds u] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1] with t ht; exact smoothStep_eq_one_of_ge ht.le
      have hd : smoothStepD1 u = 0 := by
        unfold smoothStepD1; simp [show ¬ u ≤ 0 by linarith, hu1.le]
      rw [hd]; exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hnb

lemma hasDerivAt_smoothStepD1 (u : ℝ) : HasDerivAt smoothStepD1 (smoothStepD2 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu0
  · have hnb : smoothStepD1 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hu] with t ht
      unfold smoothStepD1; exact ite_eq_left_iff.mpr (fun h => (h ht.le).elim)
    have hd : smoothStepD2 u = 0 := by
      unfold smoothStepD2; exact ite_eq_left_iff.mpr (fun h => (h hu.le).elim)
    rw [hd]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hnb
  · rw [show smoothStepD2 0 = 0 by unfold smoothStepD2; norm_num]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∩ {0}ᶜ ∩ Set.Ioo (-(ε / 30)) (ε / 30),
      Filter.inter_mem
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) self_mem_nhdsWithin)
        (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))), ?_⟩
    intro t ht
    rcases ht with ⟨⟨⟨_, ht_hi⟩, _⟩, _, ht_lt⟩
    rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add,
      show smoothStepD1 0 = 0 by unfold smoothStepD1; norm_num, sub_zero]
    by_cases htle : t ≤ 0
    · rw [show smoothStepD1 t = 0 by unfold smoothStepD1; exact ite_eq_left_iff.mpr (fun h => (h htle).elim),
        mul_zero, abs_zero]
      exact hε
    · have ht_pos : 0 < t := lt_of_not_ge htle
      have ht_lt1 : t < 1 := by linarith
      have hval : smoothStepD1 t = 30 * t ^ 2 * (1 - t) ^ 2 := by
        unfold smoothStepD1; simp [htle, not_le.mpr ht_lt1]
      rw [hval]
      have hsimp : t⁻¹ * (30 * t ^ 2 * (1 - t) ^ 2) = 30 * t * (1 - t) ^ 2 := by
        field_simp [ht_pos.ne']
      rw [hsimp, abs_of_nonneg (by positivity)]
      have h1mt : (1 - t) ^ 2 ≤ 1 := by nlinarith
      nlinarith
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hnb : smoothStepD1 =ᶠ[nhds u] fun t => 30 * t ^ 2 * (1 - t) ^ 2 := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        unfold smoothStepD1; simp [not_le.mpr ht.1, not_le.mpr ht.2]
      have hd : smoothStepD2 u = 60 * u * (1 - u) * (1 - 2 * u) := by
        unfold smoothStepD2; simp [not_le.mpr hu0, not_le.mpr hu1]
      rw [hd]
      have hpoly : HasDerivAt (fun t : ℝ => 30 * t ^ 2 * (1 - t) ^ 2)
          (60 * u * (1 - u) * (1 - 2 * u)) u := by
        have h1 : HasDerivAt (fun t : ℝ => 30 * t ^ 2) (30 * (2 * u ^ 1)) u :=
          (hasDerivAt_pow 2 u).const_mul 30
        have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - u) ^ 1 * (0 - 1)) u :=
          ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).pow 2
        convert h1.mul h2 using 1; ring
      exact hpoly.congr_of_eventuallyEq hnb
    · rw [show smoothStepD2 1 = 0 by unfold smoothStepD2; norm_num]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∩ {0}ᶜ ∩ Set.Ioo (-(ε / 30)) (ε / 30),
        Filter.inter_mem
          (Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) self_mem_nhdsWithin)
          (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))), ?_⟩
      intro t ht
      rcases ht with ⟨⟨⟨ht_lo, _⟩, _⟩, ht_gt, _⟩
      rw [Real.dist_eq, sub_zero, smul_eq_mul,
        show smoothStepD1 1 = 0 by unfold smoothStepD1; norm_num, sub_zero]
      by_cases htge : 0 ≤ t
      · rw [show smoothStepD1 (1 + t) = 0 by unfold smoothStepD1; simp [show ¬ 1 + t ≤ 0 by linarith, show (1 : ℝ) ≤ 1 + t by linarith],
          mul_zero, abs_zero]
        exact hε
      · have ht_neg : t < 0 := lt_of_not_ge htge
        have h1pt_pos : 0 < 1 + t := by linarith
        have h1pt_lt1 : 1 + t < 1 := by linarith
        have hval : smoothStepD1 (1 + t) = 30 * (1 + t) ^ 2 * (1 - (1 + t)) ^ 2 := by
          unfold smoothStepD1; simp [not_le.mpr h1pt_pos, not_le.mpr h1pt_lt1]
        rw [hval]
        have hsimp : t⁻¹ * (30 * (1 + t) ^ 2 * (1 - (1 + t)) ^ 2) = 30 * t * (1 + t) ^ 2 := by
          field_simp [ht_neg.ne]; ring
        rw [hsimp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30),
          abs_of_neg ht_neg, abs_of_nonneg (sq_nonneg _)]
        have h1pt2 : (1 + t) ^ 2 ≤ 1 := by nlinarith
        nlinarith
    · have hnb : smoothStepD1 =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1] with t ht
        unfold smoothStepD1; simp [show ¬ t ≤ 0 by linarith, ht.le]
      have hd : smoothStepD2 u = 0 := by
        unfold smoothStepD2; simp [show ¬ u ≤ 0 by linarith, hu1.le]
      rw [hd]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hnb

lemma deriv_smoothStep : deriv smoothStep = smoothStepD1 := by
  ext u; exact (hasDerivAt_smoothStep u).deriv

lemma deriv_smoothStepD1 : deriv smoothStepD1 = smoothStepD2 := by
  ext u; exact (hasDerivAt_smoothStepD1 u).deriv

lemma contDiff_smoothStep : ContDiff ℝ 2 smoothStep := by
  have h2eq : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  rw [h2eq, contDiff_succ_iff_deriv]
  refine ⟨fun u => (hasDerivAt_smoothStep u).differentiableAt, by simp, ?_⟩
  rw [deriv_smoothStep, contDiff_one_iff_deriv]
  exact ⟨fun u => (hasDerivAt_smoothStepD1 u).differentiableAt,
    by rw [deriv_smoothStepD1]; exact smoothStepD2_continuous⟩

lemma abs_smoothStepD1_le (u : ℝ) : |smoothStepD1 u| ≤ 15 / 8 := by
  unfold smoothStepD1
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hu0 : 0 < u := lt_of_not_ge h1
    have hu1 : u < 1 := lt_of_not_ge h2
    rw [abs_of_nonneg (by positivity)]
    have hq : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hq2 : u ^ 2 * (1 - u) ^ 2 ≤ 1 / 16 := by
      have : u ^ 2 * (1 - u) ^ 2 = (u * (1 - u)) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg hu0.le (by linarith : 0 ≤ 1 - u)]
    linarith

lemma abs_smoothStepD2_le (u : ℝ) : |smoothStepD2 u| ≤ 6 := by
  unfold smoothStepD2
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hu0 : 0 < u := lt_of_not_ge h1
    have hu1 : u < 1 := lt_of_not_ge h2
    set t := 2 * u - 1
    have ht_lo : -1 ≤ t := by dsimp only [t]; linarith
    have ht_hi : t ≤ 1 := by dsimp only [t]; linarith
    have hval : 60 * u * (1 - u) * (1 - 2 * u) = -15 * t * (1 - t ^ 2) := by
      dsimp only [t]; ring
    rw [hval]
    have hsq : (-15 * t * (1 - t ^ 2)) ^ 2 ≤ 6 ^ 2 := by
      have hdiff : (4 : ℝ) / 25 - t ^ 2 * (1 - t ^ 2) ^ 2 =
          8 / 675 + (t ^ 2 - 1 / 3) ^ 2 * (4 / 3 - t ^ 2) := by ring
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith
      have hnn : 0 ≤ (t ^ 2 - 1 / 3) ^ 2 * (4 / 3 - t ^ 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hbound : t ^ 2 * (1 - t ^ 2) ^ 2 ≤ 4 / 25 := by linarith
      have heq : (-15 * t * (1 - t ^ 2)) ^ 2 = 225 * (t ^ 2 * (1 - t ^ 2) ^ 2) := by ring
      linarith
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (-15 * t * (1 - t ^ 2))]

/-! ### Section 2: Smooth `2π`-Periodic Angular Bumps `angBumpLo` and `angBumpHi` -/

/-- Smooth `C²` `2π`-periodic lower angular bump supported inside `{cos θ > 0 ∧ sin θ ≥ δ_ang}`. -/
noncomputable def angBumpLo (η δ_ang θ : ℝ) : ℝ :=
  smoothStep (Real.cos θ / η) * smoothStep ((Real.sin θ - δ_ang) / η)

/-- Smooth `C²` `2π`-periodic upper angular bump dominating `1_{cos θ > 0 ∧ sin θ ≥ δ_ang}`. -/
noncomputable def angBumpHi (η δ_ang θ : ℝ) : ℝ :=
  smoothStep ((Real.cos θ + η) / η) * smoothStep ((Real.sin θ - (δ_ang - η)) / η)

lemma angBumpLo_periodic (η δ_ang : ℝ) : Function.Periodic (angBumpLo η δ_ang) (2 * Real.pi) := by
  intro θ; unfold angBumpLo; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma angBumpHi_periodic (η δ_ang : ℝ) : Function.Periodic (angBumpHi η δ_ang) (2 * Real.pi) := by
  intro θ; unfold angBumpHi; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma angBumpLo_nonneg (η δ_ang θ : ℝ) : 0 ≤ angBumpLo η δ_ang θ :=
  mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _)

lemma angBumpHi_nonneg (η δ_ang θ : ℝ) : 0 ≤ angBumpHi η δ_ang θ :=
  mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _)

lemma angBumpLo_le_one (η δ_ang θ : ℝ) : angBumpLo η δ_ang θ ≤ 1 := by
  unfold angBumpLo
  calc smoothStep (Real.cos θ / η) * smoothStep ((Real.sin θ - δ_ang) / η)
      ≤ 1 * 1 := mul_le_mul (smoothStep_le_one _) (smoothStep_le_one _) (smoothStep_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma angBumpHi_le_one (η δ_ang θ : ℝ) : angBumpHi η δ_ang θ ≤ 1 := by
  unfold angBumpHi
  calc smoothStep ((Real.cos θ + η) / η) * smoothStep ((Real.sin θ - (δ_ang - η)) / η)
      ≤ 1 * 1 := mul_le_mul (smoothStep_le_one _) (smoothStep_le_one _) (smoothStep_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma angBumpLo_le_indicator {η δ_ang : ℝ} (hη : 0 < η) (θ : ℝ) :
    angBumpLo η δ_ang θ ≤ if 0 < Real.cos θ ∧ δ_ang ≤ Real.sin θ then (1 : ℝ) else 0 := by
  split_ifs with h
  · exact angBumpLo_le_one η δ_ang θ
  · unfold angBumpLo
    by_cases hc : 0 < Real.cos θ
    · have hs : Real.sin θ < δ_ang := lt_of_not_ge (fun hs => h ⟨hc, hs⟩)
      have harg : (Real.sin θ - δ_ang) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      rw [smoothStep_eq_zero_of_le harg, mul_zero]
    · have harg : Real.cos θ / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hη.le
      rw [smoothStep_eq_zero_of_le harg, zero_mul]

lemma indicator_le_angBumpHi {η δ_ang : ℝ} (hη : 0 < η) (θ : ℝ) :
    (if 0 < Real.cos θ ∧ δ_ang ≤ Real.sin θ then (1 : ℝ) else 0) ≤ angBumpHi η δ_ang θ := by
  split_ifs with h
  · unfold angBumpHi
    have h1 : 1 ≤ (Real.cos θ + η) / η := (one_le_div hη).mpr (by linarith [h.1])
    have h2 : 1 ≤ (Real.sin θ - (δ_ang - η)) / η := (one_le_div hη).mpr (by linarith [h.2])
    rw [smoothStep_eq_one_of_ge h1, smoothStep_eq_one_of_ge h2, mul_one]
  · exact angBumpHi_nonneg η δ_ang θ

lemma angBumpLo_le_angBumpHi {η δ_ang : ℝ} (hη : 0 < η) (θ : ℝ) :
    angBumpLo η δ_ang θ ≤ angBumpHi η δ_ang θ :=
  (angBumpLo_le_indicator hη θ).trans (indicator_le_angBumpHi hη θ)

lemma angBumpHi_eq_zero_of_sin_lt {η δ_ang θ : ℝ} (hη : 0 < η) (hη_le : η ≤ δ_ang / 4)
    (hsin : Real.sin θ < δ_ang / 2) : angBumpHi η δ_ang θ = 0 := by
  unfold angBumpHi
  have harg : (Real.sin θ - (δ_ang - η)) / η ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [smoothStep_eq_zero_of_le harg, mul_zero]

lemma angBumpHi_eq_zero_of_cos_lt {η δ_ang θ : ℝ} (hη : 0 < η)
    (hcos : Real.cos θ < -2 * η) : angBumpHi η δ_ang θ = 0 := by
  unfold angBumpHi
  have harg : (Real.cos θ + η) / η ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [smoothStep_eq_zero_of_le harg, zero_mul]

/-- General `C²` regularity and derivative bounds for `g(θ) = smoothStep((cos θ + c₁)/η) * smoothStep((sin θ - c₂)/η)`. -/
private lemma smoothTrigProd_contDiff_and_derivs {η c₁ c₂ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) :
    let g := fun θ : ℝ => smoothStep ((Real.cos θ + c₁) / η) * smoothStep ((Real.sin θ - c₂) / η)
    ContDiff ℝ 2 g ∧
    (∀ θ, |deriv g θ| ≤ 4 / η) ∧
    (∀ θ, |deriv (deriv g) θ| ≤ 20 / η ^ 2) := by
  intro g
  set a : ℝ → ℝ := fun θ => (Real.cos θ + c₁) / η
  set b : ℝ → ℝ := fun θ => (Real.sin θ - c₂) / η
  have ha_cd : ContDiff ℝ 2 a := ((Real.contDiff_cos.of_le le_top).add contDiff_const).div_const η
  have hb_cd : ContDiff ℝ 2 b := ((Real.contDiff_sin.of_le le_top).sub contDiff_const).div_const η
  have hcd : ContDiff ℝ 2 g :=
    (contDiff_smoothStep.comp ha_cd).mul (contDiff_smoothStep.comp hb_cd)
  have hda : ∀ θ, HasDerivAt a (-Real.sin θ / η) θ := by
    intro θ
    have h1 := ((Real.hasDerivAt_cos θ).add_const c₁).div_const η
    exact h1
  have hdb : ∀ θ, HasDerivAt b (Real.cos θ / η) θ := by
    intro θ
    have h1 := ((Real.hasDerivAt_sin θ).sub_const c₂).div_const η
    exact h1
  have hdg : ∀ θ, HasDerivAt g
      (smoothStepD1 (a θ) * (-Real.sin θ / η) * smoothStep (b θ) +
       smoothStep (a θ) * (smoothStepD1 (b θ) * (Real.cos θ / η))) θ := by
    intro θ
    have h1 := (hasDerivAt_smoothStep (a θ)).comp θ (hda θ)
    have h2 := (hasDerivAt_smoothStep (b θ)).comp θ (hdb θ)
    exact h1.mul h2
  have hderiv_eq : deriv g = fun θ =>
      smoothStepD1 (a θ) * (-Real.sin θ / η) * smoothStep (b θ) +
      smoothStep (a θ) * (smoothStepD1 (b θ) * (Real.cos θ / η)) := by
    ext θ; exact (hdg θ).deriv
  have hd1_bound : ∀ θ, |deriv g θ| ≤ 4 / η := by
    intro θ
    rw [hderiv_eq]
    have hs1 : |smoothStepD1 (a θ)| ≤ 15 / 8 := abs_smoothStepD1_le _
    have hs2 : |smoothStepD1 (b θ)| ≤ 15 / 8 := abs_smoothStepD1_le _
    have ha1 : |smoothStep (a θ)| ≤ 1 := by
      rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _
    have hb1 : |smoothStep (b θ)| ≤ 1 := by
      rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _
    have hsin : |-Real.sin θ / η| ≤ 1 / η := by
      rw [abs_div, abs_neg, abs_of_pos hη]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) hη.le
    have hcos : |Real.cos θ / η| ≤ 1 / η := by
      rw [abs_div, abs_of_pos hη]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) hη.le
    have ht1 : |smoothStepD1 (a θ) * (-Real.sin θ / η) * smoothStep (b θ)| ≤ (15 / 8) * (1 / η) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (15 / 8) * (1 / η) * 1 :=
            mul_le_mul (mul_le_mul hs1 hsin (abs_nonneg _) (by norm_num)) hb1 (abs_nonneg _) (by positivity)
        _ = (15 / 8) * (1 / η) := mul_one _
    have ht2 : |smoothStep (a θ) * (smoothStepD1 (b θ) * (Real.cos θ / η))| ≤ (15 / 8) * (1 / η) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * ((15 / 8) * (1 / η)) :=
            mul_le_mul ha1 (mul_le_mul hs2 hcos (abs_nonneg _) (by norm_num))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = (15 / 8) * (1 / η) := one_mul _
    calc |smoothStepD1 (a θ) * (-Real.sin θ / η) * smoothStep (b θ) +
          smoothStep (a θ) * (smoothStepD1 (b θ) * (Real.cos θ / η))|
        ≤ |smoothStepD1 (a θ) * (-Real.sin θ / η) * smoothStep (b θ)| +
          |smoothStep (a θ) * (smoothStepD1 (b θ) * (Real.cos θ / η))| := abs_add_le _ _
      _ ≤ (15 / 8) * (1 / η) + (15 / 8) * (1 / η) := by linarith
      _ ≤ 4 / η := by
          have : (0 : ℝ) < 1 / η := by positivity
          have heq : 4 / η = 4 * (1 / η) := by ring
          linarith
  have hd2_bound : ∀ θ, |deriv (deriv g) θ| ≤ 20 / η ^ 2 := by
    intro θ
    rw [hderiv_eq]
    have hda_s : HasDerivAt (fun t => smoothStep (a t)) (smoothStepD1 (a θ) * (-Real.sin θ / η)) θ :=
      (hasDerivAt_smoothStep (a θ)).comp θ (hda θ)
    have hdb_s : HasDerivAt (fun t => smoothStep (b t)) (smoothStepD1 (b θ) * (Real.cos θ / η)) θ :=
      (hasDerivAt_smoothStep (b θ)).comp θ (hdb θ)
    have hda1 : HasDerivAt (fun t => smoothStepD1 (a t)) (smoothStepD2 (a θ) * (-Real.sin θ / η)) θ :=
      (hasDerivAt_smoothStepD1 (a θ)).comp θ (hda θ)
    have hdb1 : HasDerivAt (fun t => smoothStepD1 (b t)) (smoothStepD2 (b θ) * (Real.cos θ / η)) θ :=
      (hasDerivAt_smoothStepD1 (b θ)).comp θ (hdb θ)
    have hdsin : HasDerivAt (fun t => -Real.sin t / η) (-Real.cos θ / η) θ :=
      ((Real.hasDerivAt_sin θ).neg).div_const η
    have hdcos : HasDerivAt (fun t => Real.cos t / η) (-Real.sin θ / η) θ :=
      (Real.hasDerivAt_cos θ).div_const η
    have hterm1 := (hda1.fun_mul hdsin).fun_mul hdb_s
    have hterm2 := hda_s.fun_mul (hdb1.fun_mul hdcos)
    have hfull := hterm1.fun_add hterm2
    rw [hfull.deriv]
    have hrearr :
        ((smoothStepD2 (a θ) * (-Real.sin θ / η) * (-Real.sin θ / η) +
          smoothStepD1 (a θ) * (-Real.cos θ / η)) * smoothStep (b θ) +
          smoothStepD1 (a θ) * (-Real.sin θ / η) * (smoothStepD1 (b θ) * (Real.cos θ / η))) +
        (smoothStepD1 (a θ) * (-Real.sin θ / η) * (smoothStepD1 (b θ) * (Real.cos θ / η)) +
          smoothStep (a θ) * (smoothStepD2 (b θ) * (Real.cos θ / η) * (Real.cos θ / η) +
          smoothStepD1 (b θ) * (-Real.sin θ / η))) =
        (smoothStepD2 (a θ) * smoothStep (b θ) * (Real.sin θ) ^ 2 +
          smoothStep (a θ) * smoothStepD2 (b θ) * (Real.cos θ) ^ 2) / η ^ 2 -
        (smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ +
          smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ) / η -
        2 * smoothStepD1 (a θ) * smoothStepD1 (b θ) * (Real.sin θ * Real.cos θ) / η ^ 2 := by
      field_simp [hη.ne']; ring
    rw [hrearr]
    have ha1 : |smoothStep (a θ)| ≤ 1 := by rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _
    have hb1 : |smoothStep (b θ)| ≤ 1 := by rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _
    have hd1a : |smoothStepD1 (a θ)| ≤ 15 / 8 := abs_smoothStepD1_le _
    have hd1b : |smoothStepD1 (b θ)| ≤ 15 / 8 := abs_smoothStepD1_le _
    have hd2a : |smoothStepD2 (a θ)| ≤ 6 := abs_smoothStepD2_le _
    have hd2b : |smoothStepD2 (b θ)| ≤ 6 := abs_smoothStepD2_le _
    have hA : |(smoothStepD2 (a θ) * smoothStep (b θ) * (Real.sin θ) ^ 2 +
        smoothStep (a θ) * smoothStepD2 (b θ) * (Real.cos θ) ^ 2) / η ^ 2| ≤ 6 / η ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hη)]
      apply div_le_div_of_nonneg_right _ (sq_nonneg η)
      have h1 : |smoothStepD2 (a θ) * smoothStep (b θ) * (Real.sin θ) ^ 2| ≤ 6 * (Real.sin θ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
        calc _ ≤ (6 * 1) * (Real.sin θ) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hd2a hb1 (abs_nonneg _) (by norm_num)) (sq_nonneg _)
          _ = 6 * (Real.sin θ) ^ 2 := by ring
      have h2 : |smoothStep (a θ) * smoothStepD2 (b θ) * (Real.cos θ) ^ 2| ≤ 6 * (Real.cos θ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
        calc _ ≤ (1 * 6) * (Real.cos θ) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul ha1 hd2b (abs_nonneg _) zero_le_one) (sq_nonneg _)
          _ = 6 * (Real.cos θ) ^ 2 := by ring
      calc _ ≤ |smoothStepD2 (a θ) * smoothStep (b θ) * (Real.sin θ) ^ 2| +
            |smoothStep (a θ) * smoothStepD2 (b θ) * (Real.cos θ) ^ 2| := abs_add_le _ _
        _ ≤ 6 * (Real.sin θ) ^ 2 + 6 * (Real.cos θ) ^ 2 := by linarith
        _ = 6 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by ring
        _ = 6 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hB : |(smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ +
        smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ) / η| ≤ 4 / η ^ 2 := by
      rw [abs_div, abs_of_pos hη]
      have h1 : |smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ| ≤ 15 / 8 := by
        rw [abs_mul, abs_mul]
        calc _ ≤ ((15 / 8) * 1) * 1 :=
              mul_le_mul (mul_le_mul hd1a hb1 (abs_nonneg _) (by norm_num)) (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
          _ = 15 / 8 := by ring
      have h2 : |smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ| ≤ 15 / 8 := by
        rw [abs_mul, abs_mul]
        calc _ ≤ (1 * (15 / 8)) * 1 :=
              mul_le_mul (mul_le_mul ha1 hd1b (abs_nonneg _) zero_le_one) (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
          _ = 15 / 8 := by ring
      have hnum : |smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ +
          smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ| ≤ 4 := by
        linarith [abs_add_le (smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ)
          (smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ)]
      have hη_le1 : η ≤ 1 := by linarith
      calc _ ≤ 4 / η := div_le_div_of_nonneg_right hnum hη.le
        _ ≤ 4 / η ^ 2 := by
            rw [div_le_div_iff₀ hη (sq_pos_of_pos hη)]
            nlinarith
    have hC : |2 * smoothStepD1 (a θ) * smoothStepD1 (b θ) * (Real.sin θ * Real.cos θ) / η ^ 2| ≤
        10 / η ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hη)]
      apply div_le_div_of_nonneg_right _ (sq_nonneg η)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsc : |Real.sin θ| * |Real.cos θ| ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc 2 * |smoothStepD1 (a θ)| * |smoothStepD1 (b θ)| * (|Real.sin θ| * |Real.cos θ|)
          ≤ 2 * (15 / 8) * (15 / 8) * 1 := by
            have h12 := mul_le_mul hd1a hd1b (abs_nonneg _) (by norm_num)
            have h12' : 2 * |smoothStepD1 (a θ)| * |smoothStepD1 (b θ)| ≤ 2 * (15 / 8) * (15 / 8) := by
              nlinarith
            exact mul_le_mul h12' hsc (by positivity) (by norm_num)
        _ ≤ 10 := by norm_num
    have htri1 := abs_sub ((smoothStepD2 (a θ) * smoothStep (b θ) * (Real.sin θ) ^ 2 +
        smoothStep (a θ) * smoothStepD2 (b θ) * (Real.cos θ) ^ 2) / η ^ 2 -
        (smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ +
        smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ) / η)
      (2 * smoothStepD1 (a θ) * smoothStepD1 (b θ) * (Real.sin θ * Real.cos θ) / η ^ 2)
    have htri2 := abs_sub ((smoothStepD2 (a θ) * smoothStep (b θ) * (Real.sin θ) ^ 2 +
        smoothStep (a θ) * smoothStepD2 (b θ) * (Real.cos θ) ^ 2) / η ^ 2)
      ((smoothStepD1 (a θ) * smoothStep (b θ) * Real.cos θ +
        smoothStep (a θ) * smoothStepD1 (b θ) * Real.sin θ) / η)
    have hsum : 6 / η ^ 2 + 4 / η ^ 2 + 10 / η ^ 2 = 20 / η ^ 2 := by ring
    linarith
  exact ⟨hcd, hd1_bound, hd2_bound⟩

lemma angBumpLo_contDiff {η δ_ang : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) :
    ContDiff ℝ 2 (angBumpLo η δ_ang) := by
  have hfun : angBumpLo η δ_ang =
      fun θ => smoothStep ((Real.cos θ + 0) / η) * smoothStep ((Real.sin θ - δ_ang) / η) := by
    ext θ; simp [angBumpLo]
  rw [hfun]
  exact (smoothTrigProd_contDiff_and_derivs (c₁ := 0) (c₂ := δ_ang) hη hη1).1

lemma angBumpHi_contDiff {η δ_ang : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) :
    ContDiff ℝ 2 (angBumpHi η δ_ang) :=
  (smoothTrigProd_contDiff_and_derivs (c₁ := η) (c₂ := δ_ang - η) hη hη1).1

lemma angBumpLo_deriv_le {η δ_ang : ℝ} (_hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4) (θ : ℝ) :
    |deriv (angBumpLo η δ_ang) θ| ≤ 4 / η := by
  have hfun : angBumpLo η δ_ang =
      fun θ => smoothStep ((Real.cos θ + 0) / η) * smoothStep ((Real.sin θ - δ_ang) / η) := by
    ext θ; simp [angBumpLo]
  rw [hfun]
  exact (smoothTrigProd_contDiff_and_derivs (c₁ := 0) (c₂ := δ_ang) hη (by linarith)).2.1 θ

lemma angBumpHi_deriv_le {η δ_ang : ℝ} (_hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4) (θ : ℝ) :
    |deriv (angBumpHi η δ_ang) θ| ≤ 4 / η :=
  (smoothTrigProd_contDiff_and_derivs (c₁ := η) (c₂ := δ_ang - η) hη (by linarith)).2.1 θ

lemma angBumpLo_deriv2_le {η δ_ang : ℝ} (_hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4) (θ : ℝ) :
    |deriv (deriv (angBumpLo η δ_ang)) θ| ≤ 20 / η ^ 2 := by
  have hfun : angBumpLo η δ_ang =
      fun θ => smoothStep ((Real.cos θ + 0) / η) * smoothStep ((Real.sin θ - δ_ang) / η) := by
    ext θ; simp [angBumpLo]
  rw [hfun]
  exact (smoothTrigProd_contDiff_and_derivs (c₁ := 0) (c₂ := δ_ang) hη (by linarith)).2.2 θ

lemma angBumpHi_deriv2_le {η δ_ang : ℝ} (_hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4) (θ : ℝ) :
    |deriv (deriv (angBumpHi η δ_ang)) θ| ≤ 20 / η ^ 2 :=
  (smoothTrigProd_contDiff_and_derivs (c₁ := η) (c₂ := δ_ang - η) hη (by linarith)).2.2 θ

/-- Integral of `angBumpHi - angBumpLo` over `[0, 2π]` is at most `8 * η`. -/
theorem integral_angBumpHi_sub_angBumpLo_le {η δ_ang : ℝ}
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) ≤ 8 * η := by
  have hη_le : η ≤ 1 / 16 := by linarith
  have hcont : Continuous (fun θ => angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) :=
    (angBumpHi_contDiff hη (by linarith)).continuous.sub (angBumpLo_contDiff hη (by linarith)).continuous
  set α₁ := Real.arcsin (δ_ang - η)
  set α₂ := Real.arcsin (δ_ang + η)
  set β₁ := Real.pi / 2 - Real.arcsin η
  set β₂ := Real.pi / 2 + Real.arcsin η
  have hα1_pos : 0 < α₁ := Real.arcsin_pos.mpr (by linarith)
  have hα1_le_α2 : α₁ ≤ α₂ := Real.arcsin_le_arcsin (by linarith)
  have hα2_le_β1 : α₂ ≤ β₁ := by
    have h1 : Real.arcsin (δ_ang + η) ≤ Real.pi / 2 * (δ_ang + η) := by
      have hpos : 0 ≤ Real.arcsin (δ_ang + η) := Real.arcsin_nonneg.mpr (by linarith)
      have hle : Real.arcsin (δ_ang + η) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hms := Real.mul_le_sin hpos hle
      rw [Real.sin_arcsin (by linarith) (by linarith)] at hms
      have hpi : 0 < Real.pi := Real.pi_pos
      have : (2 / Real.pi) * Real.arcsin (δ_ang + η) ≤ δ_ang + η := hms
      have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ Real.pi / 2 by positivity)
      have hcancel : Real.pi / 2 * (2 / Real.pi * Real.arcsin (δ_ang + η)) = Real.arcsin (δ_ang + η) := by
        field_simp [hpi.ne']
      linarith
    have h2 : Real.arcsin η ≤ Real.pi / 2 * η := by
      have hpos : 0 ≤ Real.arcsin η := Real.arcsin_nonneg.mpr hη.le
      have hle : Real.arcsin η ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hms := Real.mul_le_sin hpos hle
      rw [Real.sin_arcsin (by linarith) (by linarith)] at hms
      have hpi : 0 < Real.pi := Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left hms (show 0 ≤ Real.pi / 2 by positivity)
      have hcancel : Real.pi / 2 * (2 / Real.pi * Real.arcsin η) = Real.arcsin η := by
        field_simp [hpi.ne']
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [α₂, β₁]
    nlinarith
  have hβ1_le_β2 : β₁ ≤ β₂ := by
    have : 0 ≤ Real.arcsin η := Real.arcsin_nonneg.mpr hη.le
    dsimp only [β₁, β₂]; linarith
  have hβ2_le_2pi : β₂ ≤ 2 * Real.pi := by
    have : Real.arcsin η ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    dsimp only [β₂]; linarith [Real.pi_pos]
  -- Show `angBumpHi - angBumpLo = 0` on `(0, α₁)`, `(α₂, β₁)`, and `(β₂, 2π)`
  have hzero1 : ∀ θ ∈ Set.Ioo (0 : ℝ) α₁, angBumpHi η δ_ang θ - angBumpLo η δ_ang θ = 0 := by
    intro θ hθ
    have hsin : Real.sin θ < δ_ang - η := by
      have hlt : Real.sin θ < Real.sin α₁ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hθ.1])
          (Real.arcsin_le_pi_div_two _) hθ.2
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at hlt
    have hhi0 : angBumpHi η δ_ang θ = 0 := by
      unfold angBumpHi
      rw [smoothStep_eq_zero_of_le (u := (Real.sin θ - (δ_ang - η)) / η)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]
    have hlo0 : angBumpLo η δ_ang θ = 0 := by
      unfold angBumpLo
      rw [smoothStep_eq_zero_of_le (u := (Real.sin θ - δ_ang) / η)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]
    rw [hhi0, hlo0, sub_self]
  have hzero2 : ∀ θ ∈ Set.Ioo α₂ β₁, angBumpHi η δ_ang θ - angBumpLo η δ_ang θ = 0 := by
    intro θ hθ
    have hsin : δ_ang + η < Real.sin θ := by
      have hβ1_lt : β₁ ≤ Real.pi / 2 := by
        have := Real.arcsin_nonneg.mpr hη.le; dsimp only [β₁]; linarith
      have hlt : Real.sin α₂ < Real.sin θ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hα1_pos, hα1_le_α2])
          (hθ.2.le.trans hβ1_lt) hθ.1
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at hlt
    have hcos : η < Real.cos θ := by
      have hθ_pos : 0 ≤ θ := by linarith [hα1_pos, hα1_le_α2, hθ.1]
      have hlt : Real.cos β₁ < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos
          (by have := Real.arcsin_nonneg.mpr hη.le; dsimp only [β₁]; linarith [Real.pi_pos]) hθ.2
      have hcb : Real.cos β₁ = η := by
        dsimp only [β₁]; rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) (by linarith)]
      rwa [hcb] at hlt
    have hhi1 : angBumpHi η δ_ang θ = 1 := by
      unfold angBumpHi
      rw [smoothStep_eq_one_of_ge ((one_le_div hη).mpr (by linarith)),
        smoothStep_eq_one_of_ge ((one_le_div hη).mpr (by linarith)), mul_one]
    have hlo1 : angBumpLo η δ_ang θ = 1 := by
      unfold angBumpLo
      rw [smoothStep_eq_one_of_ge ((one_le_div hη).mpr (by linarith)),
        smoothStep_eq_one_of_ge ((one_le_div hη).mpr (by linarith)), mul_one]
    rw [hhi1, hlo1, sub_self]
  have hzero3 : ∀ θ ∈ Set.Ioo β₂ (2 * Real.pi), angBumpHi η δ_ang θ - angBumpLo η δ_ang θ = 0 := by
    intro θ hθ
    by_cases hθpi : θ ≤ Real.pi
    · have hcos : Real.cos θ < -η := by
        have hβ2_nn : 0 ≤ β₂ := by
          have := Real.arcsin_nonneg.mpr hη.le; dsimp only [β₂]; linarith [Real.pi_pos]
        have hlt : Real.cos θ < Real.cos β₂ :=
          Real.cos_lt_cos_of_nonneg_of_le_pi hβ2_nn hθpi hθ.1
        have hcb : Real.cos β₂ = -η := by
          dsimp only [β₂]; rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
            Real.sin_arcsin (by linarith) (by linarith)]; ring
        rwa [hcb] at hlt
      have hhi0 : angBumpHi η δ_ang θ = 0 := by
        unfold angBumpHi
        rw [smoothStep_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
      have hlo0 : angBumpLo η δ_ang θ = 0 := by
        unfold angBumpLo
        rw [smoothStep_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
      rw [hhi0, hlo0, sub_self]
    · have hsin : Real.sin θ ≤ 0 := by
        have hpi_lt : Real.pi < θ := lt_of_not_ge hθpi
        have h1 : Real.sin θ = -Real.sin (θ - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        rw [h1]
        have hnn : 0 ≤ Real.sin (θ - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2])
        linarith
      have hhi0 : angBumpHi η δ_ang θ = 0 := by
        unfold angBumpHi
        rw [smoothStep_eq_zero_of_le (u := (Real.sin θ - (δ_ang - η)) / η)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]
      have hlo0 : angBumpLo η δ_ang θ = 0 := by
        unfold angBumpLo
        rw [smoothStep_eq_zero_of_le (u := (Real.sin θ - δ_ang) / η)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]
      rw [hhi0, hlo0, sub_self]
  have hint_zero_of_Ioo : ∀ {a b : ℝ}, a ≤ b →
      (∀ θ ∈ Set.Ioo a b, angBumpHi η δ_ang θ - angBumpLo η δ_ang θ = 0) →
      ∫ θ in a..b, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) = 0 := by
    intro a b hab h0
    by_cases heq : a = b
    · rw [heq, intervalIntegral.integral_same]
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hcc : ∀ θ ∈ Set.uIcc a b, angBumpHi η δ_ang θ - angBumpLo η δ_ang θ = 0 := by
        intro θ hθ
        rw [Set.uIcc_of_le hab] at hθ
        by_cases ha : θ = a
        · rw [ha]
          have hlim := (hcont.continuousAt (x := a)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))
          have hev : (fun t => angBumpHi η δ_ang t - angBumpLo η δ_ang t) =ᶠ[nhdsWithin a (Set.Ioi a)] 0 := by
            filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hlt), self_mem_nhdsWithin] with t ht1 ht2
            exact h0 t ⟨ht2, ht1⟩
          exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
        · by_cases hb : θ = b
          · rw [hb]
            have hlim := (hcont.continuousAt (x := b)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))
            have hev : (fun t => angBumpHi η δ_ang t - angBumpLo η δ_ang t) =ᶠ[nhdsWithin b (Set.Iio b)] 0 := by
              filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hlt), self_mem_nhdsWithin] with t ht1 ht2
              exact h0 t ⟨ht1, ht2⟩
            exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
          · exact h0 θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm ha), lt_of_le_of_ne hθ.2 hb⟩
      rw [intervalIntegral.integral_congr hcc, intervalIntegral.integral_zero]
  -- Split integral into 5 pieces over `0 ≤ α₁ ≤ α₂ ≤ β₁ ≤ β₂ ≤ 2π`
  have hint := fun a b : ℝ => hcont.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) =
      (∫ θ in (0 : ℝ)..α₁, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)) +
      (∫ θ in α₁..α₂, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)) +
      (∫ θ in α₂..β₁, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)) +
      (∫ θ in β₁..β₂, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)) +
      (∫ θ in β₂..(2 * Real.pi), (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (hint 0 α₁) (hint α₁ (2 * Real.pi))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (hint α₁ α₂) (hint α₂ (2 * Real.pi))).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals (hint α₂ β₁) (hint β₁ (2 * Real.pi))).symm
    have h4 := (intervalIntegral.integral_add_adjacent_intervals (hint β₁ β₂) (hint β₂ (2 * Real.pi))).symm
    linarith
  have hi1 : ∫ θ in (0 : ℝ)..α₁, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) = 0 :=
    hint_zero_of_Ioo hα1_pos.le hzero1
  have hi3 : ∫ θ in α₂..β₁, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) = 0 :=
    hint_zero_of_Ioo hα2_le_β1 hzero2
  have hi5 : ∫ θ in β₂..(2 * Real.pi), (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) = 0 :=
    hint_zero_of_Ioo hβ2_le_2pi hzero3
  have hi2 : ∫ θ in α₁..α₂, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) ≤ α₂ - α₁ := by
    calc ∫ θ in α₁..α₂, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)
        ≤ ∫ _θ in α₁..α₂, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hα1_le_α2 (hint α₁ α₂) intervalIntegrable_const
            (fun θ _ => by linarith [angBumpHi_le_one η δ_ang θ, angBumpLo_nonneg η δ_ang θ])
      _ = α₂ - α₁ := by simp
  have hi4 : ∫ θ in β₁..β₂, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) ≤ β₂ - β₁ := by
    calc ∫ θ in β₁..β₂, (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ)
        ≤ ∫ _θ in β₁..β₂, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hβ1_le_β2 (hint β₁ β₂) intervalIntegrable_const
            (fun θ _ => by linarith [angBumpHi_le_one η δ_ang θ, angBumpLo_nonneg η δ_ang θ])
      _ = β₂ - β₁ := by simp
  -- Bound `α₂ - α₁ ≤ 4 * η` and `β₂ - β₁ ≤ 4 * η`
  have hα_len : α₂ - α₁ ≤ 4 * η := by
    have hcos_ge : ∀ θ ∈ Set.Icc α₁ α₂, (1 : ℝ) / 2 ≤ Real.cos θ := by
      intro θ hθ
      have hsin_le : Real.sin θ ≤ 1 / 2 := by
        have h1 : Real.sin θ ≤ Real.sin α₂ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hα1_pos, hθ.1])
            (Real.arcsin_le_pi_div_two _) hθ.2
        rw [Real.sin_arcsin (by linarith) (by linarith)] at h1
        linarith
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα1_pos, hθ.1])
          (by linarith [Real.arcsin_le_pi_div_two (δ_ang + η), hθ.2, Real.pi_pos])
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hα1_pos, hθ.1],
          hθ.2.trans (Real.arcsin_le_pi_div_two _)⟩
      have hcs := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hmv : (1 / 2) * (α₂ - α₁) ≤ Real.sin α₂ - Real.sin α₁ := by
      have hint_cos : ∫ θ in α₁..α₂, Real.cos θ = Real.sin α₂ - Real.sin α₁ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
          (Real.continuous_cos.intervalIntegrable α₁ α₂)]
      rw [← hint_cos]
      calc (1 / 2) * (α₂ - α₁) = ∫ _θ in α₁..α₂, ((1 : ℝ) / 2) := by simp; ring
        _ ≤ ∫ θ in α₁..α₂, Real.cos θ :=
            intervalIntegral.integral_mono_on hα1_le_α2 intervalIntegrable_const
              (Real.continuous_cos.intervalIntegrable α₁ α₂) hcos_ge
    rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_arcsin (by linarith) (by linarith)] at hmv
    linarith
  have hβ_len : β₂ - β₁ ≤ 4 * η := by
    have h2 : Real.arcsin η ≤ Real.pi / 2 * η := by
      have hpos : 0 ≤ Real.arcsin η := Real.arcsin_nonneg.mpr hη.le
      have hle : Real.arcsin η ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hms := Real.mul_le_sin hpos hle
      rw [Real.sin_arcsin (by linarith) (by linarith)] at hms
      have hpi : 0 < Real.pi := Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left hms (show 0 ≤ Real.pi / 2 by positivity)
      have hcancel : Real.pi / 2 * (2 / Real.pi * Real.arcsin η) = Real.arcsin η := by
        field_simp [hpi.ne']
      linarith
    have hpi_le : Real.pi ≤ 4 := le_trans Real.pi_lt_four.le le_rfl
    dsimp only [β₁, β₂]
    nlinarith
  linarith [hsplit, hi1, hi2, hi3, hi4, hi5, hα_len, hβ_len]

/-! ### Section 3: Global Lipschitz 1D and 2D Riemann Sum Error Bounds -/

private lemma integral_eq_zero_of_cont_eq_zero_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (h0 : ∀ t ∈ Set.Ioo a b, f t = 0) : ∫ t in a..b, f t = 0 := by
  by_cases heq : a = b
  · rw [heq, intervalIntegral.integral_same]
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hcc : ∀ t ∈ Set.uIcc a b, f t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      by_cases ha : t = a
      · rw [ha]
        have hlim := (hf.continuousAt (x := a)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))
        have hev : f =ᶠ[nhdsWithin a (Set.Ioi a)] 0 := by
          filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs2
          exact h0 s ⟨hs2, hs1⟩
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
      · by_cases hb : t = b
        · rw [hb]
          have hlim := (hf.continuousAt (x := b)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))
          have hev : f =ᶠ[nhdsWithin b (Set.Iio b)] 0 := by
            filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs2
            exact h0 s ⟨hs1, hs2⟩
          exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
        · exact h0 t ⟨lt_of_le_of_ne ht.1 (Ne.symm ha), lt_of_le_of_ne ht.2 hb⟩
    rw [intervalIntegral.integral_congr hcc, intervalIntegral.integral_zero]

/-- Global Lipschitz 1D Riemann sum error bound on an arithmetic progression `n ≡ n₀ (mod M)`. -/
theorem riemann_sum_1d_lipschitz_err {M : ℕ} (hM : 1 ≤ M) (n₀ : ℤ)
    {A B L : ℝ} (hAB : A ≤ B) (hL : 0 ≤ L) (f : ℝ → ℝ) (hcont : Continuous f)
    (hsupp : ∀ t : ℝ, t < A ∨ B < t → f t = 0)
    (hlip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    |∑ n ∈ Finset.Icc ⌊A⌋ ⌈B⌉, (if (M : ℤ) ∣ (n - n₀) then f (n : ℝ) else 0) -
      (1 / (M : ℝ)) * ∫ t in (A - (M : ℝ))..(B + (M : ℝ)), f t| ≤
      4 * L * (B - A + 2 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  set k₀ : ℤ := ⌊(A - (n₀ : ℝ)) / (M : ℝ)⌋
  set k₁ : ℤ := ⌈(B - (n₀ : ℝ)) / (M : ℝ)⌉
  let x : ℤ → ℝ := fun k => (n₀ : ℝ) + (k : ℝ) * (M : ℝ)
  have hx0_le : x k₀ ≤ A := by
    dsimp only [x, k₀]
    have h1 := Int.floor_le ((A - (n₀ : ℝ)) / (M : ℝ))
    have h2 := (le_div_iff₀ hM_pos).mp h1
    linarith
  have hx0_gt : A - (M : ℝ) < x k₀ := by
    dsimp only [x, k₀]
    have h1 := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor ((A - (n₀ : ℝ)) / (M : ℝ))) hM_pos
    have h2 : ((A - (n₀ : ℝ)) / (M : ℝ) - 1) * (M : ℝ) = A - (n₀ : ℝ) - (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  have hx1_ge : B ≤ x k₁ := by
    dsimp only [x, k₁]
    have h1 := Int.le_ceil ((B - (n₀ : ℝ)) / (M : ℝ))
    have h2 := (div_le_iff₀ hM_pos).mp h1
    linarith
  have hx1_lt : x k₁ < B + (M : ℝ) := by
    dsimp only [x, k₁]
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((B - (n₀ : ℝ)) / (M : ℝ))) hM_pos
    have h2 : ((B - (n₀ : ℝ)) / (M : ℝ) + 1) * (M : ℝ) = B - (n₀ : ℝ) + (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  have hk01 : k₀ ≤ k₁ := by
    have : (k₀ : ℝ) * (M : ℝ) ≤ (k₁ : ℝ) * (M : ℝ) := by
      dsimp only [x] at hx0_le hx1_ge; linarith
    have : (k₀ : ℝ) ≤ (k₁ : ℝ) := le_of_mul_le_mul_right this hM_pos
    exact_mod_cast this
  -- Step 1: Identify the arithmetic-progression sum with `∑ k ∈ Icc k₀ k₁, f (x k)`
  have hsum_eq : ∑ n ∈ Finset.Icc ⌊A⌋ ⌈B⌉, (if (M : ℤ) ∣ (n - n₀) then f (n : ℝ) else 0) =
      ∑ k ∈ Finset.Icc k₀ k₁, f (x k) := by
    rw [← Finset.sum_filter]
    have h1 : ∑ k ∈ Finset.Icc k₀ k₁, f (x k) =
        ∑ k ∈ (Finset.Icc k₀ k₁).filter (fun k => ⌊A⌋ ≤ n₀ + k * (M : ℤ) ∧ n₀ + k * (M : ℤ) ≤ ⌈B⌉),
          f (x k) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      simp only [Finset.mem_filter, not_and] at hnot
      have hbad : n₀ + k * (M : ℤ) < ⌊A⌋ ∨ ⌈B⌉ < n₀ + k * (M : ℤ) := by
        by_contra hc; push Not at hc; exact hnot hk hc.1 hc.2
      apply hsupp (x k)
      rcases hbad with hlt | hgt
      · left
        have : ((n₀ + k * (M : ℤ) : ℤ) : ℝ) < A := by
          have hlt1 : (n₀ + k * (M : ℤ) : ℤ) ≤ ⌊A⌋ - 1 := by omega
          have hlt2 : ((n₀ + k * (M : ℤ) : ℤ) : ℝ) ≤ (⌊A⌋ : ℝ) - 1 := by exact_mod_cast hlt1
          linarith [Int.floor_le A]
        simpa [x] using this
      · right
        have : B < ((n₀ + k * (M : ℤ) : ℤ) : ℝ) := by
          have hgt1 : ⌈B⌉ + 1 ≤ n₀ + k * (M : ℤ) := by omega
          have hgt2 : (⌈B⌉ : ℝ) + 1 ≤ ((n₀ + k * (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hgt1
          linarith [Int.le_ceil B]
        simpa [x] using this
    rw [h1]
    refine Finset.sum_bij (fun n _ => (n - n₀) / (M : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn.2 with ⟨k, hk⟩
      have hdiv : (n - n₀) / (M : ℤ) = k := by
        rw [hk]; exact Int.mul_ediv_cancel_left k hMZ_pos.ne'
      have hn_eq : n = n₀ + k * (M : ℤ) := by linarith
      rw [hdiv]
      refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
      · have hA_le : A - 1 < (n : ℝ) := by
          have h1 : (⌊A⌋ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
          linarith [Int.sub_one_lt_floor A]
        have : x k₀ - (M : ℝ) < x k := by
          have h1 : (x k : ℝ) = (n : ℝ) := by simp [x, hn_eq]
          linarith [hx0_le, hM1]
        have : (k₀ : ℝ) - 1 < (k : ℝ) := by
          dsimp only [x] at this
          have : ((k₀ : ℝ) - 1) * (M : ℝ) < (k : ℝ) * (M : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right this hM_pos.le
        have hltZ : k₀ - 1 < k := by exact_mod_cast this
        omega
      · have hB_ge : (n : ℝ) < B + 1 := by
          have h1 : (n : ℝ) ≤ (⌈B⌉ : ℝ) := by exact_mod_cast hn.1.2
          linarith [Int.ceil_lt_add_one B]
        have : x k < x k₁ + (M : ℝ) := by
          have h1 : (x k : ℝ) = (n : ℝ) := by simp [x, hn_eq]
          linarith [hx1_ge, hM1]
        have : (k : ℝ) < (k₁ : ℝ) + 1 := by
          dsimp only [x] at this
          have : (k : ℝ) * (M : ℝ) < ((k₁ : ℝ) + 1) * (M : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right this hM_pos.le
        have hltZ : k < k₁ + 1 := by exact_mod_cast this
        omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      rcases hn₁.2 with ⟨k₁', hk₁'⟩
      rcases hn₂.2 with ⟨k₂', hk₂'⟩
      rw [hk₁', hk₂', Int.mul_ediv_cancel_left _ hMZ_pos.ne', Int.mul_ediv_cancel_left _ hMZ_pos.ne'] at heq
      rw [heq] at hk₁'
      linarith
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨n₀ + k * (M : ℤ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hk.2, ⟨k, by ring⟩⟩
      · have : n₀ + k * (M : ℤ) - n₀ = (M : ℤ) * k := by ring
        rw [this]; exact Int.mul_ediv_cancel_left k hMZ_pos.ne'
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rcases hn.2 with ⟨k, hk⟩
      have hdiv : (n - n₀) / (M : ℤ) = k := by
        rw [hk]; exact Int.mul_ediv_cancel_left k hMZ_pos.ne'
      have hn_eq : n = n₀ + k * (M : ℤ) := by linarith
      rw [hdiv]; simp [x, hn_eq]
  -- Step 2: Tile the integral `∫_{A - M}^{B + M} f = ∑_{k ∈ Icc k₀ k₁} ∫_{x k}^{x (k+1)} f`
  have hint_eq : ∫ t in (A - (M : ℝ))..(B + (M : ℝ)), f t =
      ∑ k ∈ Finset.Icc k₀ k₁, ∫ t in x k..(x k + (M : ℝ)), f t := by
    have hleft0 : ∫ t in (A - (M : ℝ))..(x k₀), f t = 0 :=
      integral_eq_zero_of_cont_eq_zero_Ioo hcont hx0_gt.le
        (fun t ht => hsupp t (Or.inl (lt_of_lt_of_le ht.2 hx0_le)))
    have hright0 : ∫ t in (B + (M : ℝ))..(x (k₁ + 1)), f t = 0 := by
      have hx1p : B + (M : ℝ) ≤ x (k₁ + 1) := by dsimp only [x]; push_cast; linarith [hx1_ge]
      exact integral_eq_zero_of_cont_eq_zero_Ioo hcont hx1p
        (fun t ht => hsupp t (Or.inr (by linarith [ht.1])))
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (A - (M : ℝ)) (x k₀))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (x k₀) (B + (M : ℝ)))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (x k₀) (B + (M : ℝ)))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (B + (M : ℝ)) (x (k₁ + 1)))).symm
    have htot : ∫ t in (A - (M : ℝ))..(B + (M : ℝ)), f t = ∫ t in (x k₀)..(x (k₁ + 1)), f t := by
      linarith
    rw [htot]
    have htile : ∀ (n : ℕ), ∫ t in (x k₀)..(x (k₀ + (n : ℤ))), f t =
        ∑ j ∈ Finset.range n, ∫ t in x (k₀ + (j : ℤ))..(x (k₀ + (j : ℤ)) + (M : ℝ)), f t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hstep : x (k₀ + ((n + 1 : ℕ) : ℤ)) = x (k₀ + (n : ℤ)) + (M : ℝ) := by
          dsimp only [x]; push_cast; ring
        rw [hstep]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)).symm
    set N : ℕ := (k₁ + 1 - k₀).toNat
    have hN_eq : k₀ + (N : ℤ) = k₁ + 1 := by
      dsimp only [N]; omega
    rw [← hN_eq, htile N]
    refine Finset.sum_bij (fun j _ => k₀ + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ heq; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨(k - k₀).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  -- Step 3: Bound each tile error by `L * M`
  rw [hsum_eq, hint_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have htile_err : ∀ k : ℤ, |f (x k) - (1 / (M : ℝ)) * ∫ t in x k..(x k + (M : ℝ)), f t| ≤ L * (M : ℝ) := by
    intro k
    have hconst : f (x k) = (1 / (M : ℝ)) * ∫ _t in x k..(x k + (M : ℝ)), f (x k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hM_pos.ne']; ring
    conv_lhs => rw [hconst]
    rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ))]
    have habs_int : |∫ t in x k..(x k + (M : ℝ)), (f (x k) - f t)| ≤
        ∫ t in x k..(x k + (M : ℝ)), L * (M : ℝ) := by
      calc |∫ t in x k..(x k + (M : ℝ)), (f (x k) - f t)|
          ≤ ∫ t in x k..(x k + (M : ℝ)), |f (x k) - f t| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ t in x k..(x k + (M : ℝ)), L * (M : ℝ) := by
            apply intervalIntegral.integral_mono_on (by linarith)
              ((continuous_const.sub hcont).abs.intervalIntegrable _ _) intervalIntegrable_const
            intro t ht
            have h1 := hlip (x k) t
            have h2 : |x k - t| ≤ (M : ℝ) := by
              rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hL)
    rw [intervalIntegral.integral_const, smul_eq_mul] at habs_int
    have hsimp : (x k + (M : ℝ) - x k) * (L * (M : ℝ)) = (M : ℝ) * (L * (M : ℝ)) := by ring
    rw [hsimp] at habs_int
    calc (1 / (M : ℝ)) * |∫ t in x k..(x k + (M : ℝ)), (f (x k) - f t)|
        ≤ (1 / (M : ℝ)) * ((M : ℝ) * (L * (M : ℝ))) := mul_le_mul_of_nonneg_left habs_int (by positivity)
      _ = L * (M : ℝ) := by field_simp [hM_pos.ne']
  have hcard_le : ((Finset.Icc k₀ k₁).card : ℝ) * (M : ℝ) ≤ B - A + 3 * (M : ℝ) := by
    have hc : ((Finset.Icc k₀ k₁).card : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ k₁ + 1 - k₀ := by omega
      have hcast : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]; push_cast; ring
    rw [hc]
    have hdiff : ((k₁ : ℝ) - (k₀ : ℝ) + 1) * (M : ℝ) = x k₁ - x k₀ + (M : ℝ) := by
      dsimp only [x]; ring
    linarith [hdiff, hx0_gt, hx1_lt]
  calc |∑ k ∈ Finset.Icc k₀ k₁, (f (x k) - (1 / (M : ℝ)) * ∫ t in x k..(x k + (M : ℝ)), f t)|
      ≤ ∑ k ∈ Finset.Icc k₀ k₁, |f (x k) - (1 / (M : ℝ)) * ∫ t in x k..(x k + (M : ℝ)), f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc k₀ k₁, (L * (M : ℝ)) := Finset.sum_le_sum (fun k _ => htile_err k)
    _ = L * (((Finset.Icc k₀ k₁).card : ℝ) * (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ L * (B - A + 3 * (M : ℝ)) := mul_le_mul_of_nonneg_left hcard_le hL
    _ ≤ 4 * L * (B - A + 2 * (M : ℝ)) := by nlinarith

/-- Global Lipschitz 2D Riemann sum error bound on a shifted subgrid `u ≡ u₀, v ≡ v₀ (mod M)`. -/
theorem riemann_sum_2d_lipschitz_err {M : ℕ} (hM : 1 ≤ M) (u₀ v₀ : ℤ)
    {R L : ℝ} (hR : 1 ≤ R) (hL : 0 ≤ L) (F : ℝ × ℝ → ℝ) (hcont : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, R ^ 2 < p.1 ^ 2 + p.2 ^ 2 → F p = 0)
    (hlip : ∀ p q : ℝ × ℝ, |F p - F q| ≤ L * (|p.1 - q.1| + |p.2 - q.2|)) :
    |∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
        (if (M : ℤ) ∣ (u - u₀) ∧ (M : ℤ) ∣ (v - v₀) then F (u, v) else 0) -
      (1 / ((M : ℝ) ^ 2)) *
        ∫ x in (-(R + (M : ℝ)))..(R + (M : ℝ)),
          ∫ y in (-(R + (M : ℝ)))..(R + (M : ℝ)), F (x, y)| ≤
      16 * L * (R + (M : ℝ)) ^ 2 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  set j₀ : ℤ := ⌊(-R - (u₀ : ℝ)) / (M : ℝ)⌋
  set j₁ : ℤ := ⌈(R - (u₀ : ℝ)) / (M : ℝ)⌉
  set k₀ : ℤ := ⌊(-R - (v₀ : ℝ)) / (M : ℝ)⌋
  set k₁ : ℤ := ⌈(R - (v₀ : ℝ)) / (M : ℝ)⌉
  let X : ℤ → ℝ := fun j => (u₀ : ℝ) + (j : ℝ) * (M : ℝ)
  let Y : ℤ → ℝ := fun k => (v₀ : ℝ) + (k : ℝ) * (M : ℝ)
  have hsupp_box : ∀ x y : ℝ, x < -R ∨ R < x ∨ y < -R ∨ R < y → F (x, y) = 0 := by
    intro x y h
    apply hsupp (x, y)
    rcases h with h1 | h2 | h3 | h4
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  have hX0_le : X j₀ ≤ -R := by
    dsimp only [X, j₀]; linarith [(le_div_iff₀ hM_pos).mp (Int.floor_le ((-R - (u₀ : ℝ)) / (M : ℝ)))]
  have hX0_gt : -(R + (M : ℝ)) < X j₀ := by
    dsimp only [X, j₀]
    have h1 := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor ((-R - (u₀ : ℝ)) / (M : ℝ))) hM_pos
    have h2 : ((-R - (u₀ : ℝ)) / (M : ℝ) - 1) * (M : ℝ) = -R - (u₀ : ℝ) - (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  have hX1_ge : R ≤ X j₁ := by
    dsimp only [X, j₁]; linarith [(div_le_iff₀ hM_pos).mp (Int.le_ceil ((R - (u₀ : ℝ)) / (M : ℝ)))]
  have hX1_lt : X j₁ < R + (M : ℝ) := by
    dsimp only [X, j₁]
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((R - (u₀ : ℝ)) / (M : ℝ))) hM_pos
    have h2 : ((R - (u₀ : ℝ)) / (M : ℝ) + 1) * (M : ℝ) = R - (u₀ : ℝ) + (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  have hY0_le : Y k₀ ≤ -R := by
    dsimp only [Y, k₀]; linarith [(le_div_iff₀ hM_pos).mp (Int.floor_le ((-R - (v₀ : ℝ)) / (M : ℝ)))]
  have hY0_gt : -(R + (M : ℝ)) < Y k₀ := by
    dsimp only [Y, k₀]
    have h1 := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor ((-R - (v₀ : ℝ)) / (M : ℝ))) hM_pos
    have h2 : ((-R - (v₀ : ℝ)) / (M : ℝ) - 1) * (M : ℝ) = -R - (v₀ : ℝ) - (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  have hY1_ge : R ≤ Y k₁ := by
    dsimp only [Y, k₁]; linarith [(div_le_iff₀ hM_pos).mp (Int.le_ceil ((R - (v₀ : ℝ)) / (M : ℝ)))]
  have hY1_lt : Y k₁ < R + (M : ℝ) := by
    dsimp only [Y, k₁]
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((R - (v₀ : ℝ)) / (M : ℝ))) hM_pos
    have h2 : ((R - (v₀ : ℝ)) / (M : ℝ) + 1) * (M : ℝ) = R - (v₀ : ℝ) + (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  have hj01 : j₀ ≤ j₁ := by
    have : (j₀ : ℝ) ≤ (j₁ : ℝ) := le_of_mul_le_mul_right (by dsimp only [X] at hX0_le hX1_ge; linarith) hM_pos
    exact_mod_cast this
  have hk01 : k₀ ≤ k₁ := by
    have : (k₀ : ℝ) ≤ (k₁ : ℝ) := le_of_mul_le_mul_right (by dsimp only [Y] at hY0_le hY1_ge; linarith) hM_pos
    exact_mod_cast this
  -- Step 1: Helper to re-index 1D sum on `Icc (-⌈R⌉) ⌈R⌉` with `M ∣ (n - w₀)` to `Icc a b`
  have h1d_sum : ∀ (w₀ a b : ℤ) (g : ℝ → ℝ),
      (∀ t : ℝ, t < -R ∨ R < t → g t = 0) →
      (w₀ : ℝ) + (a : ℝ) * (M : ℝ) ≤ -R → R ≤ (w₀ : ℝ) + (b : ℝ) * (M : ℝ) →
      ∑ n ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, (if (M : ℤ) ∣ (n - w₀) then g (n : ℝ) else 0) =
        ∑ k ∈ Finset.Icc a b, g ((w₀ : ℝ) + (k : ℝ) * (M : ℝ)) := by
    intro w₀ a b g hg ha hb
    rw [← Finset.sum_filter]
    have h1 : ∑ k ∈ Finset.Icc a b, g ((w₀ : ℝ) + (k : ℝ) * (M : ℝ)) =
        ∑ k ∈ (Finset.Icc a b).filter (fun k => -⌈R⌉ ≤ w₀ + k * (M : ℤ) ∧ w₀ + k * (M : ℤ) ≤ ⌈R⌉),
          g ((w₀ : ℝ) + (k : ℝ) * (M : ℝ)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      simp only [Finset.mem_filter, not_and] at hnot
      have hbad : w₀ + k * (M : ℤ) < -⌈R⌉ ∨ ⌈R⌉ < w₀ + k * (M : ℤ) := by
        by_contra hc; push Not at hc; exact hnot hk hc.1 hc.2
      apply hg
      rcases hbad with hlt | hgt
      · left
        have hlt1 : w₀ + k * (M : ℤ) ≤ -⌈R⌉ - 1 := by omega
        have hlt2 : ((w₀ + k * (M : ℤ) : ℤ) : ℝ) ≤ -(⌈R⌉ : ℝ) - 1 := by exact_mod_cast hlt1
        push_cast at hlt2; linarith [Int.le_ceil R]
      · right
        have hgt1 : ⌈R⌉ + 1 ≤ w₀ + k * (M : ℤ) := by omega
        have hgt2 : (⌈R⌉ : ℝ) + 1 ≤ ((w₀ + k * (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hgt1
        push_cast at hgt2; linarith [Int.le_ceil R]
    rw [h1]
    refine Finset.sum_bij (fun n _ => (n - w₀) / (M : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn.2 with ⟨k, hk⟩
      have hdiv : (n - w₀) / (M : ℤ) = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hMZ_pos.ne'
      have hn_eq : n = w₀ + k * (M : ℤ) := by linarith
      rw [hdiv]
      refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
      · have hlo : -(R + 1) < (n : ℝ) := by
          have : -(⌈R⌉ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
          linarith [Int.ceil_lt_add_one R]
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have : ((a : ℝ) - 1) * (M : ℝ) < (k : ℝ) * (M : ℝ) := by
          have hnR : (n : ℝ) = (w₀ : ℝ) + (k : ℝ) * (M : ℝ) := by exact_mod_cast hn_eq
          linarith
        have hlt : a - 1 < k := by exact_mod_cast lt_of_mul_lt_mul_right this hM_pos.le
        omega
      · have hhi : (n : ℝ) < R + 1 := by
          have : (n : ℝ) ≤ (⌈R⌉ : ℝ) := by exact_mod_cast hn.1.2
          linarith [Int.ceil_lt_add_one R]
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have : (k : ℝ) * (M : ℝ) < ((b : ℝ) + 1) * (M : ℝ) := by
          have hnR : (n : ℝ) = (w₀ : ℝ) + (k : ℝ) * (M : ℝ) := by exact_mod_cast hn_eq
          linarith
        have hlt : k < b + 1 := by exact_mod_cast lt_of_mul_lt_mul_right this hM_pos.le
        omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      rcases hn₁.2 with ⟨k₁', hk₁'⟩; rcases hn₂.2 with ⟨k₂', hk₂'⟩
      rw [hk₁', hk₂', Int.mul_ediv_cancel_left _ hMZ_pos.ne', Int.mul_ediv_cancel_left _ hMZ_pos.ne'] at heq
      rw [heq] at hk₁'
      linarith
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨w₀ + k * (M : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.2, ⟨k, by ring⟩⟩, ?_⟩
      have : w₀ + k * (M : ℤ) - w₀ = (M : ℤ) * k := by ring
      rw [this]; exact Int.mul_ediv_cancel_left k hMZ_pos.ne'
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rcases hn.2 with ⟨k, hk⟩
      have hdiv : (n - w₀) / (M : ℤ) = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hMZ_pos.ne'
      have hn_eq : n = w₀ + k * (M : ℤ) := by linarith
      rw [hdiv]; exact congr_arg g (by exact_mod_cast hn_eq)
  have hsum2d : ∑ u ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉, ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
      (if (M : ℤ) ∣ (u - u₀) ∧ (M : ℤ) ∣ (v - v₀) then F (u, v) else 0) =
      ∑ j ∈ Finset.Icc j₀ j₁, ∑ k ∈ Finset.Icc k₀ k₁, F (X j, Y k) := by
    have hstep1 : ∀ u : ℤ,
        ∑ v ∈ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉,
          (if (M : ℤ) ∣ (u - u₀) ∧ (M : ℤ) ∣ (v - v₀) then F (u, v) else 0) =
        if (M : ℤ) ∣ (u - u₀) then ∑ k ∈ Finset.Icc k₀ k₁, F ((u : ℝ), Y k) else 0 := by
      intro u
      by_cases hu : (M : ℤ) ∣ (u - u₀)
      · simp only [hu, true_and, ↓reduceIte]
        exact h1d_sum v₀ k₀ k₁ (fun y => F ((u : ℝ), y))
          (fun y hy => hsupp_box (u : ℝ) y (Or.inr (Or.inr hy))) hY0_le hY1_ge
      · simp [hu]
    simp_rw [hstep1]
    exact h1d_sum u₀ j₀ j₁ (fun x => ∑ k ∈ Finset.Icc k₀ k₁, F (x, Y k))
      (fun x hx => Finset.sum_eq_zero (fun k _ => hsupp_box x (Y k) (hx.elim Or.inl (fun h => Or.inr (Or.inl h)))))
      hX0_le hX1_ge
  -- Step 2: Tile the 2D integral into `M × M` squares `[X j, X j + M] × [Y k, Y k + M]`
  have h1d_int : ∀ (w₀ a b : ℤ) (g : ℝ → ℝ), Continuous g →
      (∀ t : ℝ, t < -R ∨ R < t → g t = 0) →
      -(R + (M : ℝ)) < (w₀ : ℝ) + (a : ℝ) * (M : ℝ) →
      (w₀ : ℝ) + (a : ℝ) * (M : ℝ) ≤ -R →
      R ≤ (w₀ : ℝ) + (b : ℝ) * (M : ℝ) →
      a ≤ b →
      ∫ t in (-(R + (M : ℝ)))..(R + (M : ℝ)), g t =
        ∑ k ∈ Finset.Icc a b, ∫ t in ((w₀ : ℝ) + (k : ℝ) * (M : ℝ))..((w₀ : ℝ) + (k : ℝ) * (M : ℝ) + (M : ℝ)), g t := by
    intro w₀ a b g hg hgs hlo_gt hlo_le hhi_ge hab
    let Z : ℤ → ℝ := fun k => (w₀ : ℝ) + (k : ℝ) * (M : ℝ)
    have hleft0 : ∫ t in (-(R + (M : ℝ)))..(Z a), g t = 0 :=
      integral_eq_zero_of_cont_eq_zero_Ioo hg hlo_gt.le
        (fun t ht => hgs t (Or.inl (lt_of_lt_of_le ht.2 hlo_le)))
    have hright0 : ∫ t in (R + (M : ℝ))..(Z (b + 1)), g t = 0 := by
      have hbp : R + (M : ℝ) ≤ Z (b + 1) := by dsimp only [Z]; push_cast; linarith
      exact integral_eq_zero_of_cont_eq_zero_Ioo hg hbp
        (fun t ht => hgs t (Or.inr (by linarith [ht.1])))
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := MeasureTheory.volume) (-(R + (M : ℝ))) (Z a))
      (hg.intervalIntegrable (μ := MeasureTheory.volume) (Z a) (R + (M : ℝ)))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := MeasureTheory.volume) (Z a) (R + (M : ℝ)))
      (hg.intervalIntegrable (μ := MeasureTheory.volume) (R + (M : ℝ)) (Z (b + 1)))).symm
    have htot : ∫ t in (-(R + (M : ℝ)))..(R + (M : ℝ)), g t = ∫ t in (Z a)..(Z (b + 1)), g t := by linarith
    rw [htot]
    have htile : ∀ (n : ℕ), ∫ t in (Z a)..(Z (a + (n : ℤ))), g t =
        ∑ i ∈ Finset.range n, ∫ t in Z (a + (i : ℤ))..(Z (a + (i : ℤ)) + (M : ℝ)), g t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hstep : Z (a + ((n + 1 : ℕ) : ℤ)) = Z (a + (n : ℤ)) + (M : ℝ) := by
          dsimp only [Z]; push_cast; ring
        rw [hstep]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)).symm
    set N : ℕ := (b + 1 - a).toNat
    have hN : a + (N : ℤ) = b + 1 := by dsimp only [N]; omega
    rw [← hN, htile N]
    refine Finset.sum_bij (fun i _ => a + (i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ heq; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨(k - a).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  have hcont_inner : Continuous (fun x : ℝ => ∫ y in (-(R + (M : ℝ)))..(R + (M : ℝ)), F (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => F (x, y)) hcont _ _
  have hint2d : ∫ x in (-(R + (M : ℝ)))..(R + (M : ℝ)),
        ∫ y in (-(R + (M : ℝ)))..(R + (M : ℝ)), F (x, y) =
      ∑ j ∈ Finset.Icc j₀ j₁, ∑ k ∈ Finset.Icc k₀ k₁,
        ∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), F (x, y) := by
    rw [h1d_int u₀ j₀ j₁ (fun x => ∫ y in (-(R + (M : ℝ)))..(R + (M : ℝ)), F (x, y)) hcont_inner
      (fun x hx => by
        rw [intervalIntegral.integral_congr (fun y _ => hsupp_box x y (hx.elim Or.inl (fun h => Or.inr (Or.inl h)))),
          intervalIntegral.integral_zero])
      hX0_gt hX0_le hX1_ge hj01]
    apply Finset.sum_congr rfl
    intro j _
    have hinner : ∀ x : ℝ, ∫ y in (-(R + (M : ℝ)))..(R + (M : ℝ)), F (x, y) =
        ∑ k ∈ Finset.Icc k₀ k₁, ∫ y in Y k..(Y k + (M : ℝ)), F (x, y) := fun x =>
      h1d_int v₀ k₀ k₁ (fun y => F (x, y)) (hcont.comp (continuous_const.prodMk continuous_id))
        (fun y hy => hsupp_box x y (Or.inr (Or.inr hy))) hY0_gt hY0_le hY1_ge hk01
    simp_rw [hinner]
    have hcont_k : ∀ k : ℤ, Continuous (fun x => ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) := fun k =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => F (x, y)) hcont _ _
    have hcont_sum : ∀ s : Finset ℤ, Continuous (fun x => ∑ k ∈ s, ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hcont_k a).add ih
    have hsum_int : ∀ S : Finset ℤ,
        ∫ x in X j..(X j + (M : ℝ)), (∑ k ∈ S, ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) =
        ∑ k ∈ S, ∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), F (x, y) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add
          ((hcont_k a).intervalIntegrable (μ := MeasureTheory.volume) _ _)
          ((hcont_sum s).intervalIntegrable (μ := MeasureTheory.volume) _ _), ih]
    exact hsum_int (Finset.Icc k₀ k₁)
  -- Step 3: Sharp `L * M` bound per `M × M` tile (using `∫_0^M u du = M² / 2`)
  have htile2d_err : ∀ j k : ℤ,
      |F (X j, Y k) - (1 / ((M : ℝ) ^ 2)) *
        ∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)| ≤ L * (M : ℝ) := by
    intro j k
    have hconst : F (X j, Y k) = (1 / ((M : ℝ) ^ 2)) *
        ∫ _x in X j..(X j + (M : ℝ)), ∫ _y in Y k..(Y k + (M : ℝ)), F (X j, Y k) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hM_pos.ne']; ring
    conv_lhs => rw [hconst]
    have hcont_in : Continuous (fun x : ℝ => ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => F (x, y)) hcont _ _
    rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont_in.intervalIntegrable _ _)]
    have hsub_in : ∀ x : ℝ, (∫ _y in Y k..(Y k + (M : ℝ)), F (X j, Y k)) -
        (∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) =
        ∫ y in Y k..(Y k + (M : ℝ)), (F (X j, Y k) - F (x, y)) := fun x =>
      (intervalIntegral.integral_sub intervalIntegrable_const
        ((hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
    simp_rw [hsub_in]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ) ^ 2)]
    have hinner_abs : ∀ x ∈ Set.Icc (X j) (X j + (M : ℝ)),
        |∫ y in Y k..(Y k + (M : ℝ)), (F (X j, Y k) - F (x, y))| ≤
          L * ((x - X j) * (M : ℝ) + (M : ℝ) ^ 2 / 2) := by
      intro x hx
      calc |∫ y in Y k..(Y k + (M : ℝ)), (F (X j, Y k) - F (x, y))|
          ≤ ∫ y in Y k..(Y k + (M : ℝ)), |F (X j, Y k) - F (x, y)| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ y in Y k..(Y k + (M : ℝ)), L * ((x - X j) + (y - Y k)) := by
            apply intervalIntegral.integral_mono_on (by linarith)
              ((continuous_const.sub (hcont.comp (continuous_const.prodMk continuous_id))).abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun y : ℝ => L * ((x - X j) + (y - Y k))).intervalIntegrable _ _)
            intro y hy
            have h1 := hlip (X j, Y k) (x, y)
            have hx_abs : |X j - x| = x - X j := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
            have hy_abs : |Y k - y| = y - Y k := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])]
            rwa [hx_abs, hy_abs] at h1
        _ = L * ((x - X j) * (M : ℝ) + (M : ℝ) ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul]
            congr 1
            have hanti : ∀ y ∈ Set.uIcc (Y k) (Y k + (M : ℝ)),
                HasDerivAt (fun y : ℝ => (x - X j) * (y - Y k) + (y - Y k) ^ 2 / 2)
                  ((x - X j) + (y - Y k)) y := by
              intro y _
              have h1 : HasDerivAt (fun y : ℝ => (x - X j) * (y - Y k)) ((x - X j) * 1) y :=
                ((hasDerivAt_id y).sub_const (Y k)).const_mul (x - X j)
              have h2 : HasDerivAt (fun y : ℝ => (y - Y k) ^ 2 / 2) ((2 * (y - Y k) ^ 1 * 1) / 2) y :=
                (((hasDerivAt_id y).sub_const (Y k)).pow 2).div_const 2
              convert h1.add h2 using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
              ((by fun_prop : Continuous fun y : ℝ => (x - X j) + (y - Y k)).intervalIntegrable _ _)]
            ring
    have houter : |∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), (F (X j, Y k) - F (x, y))| ≤
        L * (M : ℝ) ^ 3 := by
      have hcont_sub : Continuous (fun x : ℝ => ∫ y in Y k..(Y k + (M : ℝ)), (F (X j, Y k) - F (x, y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y => F (X j, Y k) - F (x, y)) (continuous_const.sub hcont) _ _
      calc |∫ x in X j..(X j + (M : ℝ)), _|
          ≤ ∫ x in X j..(X j + (M : ℝ)), |∫ y in Y k..(Y k + (M : ℝ)), (F (X j, Y k) - F (x, y))| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ x in X j..(X j + (M : ℝ)), L * ((x - X j) * (M : ℝ) + (M : ℝ) ^ 2 / 2) :=
            intervalIntegral.integral_mono_on (by linarith) (hcont_sub.abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun x : ℝ => L * ((x - X j) * (M : ℝ) + (M : ℝ) ^ 2 / 2)).intervalIntegrable _ _)
              hinner_abs
        _ = L * (M : ℝ) ^ 3 := by
            rw [intervalIntegral.integral_const_mul]
            congr 1
            have hanti : ∀ x ∈ Set.uIcc (X j) (X j + (M : ℝ)),
                HasDerivAt (fun x : ℝ => (x - X j) ^ 2 * (M : ℝ) / 2 + (x - X j) * ((M : ℝ) ^ 2 / 2))
                  ((x - X j) * (M : ℝ) + (M : ℝ) ^ 2 / 2) x := by
              intro x _
              have h1 : HasDerivAt (fun x : ℝ => (x - X j) ^ 2 * (M : ℝ) / 2)
                  ((2 * (x - X j) ^ 1 * 1 * (M : ℝ)) / 2) x :=
                ((((hasDerivAt_id x).sub_const (X j)).pow 2).mul_const (M : ℝ)).div_const 2
              have h2 : HasDerivAt (fun x : ℝ => (x - X j) * ((M : ℝ) ^ 2 / 2))
                  (1 * ((M : ℝ) ^ 2 / 2)) x :=
                ((hasDerivAt_id x).sub_const (X j)).mul_const ((M : ℝ) ^ 2 / 2)
              convert h1.add h2 using 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
              ((by fun_prop : Continuous fun x : ℝ => (x - X j) * (M : ℝ) + (M : ℝ) ^ 2 / 2).intervalIntegrable _ _)]
            ring
    calc (1 / (M : ℝ) ^ 2) * |∫ x in X j..(X j + (M : ℝ)), _|
        ≤ (1 / (M : ℝ) ^ 2) * (L * (M : ℝ) ^ 3) := mul_le_mul_of_nonneg_left houter (by positivity)
      _ = L * (M : ℝ) := by field_simp [hM_pos.ne']
  -- Step 4: Count tiles `N_x, N_y ≤ 3 * (R + M) / M` and finish
  have hNx_le : ((Finset.Icc j₀ j₁).card : ℝ) ≤ 3 * (R + (M : ℝ)) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos, Int.card_Icc]
    have hcast : (((j₁ + 1 - j₀).toNat : ℕ) : ℝ) = (j₁ : ℝ) - (j₀ : ℝ) + 1 := by
      have : (((j₁ + 1 - j₀).toNat : ℕ) : ℝ) = ((j₁ + 1 - j₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]; push_cast; ring
    rw [hcast]
    have hdiff : ((j₁ : ℝ) - (j₀ : ℝ) + 1) * (M : ℝ) = X j₁ - X j₀ + (M : ℝ) := by dsimp only [X]; ring
    linarith [hdiff, hX0_gt, hX1_lt]
  have hNy_le : ((Finset.Icc k₀ k₁).card : ℝ) ≤ 3 * (R + (M : ℝ)) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos, Int.card_Icc]
    have hcast : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) + 1 := by
      have : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]; push_cast; ring
    rw [hcast]
    have hdiff : ((k₁ : ℝ) - (k₀ : ℝ) + 1) * (M : ℝ) = Y k₁ - Y k₀ + (M : ℝ) := by dsimp only [Y]; ring
    linarith [hdiff, hY0_gt, hY1_lt]
  rw [hsum2d, hint2d, Finset.mul_sum]
  have hrew_sub : (∑ j ∈ Finset.Icc j₀ j₁, ∑ k ∈ Finset.Icc k₀ k₁, F (X j, Y k)) -
      (∑ j ∈ Finset.Icc j₀ j₁, (1 / (M : ℝ) ^ 2) * ∑ k ∈ Finset.Icc k₀ k₁,
        ∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) =
      ∑ j ∈ Finset.Icc j₀ j₁, ∑ k ∈ Finset.Icc k₀ k₁,
        (F (X j, Y k) - (1 / (M : ℝ) ^ 2) *
          ∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrew_sub]
  calc |∑ j ∈ Finset.Icc j₀ j₁, ∑ k ∈ Finset.Icc k₀ k₁, _|
      ≤ ∑ j ∈ Finset.Icc j₀ j₁, |∑ k ∈ Finset.Icc k₀ k₁, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc j₀ j₁, ∑ k ∈ Finset.Icc k₀ k₁,
          |F (X j, Y k) - (1 / (M : ℝ) ^ 2) *
            ∫ x in X j..(X j + (M : ℝ)), ∫ y in Y k..(Y k + (M : ℝ)), F (x, y)| :=
        Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j ∈ Finset.Icc j₀ j₁, ∑ _k ∈ Finset.Icc k₀ k₁, (L * (M : ℝ)) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => htile2d_err j k))
    _ = ((Finset.Icc j₀ j₁).card : ℝ) * ((Finset.Icc k₀ k₁).card : ℝ) * (L * (M : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (3 * (R + (M : ℝ)) / (M : ℝ)) * (3 * (R + (M : ℝ)) / (M : ℝ)) * (L * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hNx_le hNy_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 9 * L * (R + (M : ℝ)) ^ 2 / (M : ℝ) := by field_simp [hM_pos.ne']; ring
    _ ≤ 16 * L * (R + (M : ℝ)) ^ 2 / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hM_pos.le
        have : 0 ≤ L * (R + (M : ℝ)) ^ 2 := by positivity
        linarith

/-! ### Section 4: 1D Integration-by-Parts Fourier Decay and 2D Fourier Swap Helpers -/

lemma norm_cexp_fourier (θ : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * (θ : ℂ) = ((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma contDiff_iteratedDeriv_zero_outside {h : ℝ → ℝ} {n : ℕ} {a b : ℝ}
    (_hab : a < b) (hc : ContDiff ℝ (n : WithTop ℕ∞) h)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc a b → h t = 0) :
    ∀ k : ℕ, k ≤ n →
      (∀ t : ℝ, t < a ∨ b < t → iteratedDeriv k h t = 0) ∧
      iteratedDeriv k h a = 0 ∧ iteratedDeriv k h b = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hcont : Continuous h := hc.continuous
    have hout : ∀ t : ℝ, t < a ∨ b < t → iteratedDeriv 0 h t = 0 := by
      intro t ht; rw [iteratedDeriv_zero]
      exact hsupp t (fun hm => by rcases ht with h1 | h2 <;> linarith [hm.1, hm.2])
    have ha : iteratedDeriv 0 h a = 0 := by
      rw [iteratedDeriv_zero]
      have hlim := (hcont.continuousAt (x := a)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a))
      have hev : h =ᶠ[nhdsWithin a (Set.Iio a)] 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hsupp t (fun hm => by linarith [hm.1, Set.mem_Iio.mp ht])
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    have hb : iteratedDeriv 0 h b = 0 := by
      rw [iteratedDeriv_zero]
      have hlim := (hcont.continuousAt (x := b)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))
      have hev : h =ᶠ[nhdsWithin b (Set.Ioi b)] 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hsupp t (fun hm => by linarith [hm.2, Set.mem_Ioi.mp ht])
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    exact ⟨hout, ha, hb⟩
  | succ k ih =>
    intro hk
    have ihk := ih (Nat.le_of_succ_le hk)
    have hcont : Continuous (iteratedDeriv (k + 1) h) :=
      hc.continuous_iteratedDeriv (k + 1) (by exact_mod_cast hk)
    have hout : ∀ t : ℝ, t < a ∨ b < t → iteratedDeriv (k + 1) h t = 0 := by
      intro t ht; rw [iteratedDeriv_succ]
      rcases ht with hlt | hgt
      · have hev : iteratedDeriv k h =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [gt_mem_nhds hlt] with s hs; exact ihk.1 s (Or.inl hs)
        rw [hev.deriv_eq, deriv_const]
      · have hev : iteratedDeriv k h =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [lt_mem_nhds hgt] with s hs; exact ihk.1 s (Or.inr hs)
        rw [hev.deriv_eq, deriv_const]
    have ha : iteratedDeriv (k + 1) h a = 0 := by
      have hlim := (hcont.continuousAt (x := a)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a))
      have hev : iteratedDeriv (k + 1) h =ᶠ[nhdsWithin a (Set.Iio a)] 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact hout t (Or.inl (Set.mem_Iio.mp ht))
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    have hb : iteratedDeriv (k + 1) h b = 0 := by
      have hlim := (hcont.continuousAt (x := b)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))
      have hev : iteratedDeriv (k + 1) h =ᶠ[nhdsWithin b (Set.Ioi b)] 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact hout t (Or.inr (Set.mem_Ioi.mp ht))
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    exact ⟨hout, ha, hb⟩

lemma integral_exp_mul_ibp_once {h : ℝ → ℝ} {a b ξ : ℝ}
    (hξ : ξ ≠ 0) (hc1 : ContDiff ℝ 1 h) (ha : h a = 0) (hb : h b = 0) :
    ∫ t in a..b, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) =
      (1 / (2 * Real.pi * Complex.I * (ξ : ℂ))) *
        ∫ t in a..b, ((deriv h t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) := by
  let c : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  let u : ℝ → ℂ := fun t => (h t : ℂ)
  let u' : ℝ → ℂ := fun t => ((deriv h t : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t => (1 / c) * Complex.exp (c * (t : ℂ))
  let v' : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ))
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := fun t _ =>
    (hc1.differentiable (by norm_num) t).hasDerivAt.ofReal_comp
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := fun t _ => by
    have hct : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have hmul := hct.cexp.const_mul (1 / c)
    convert hmul using 1; dsimp only [v']; field_simp [hc_ne]
  have hu'_cont : Continuous u' := Complex.continuous_ofReal.comp (hc1.continuous_deriv le_rfl)
  have hv'_cont : Continuous v' := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hv'_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hrewrite_lhs : (∫ t in a..b, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))) =
      ∫ t in a..b, u t * v' t :=
    intervalIntegral.integral_congr (fun t _ => by dsimp only [u, v', c]; congr 2; ring)
  have hrewrite_rhs : (∫ t in a..b, u' t * v t) =
      (1 / c) * ∫ t in a..b, ((deriv h t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    dsimp only [u', v, c]
    rw [show -2 * ↑Real.pi * Complex.I * ↑ξ * ↑t = -2 * ↑Real.pi * Complex.I * (↑ξ * ↑t) by ring]; ring
  rw [hrewrite_lhs, hibp, hrewrite_rhs]
  have hua : u a = 0 := by dsimp only [u]; rw [ha]; simp
  have hub : u b = 0 := by dsimp only [u]; rw [hb]; simp
  rw [hua, hub, zero_mul, zero_mul, sub_self, zero_sub]
  have hneg : -(1 / c) = 1 / (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
    dsimp only [c]
    have hden : (2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
    field_simp [hc_ne, hden]
  rw [← neg_mul, hneg]

lemma integral_exp_mul_ibp_four {h : ℝ → ℝ} {a b ξ : ℝ}
    (hab : a < b) (hξ : ξ ≠ 0) (hc4 : ContDiff ℝ 4 h)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc a b → h t = 0) :
    ∫ t : ℝ, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) =
      (1 / (2 * Real.pi * Complex.I * (ξ : ℂ))) ^ 4 *
        ∫ t : ℝ, ((iteratedDeriv 4 h t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) := by
  have hz := contDiff_iteratedDeriv_zero_outside (n := 4) hab (by exact_mod_cast hc4) hsupp
  have hto_int : ∀ g : ℝ → ℝ, (∀ t : ℝ, t < a ∨ b < t → g t = 0) →
      ∫ t : ℝ, (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) =
        ∫ t in a..b, (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) := by
    intro g hg
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      have hor : t < a ∨ b < t := by by_contra hnot; push Not at hnot; exact ht ⟨hnot.1, hnot.2⟩
      simp [hg t hor])
  rw [hto_int h (by simpa [iteratedDeriv_zero] using (hz 0 (by omega)).1),
      hto_int (iteratedDeriv 4 h) (hz 4 le_rfl).1]
  have hc3 : ContDiff ℝ 3 (deriv h) :=
    (contDiff_succ_iff_deriv.mp (by exact_mod_cast hc4 : ContDiff ℝ ((3 : ℕ) + 1 : WithTop ℕ∞) h)).2.2
  have hc2 : ContDiff ℝ 2 (iteratedDeriv 2 h) := by
    have hd := (contDiff_succ_iff_deriv.mp (by exact_mod_cast hc3 : ContDiff ℝ ((2 : ℕ) + 1 : WithTop ℕ∞) (deriv h))).2.2
    rwa [show deriv (deriv h) = iteratedDeriv 2 h by rw [iteratedDeriv_succ, iteratedDeriv_one]] at hd
  have hc1_3 : ContDiff ℝ 1 (iteratedDeriv 3 h) := by
    have hd := (contDiff_succ_iff_deriv.mp (by exact_mod_cast hc2 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) (iteratedDeriv 2 h))).2.2
    rwa [show deriv (iteratedDeriv 2 h) = iteratedDeriv 3 h from (iteratedDeriv_succ (n := 2)).symm] at hd
  have step0 := integral_exp_mul_ibp_once (a := a) (b := b) hξ (hc4.of_le (by norm_num))
    (by simpa [iteratedDeriv_zero] using (hz 0 (by omega)).2.1)
    (by simpa [iteratedDeriv_zero] using (hz 0 (by omega)).2.2)
  have step1 := integral_exp_mul_ibp_once (a := a) (b := b) hξ
    (by rw [iteratedDeriv_one]; exact hc3.of_le (by norm_num))
    (hz 1 (by omega)).2.1 (hz 1 (by omega)).2.2
  have step2 := integral_exp_mul_ibp_once (a := a) (b := b) hξ (hc2.of_le (by norm_num))
    (hz 2 (by omega)).2.1 (hz 2 (by omega)).2.2
  have step3 := integral_exp_mul_ibp_once (a := a) (b := b) hξ hc1_3
    (hz 3 (by omega)).2.1 (hz 3 (by omega)).2.2
  rw [show deriv h = iteratedDeriv 1 h by rw [iteratedDeriv_one]] at step0
  rw [(iteratedDeriv_succ (n := 1)).symm] at step1
  rw [(iteratedDeriv_succ (n := 2)).symm] at step2
  rw [(iteratedDeriv_succ (n := 3)).symm] at step3
  rw [step0, step1, step2, step3]; ring

lemma norm_integral_exp_1d_direct {h : ℝ → ℝ} {a b M0 : ℝ}
    (hab : a < b) (_hM0_nn : 0 ≤ M0)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc a b → h t = 0)
    (hM0 : ∀ t ∈ Set.Icc a b, |h t| ≤ M0) (ξ : ℝ) :
    ‖∫ t : ℝ, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖ ≤
      (b - a) * M0 := by
  have heq : ∫ t : ℝ, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) =
      ∫ t in a..b, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) := by
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [hsupp t ht])
  rw [heq]
  have hbd : ∀ t ∈ Set.uIoc a b,
      ‖(h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖ ≤ M0 := by
    intro t ht
    rw [Set.uIoc_of_le hab.le] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul, norm_cexp_fourier, mul_one]
    exact hM0 t ⟨ht.1.le, ht.2⟩
  calc ‖∫ t in a..b, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖
      ≤ M0 * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (b - a) * M0 := by rw [abs_of_pos (sub_pos.mpr hab)]; ring

lemma norm_integral_exp_1d_ibp4_le {h : ℝ → ℝ} {a b M4 ξ : ℝ}
    (hab : a < b) (hM4_nn : 0 ≤ M4) (hξ : ξ ≠ 0) (hc4 : ContDiff ℝ 4 h)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc a b → h t = 0)
    (hM4 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 4 h t| ≤ M4) :
    ‖∫ t : ℝ, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖ ≤
      (b - a) * M4 / ((2 * Real.pi * |ξ|) ^ 4) := by
  rw [integral_exp_mul_ibp_four hab hξ hc4 hsupp, norm_mul, norm_pow, norm_div, norm_one]
  have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; norm_num
  rw [hden]
  have hz4 := (contDiff_iteratedDeriv_zero_outside (n := 4) hab (by exact_mod_cast hc4) hsupp 4 le_rfl).1
  have hsupp4 : ∀ t : ℝ, t ∉ Set.Icc a b → iteratedDeriv 4 h t = 0 := fun t ht =>
    hz4 t (by by_contra hnot; push Not at hnot; exact ht ⟨hnot.1, hnot.2⟩)
  have hdir := norm_integral_exp_1d_direct hab hM4_nn hsupp4 hM4 ξ
  calc (1 / (2 * Real.pi * |ξ|)) ^ 4 *
          ‖∫ t : ℝ, ((iteratedDeriv 4 h t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖
      ≤ (1 / (2 * Real.pi * |ξ|)) ^ 4 * ((b - a) * M4) :=
        mul_le_mul_of_nonneg_left hdir (by positivity)
    _ = (b - a) * M4 / ((2 * Real.pi * |ξ|) ^ 4) := by rw [one_div, inv_pow]; ring

lemma norm_integral_exp_1d_decay_le {h : ℝ → ℝ} {a b M0 M4 : ℝ}
    (hab : a < b) (hM0_nn : 0 ≤ M0) (hM4_nn : 0 ≤ M4) (hc4 : ContDiff ℝ 4 h)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc a b → h t = 0)
    (hM0 : ∀ t ∈ Set.Icc a b, |h t| ≤ M0)
    (hM4 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 4 h t| ≤ M4) (ξ : ℝ) :
    ‖∫ t : ℝ, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖ ≤
      8 * (M0 + M4 * (b - a) ^ 4) * (b - a) / (1 + |ξ| * (b - a)) ^ 4 := by
  set I := ‖∫ t : ℝ, (h t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ)))‖
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  rw [le_div_iff₀ (by positivity : 0 < (1 + |ξ| * L) ^ 4)]
  have h0 : I ≤ L * M0 := norm_integral_exp_1d_direct hab hM0_nn hsupp hM0 ξ
  have h4 : I * (|ξ| * L) ^ 4 ≤ L * M4 * L ^ 4 := by
    by_cases hξ : ξ = 0
    · rw [hξ, abs_zero, zero_mul, zero_pow (by norm_num), mul_zero]; positivity
    · have hibp := norm_integral_exp_1d_ibp4_le hab hM4_nn hξ hc4 hsupp hM4
      have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 :=
        one_le_pow₀ (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)
      have hmul := mul_le_mul_of_nonneg_right hibp (show 0 ≤ (|ξ| * L) ^ 4 by positivity)
      have hsimp : L * M4 / ((2 * Real.pi * |ξ|) ^ 4) * (|ξ| * L) ^ 4 = L * M4 * L ^ 4 / (2 * Real.pi) ^ 4 := by
        have hne : (|ξ| : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (abs_pos.mpr hξ).ne'
        have hpne : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
        rw [mul_pow, mul_pow]; field_simp [hne, hpne]
      rw [hsimp] at hmul
      exact hmul.trans (div_le_self (by positivity) h2pi)
  have hpow : (1 + |ξ| * L) ^ 4 ≤ 8 * (1 + (|ξ| * L) ^ 4) := by
    have h1 : (1 + |ξ| * L) ^ 2 ≤ 2 * (1 + (|ξ| * L) ^ 2) := by nlinarith [sq_nonneg (1 - |ξ| * L)]
    have h2 : (1 + (|ξ| * L) ^ 2) ^ 2 ≤ 2 * (1 + (|ξ| * L) ^ 4) := by nlinarith [sq_nonneg (1 - (|ξ| * L) ^ 2)]
    rw [show (1 + |ξ| * L) ^ 4 = ((1 + |ξ| * L) ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (1 + |ξ| * L)]
  calc I * (1 + |ξ| * L) ^ 4
      ≤ I * (8 * (1 + (|ξ| * L) ^ 4)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 8 * (I + I * (|ξ| * L) ^ 4) := by ring
    _ ≤ 8 * (L * M0 + L * M4 * L ^ 4) := by linarith
    _ = 8 * (M0 + M4 * L ^ 4) * L := by ring

lemma fourier2d_shear_eq (Φ : ℝ × ℝ → ℝ) (α_r ξ₁ ξ₂ : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, (Φ (x, y) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (x : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))) =
      ∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((((ξ₁ + α_r * ξ₂ : ℝ) : ℂ) * (v : ℂ)))) *
        ∫ u : ℝ, (Φ (v, α_r * v + u) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((ξ₂ : ℂ) * (u : ℂ)))) := by
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  dsimp only
  have hshift := MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume)
    (fun y : ℝ => (Φ (v, y) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (v : ℂ) + (ξ₂ : ℂ) * (y : ℂ)))))
    (α_r * v)
  rw [← hshift, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  dsimp only
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (((ξ₁ : ℂ) * (v : ℂ) + (ξ₂ : ℂ) * ((α_r * v + u : ℝ) : ℂ)))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((((ξ₁ + α_r * ξ₂ : ℝ) : ℂ) * (v : ℂ)))) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ₂ : ℂ) * (u : ℂ)))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma fourier2d_swap_rect {g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hg_cont : Continuous g)
    (hsupp : ∀ v u : ℝ, (v ∉ Set.Icc a₁ b₁ ∨ u ∉ Set.Icc a₂ b₂) → g (v, u) = 0)
    (ξ_v ξ_u : ℝ) :
    (∫ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
      ∫ u : ℝ, (g (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ))))) =
    ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) *
      ∫ v : ℝ, (g (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) := by
  have hint : MeasureTheory.Integrable
      (Function.uncurry (fun v u : ℝ =>
        (g (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ) + (ξ_u : ℂ) * (u : ℂ))))))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hcont_f : Continuous (fun p : ℝ × ℝ =>
        (g p : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (p.1 : ℂ) + (ξ_u : ℂ) * (p.2 : ℂ))))) :=
      (Complex.continuous_ofReal.comp hg_cont).mul (Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))
    refine hcont_f.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) (fun p hp => ?_))
    by_contra hnot
    have hor : p.1 ∉ Set.Icc a₁ b₁ ∨ p.2 ∉ Set.Icc a₂ b₂ := by
      by_contra hb; push Not at hb; exact hnot ⟨hb.1, hb.2⟩
    simp [Function.mem_support, hsupp p.1 p.2 hor] at hp
  have h1 : ∀ v : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
      ∫ u : ℝ, (g (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) =
      ∫ u : ℝ, (g (v, u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ) + (ξ_u : ℂ) * (u : ℂ)))) := fun v => by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ) + (ξ_u : ℂ) * (u : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have h2 : ∀ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) *
      ∫ v : ℝ, (g (v, u) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) =
      ∫ v : ℝ, (g (v, u) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ) + (ξ_u : ℂ) * (u : ℂ)))) := fun u => by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    dsimp only
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (((ξ_u : ℂ) * (u : ℂ)))) *
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * (((ξ_v : ℂ) * (v : ℂ) + (ξ_u : ℂ) * (u : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← hexp]; ring
  simp_rw [h1, h2]
  exact MeasureTheory.integral_integral_swap hint

lemma norm_integral_exp_outer_le {F : ℝ → ℂ} {a b M ξ : ℝ} (hab : a ≤ b)
    (hFsupp : ∀ t : ℝ, t ∉ Set.Icc a b → F t = 0)
    (hFM : ∀ t ∈ Set.Icc a b, ‖F t‖ ≤ M) :
    ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * F t‖ ≤ (b - a) * M := by
  have heq : (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * F t) =
      ∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * F t := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [hFsupp t ht])
  rw [heq]
  calc ‖∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (t : ℂ))) * F t‖
      ≤ M * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        rw [norm_mul, ← Complex.ofReal_mul, norm_cexp_fourier, one_mul]
        exact hFM t ⟨ht.1.le, ht.2⟩)
    _ = (b - a) * M := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
