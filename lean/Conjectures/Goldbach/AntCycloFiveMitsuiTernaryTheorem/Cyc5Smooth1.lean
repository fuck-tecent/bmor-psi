import Mathlib

/-!
# 1D `C^2` Smooth Step and Periodic Bump Functions

Part 1 of the smooth harmonic-analysis toolbox for Pillar 3 of Mitsui's ternary Goldbach theorem in
`Z[zeta_5]`:

1. Quintic `C^2` smooth step function `sm_step` (`10 u^3 - 15 u^4 + 6 u^5` on `[0, 1]`), with
   explicit derivatives `sm_step1`, `sm_step2`, sharp uniform bounds (`|sm_step1| ≤ 15/8`,
   `|sm_step2| ≤ 10`), monotonicity, symmetry, and unit integral `1/2`.
2. Compactly supported `C^2` bump `sm_bump0` (`sm_step ((u - (a - delta)) / delta) - sm_step ((u - b) / delta)`)
   and `1`-periodic `C^2` bump `sm_bump` (plus inner minorant `sm_bump_inner`), with exact integral
   `(b - a) + delta` and explicit derivative bounds `O(1 / delta)` and `O(1 / delta^2)`.
-/

namespace Cyc5Mitsui

open Real Set MeasureTheory Filter Topology

/-! ## Section 1: 1D `C^2` Smooth Step Function -/

/-- Auxiliary gluing lemma: matching left and right derivatives imply `HasDerivAt`. -/
lemma sm_hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hl : HasDerivWithinAt f f' (Iic a) a) (hr : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a := by
  have hu : HasDerivWithinAt f f' (Iic a ∪ Ici a) a := hl.union hr
  rw [Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

/-- Clamping helper onto `[0, 1]`. -/
noncomputable def sm_clamp (u : ℝ) : ℝ := max 0 (min 1 u)

lemma sm_clamp_nonneg (u : ℝ) : 0 ≤ sm_clamp u := le_max_left 0 _

lemma sm_clamp_le_one (u : ℝ) : sm_clamp u ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 u)

lemma sm_clamp_of_le_zero {u : ℝ} (hu : u ≤ 0) : sm_clamp u = 0 := by
  unfold sm_clamp
  rw [min_eq_right (by linarith), max_eq_left hu]

lemma sm_clamp_of_one_le {u : ℝ} (hu : 1 ≤ u) : sm_clamp u = 1 := by
  unfold sm_clamp
  rw [min_eq_left hu, max_eq_right (by norm_num)]

lemma sm_clamp_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : sm_clamp u = u := by
  unfold sm_clamp
  rw [min_eq_right h1, max_eq_right h0]

lemma sm_clamp_continuous : Continuous sm_clamp := by
  unfold sm_clamp
  fun_prop

/-- Quintic `C^2` smooth step function: `0` for `u ≤ 0`, `1` for `u ≥ 1`, and
`10 u^3 - 15 u^4 + 6 u^5` on `[0, 1]`. -/
noncomputable def sm_step (u : ℝ) : ℝ :=
  let t := sm_clamp u
  10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

/-- Explicit first derivative of `sm_step`: `30 t^2 (1 - t)^2` on `[0, 1]`, `0` outside. -/
noncomputable def sm_step1 (u : ℝ) : ℝ :=
  let t := sm_clamp u
  30 * t ^ 2 * (1 - t) ^ 2

/-- Explicit second derivative of `sm_step`: `60 t (1 - t) (1 - 2 t)` on `[0, 1]`, `0` outside. -/
noncomputable def sm_step2 (u : ℝ) : ℝ :=
  let t := sm_clamp u
  60 * t * (1 - t) * (1 - 2 * t)

lemma sm_step_zero_of_le {u : ℝ} (hu : u ≤ 0) : sm_step u = 0 := by
  simp [sm_step, sm_clamp_of_le_zero hu]

lemma sm_step_one_of_ge {u : ℝ} (hu : 1 ≤ u) : sm_step u = 1 := by
  simp [sm_step, sm_clamp_of_one_le hu]
  norm_num

lemma sm_step_eq_poly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    sm_step u = 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
  simp [sm_step, sm_clamp_of_mem h0 h1]

lemma sm_step1_zero_of_le {u : ℝ} (hu : u ≤ 0) : sm_step1 u = 0 := by
  simp [sm_step1, sm_clamp_of_le_zero hu]

lemma sm_step1_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : sm_step1 u = 0 := by
  simp [sm_step1, sm_clamp_of_one_le hu]

lemma sm_step1_eq_poly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    sm_step1 u = 30 * u ^ 2 * (1 - u) ^ 2 := by
  simp [sm_step1, sm_clamp_of_mem h0 h1]

lemma sm_step2_zero_of_le {u : ℝ} (hu : u ≤ 0) : sm_step2 u = 0 := by
  simp [sm_step2, sm_clamp_of_le_zero hu]

lemma sm_step2_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : sm_step2 u = 0 := by
  simp [sm_step2, sm_clamp_of_one_le hu]

lemma sm_step2_eq_poly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    sm_step2 u = 60 * u * (1 - u) * (1 - 2 * u) := by
  simp [sm_step2, sm_clamp_of_mem h0 h1]

lemma sm_step_continuous : Continuous sm_step := by
  unfold sm_step
  have hc := sm_clamp_continuous
  fun_prop

lemma sm_step1_continuous : Continuous sm_step1 := by
  unfold sm_step1
  have hc := sm_clamp_continuous
  fun_prop

lemma sm_step2_continuous : Continuous sm_step2 := by
  unfold sm_step2
  have hc := sm_clamp_continuous
  fun_prop

lemma sm_step_symm (u : ℝ) : sm_step (1 - u) = 1 - sm_step u := by
  by_cases h0 : u ≤ 0
  · rw [sm_step_zero_of_le h0, sm_step_one_of_ge (by linarith)]; ring
  · have h0' : 0 < u := not_le.mp h0
    by_cases h1 : 1 ≤ u
    · rw [sm_step_one_of_ge h1, sm_step_zero_of_le (by linarith)]; ring
    · have h1' : u < 1 := not_le.mp h1
      rw [sm_step_eq_poly h0'.le h1'.le, sm_step_eq_poly (by linarith) (by linarith)]
      ring

lemma sm_step_nonneg (u : ℝ) : 0 ≤ sm_step u := by
  unfold sm_step
  set t := sm_clamp u
  have ht0 : 0 ≤ t := sm_clamp_nonneg u
  have ht1 : t ≤ 1 := sm_clamp_le_one u
  have hfac : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 =
      t ^ 3 * (6 * (t - 1) ^ 2 + 3 * (1 - t) + 1) := by ring
  rw [hfac]
  have h1 : 0 ≤ 6 * (t - 1) ^ 2 + 3 * (1 - t) + 1 := by nlinarith
  exact mul_nonneg (pow_nonneg ht0 3) h1

lemma sm_step_le_one (u : ℝ) : sm_step u ≤ 1 := by
  have h := sm_step_nonneg (1 - u)
  rw [sm_step_symm] at h
  linarith

lemma sm_step1_nonneg (u : ℝ) : 0 ≤ sm_step1 u := by
  unfold sm_step1
  positivity

lemma sm_step1_le (u : ℝ) : sm_step1 u ≤ 15 / 8 := by
  unfold sm_step1
  set t := sm_clamp u
  have ht0 : 0 ≤ t := sm_clamp_nonneg u
  have ht1 : t ≤ 1 := sm_clamp_le_one u
  have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hprod0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hsq : (t * (1 - t)) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
  nlinarith

lemma sm_step1_abs_le (u : ℝ) : |sm_step1 u| ≤ 15 / 8 := by
  rw [abs_of_nonneg (sm_step1_nonneg u)]
  exact sm_step1_le u

lemma sm_step2_abs_le (u : ℝ) : |sm_step2 u| ≤ 10 := by
  unfold sm_step2
  set t := sm_clamp u
  have ht0 : 0 ≤ t := sm_clamp_nonneg u
  have ht1 : t ≤ 1 := sm_clamp_le_one u
  set s := 1 - 2 * t
  have hs1 : -1 ≤ s := by dsimp [s]; linarith
  have hs2 : s ≤ 1 := by dsimp [s]; linarith
  have hs_sq : s ^ 2 ≤ 1 := by nlinarith
  have heq : 60 * t * (1 - t) * (1 - 2 * t) = 15 * s * (1 - s ^ 2) := by
    dsimp [s]; ring
  rw [heq, abs_le]
  have hkey : (15 * s * (1 - s ^ 2)) ^ 2 ≤ 10 ^ 2 := by
    have h4 : 0 ≤ 4 - 3 * s ^ 2 := by nlinarith
    have hsq : 0 ≤ (3 * s ^ 2 - 1) ^ 2 * (4 - 3 * s ^ 2) :=
      mul_nonneg (sq_nonneg _) h4
    nlinarith
  constructor <;> nlinarith

lemma sm_step_hasDerivAt (u : ℝ) : HasDerivAt sm_step (sm_step1 u) u := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 10 * y ^ 3 - 15 * y ^ 4 + 6 * y ^ 5)
      (30 * x ^ 2 * (1 - x) ^ 2) x := by
    intro x
    have h1 := ((hasDerivAt_pow 3 x).const_mul (10 : ℝ)).sub ((hasDerivAt_pow 4 x).const_mul (15 : ℝ))
    have h2 := h1.add ((hasDerivAt_pow 5 x).const_mul (6 : ℝ))
    have heq : (10 : ℝ) * ((3 : ℕ) * x ^ (3 - 1)) - 15 * ((4 : ℕ) * x ^ (4 - 1)) +
        6 * ((5 : ℕ) * x ^ (5 - 1)) = 30 * x ^ 2 * (1 - x) ^ 2 := by push_cast; ring
    rwa [heq] at h2
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · rw [sm_step1_zero_of_le hu0.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu0] with y hy
    exact sm_step_zero_of_le (le_of_lt hy)
  · rw [sm_step1_zero_of_le le_rfl]
    refine sm_hasDerivAt_of_Iic_Ici ?_ ?_
    · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (sm_step_zero_of_le le_rfl)
      intro y hy
      exact sm_step_zero_of_le hy
    · have hp : HasDerivWithinAt (fun y : ℝ => 10 * y ^ 3 - 15 * y ^ 4 + 6 * y ^ 5) 0 (Ici 0) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq ?_ (by simp [sm_step_zero_of_le le_rfl])
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with y hy
      exact sm_step_eq_poly hy.1 (le_of_lt hy.2)
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · rw [sm_step1_eq_poly hu0.le hu1.le]
      refine (hpoly u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu0 hu1] with y hy
      exact sm_step_eq_poly (le_of_lt hy.1) (le_of_lt hy.2)
    · rw [sm_step1_zero_of_ge le_rfl]
      refine sm_hasDerivAt_of_Iic_Ici ?_ ?_
      · have hp : HasDerivWithinAt (fun y : ℝ => 10 * y ^ 3 - 15 * y ^ 4 + 6 * y ^ 5) 0 (Iic 1) 1 := by
          simpa using (hpoly 1).hasDerivWithinAt (s := Iic 1)
        refine hp.congr_of_eventuallyEq ?_ (by rw [sm_step_one_of_ge le_rfl]; norm_num)
        filter_upwards [inter_mem_nhdsWithin (Iic (1 : ℝ)) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
          with y hy
        exact sm_step_eq_poly (le_of_lt hy.2) hy.1
      · refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr ?_ (sm_step_one_of_ge le_rfl)
        intro y hy
        exact sm_step_one_of_ge hy
    · rw [sm_step1_zero_of_ge hu1.le]
      refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu1] with y hy
      exact sm_step_one_of_ge (le_of_lt hy)

lemma sm_step1_hasDerivAt (u : ℝ) : HasDerivAt sm_step1 (sm_step2 u) u := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 30 * y ^ 2 * (1 - y) ^ 2)
      (60 * x * (1 - x) * (1 - 2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 30 * y ^ 2) (60 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (30 : ℝ)
      have heq : 30 * ((2 : ℕ) * x ^ (2 - 1)) = 60 * x := by push_cast; ring
      rwa [heq] at h
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hsq := (hasDerivAt_pow 2 (1 - x)).comp x hsub
      have hval : (2 : ℕ) * (1 - x) ^ (2 - 1) * (-1) = -2 * (1 - x) := by push_cast; ring
      rw [hval] at hsq
      exact hsq
    have hmul := h1.mul h2
    have hval : 60 * x * (1 - x) ^ 2 + 30 * x ^ 2 * (-2 * (1 - x)) =
        60 * x * (1 - x) * (1 - 2 * x) := by ring
    rwa [hval] at hmul
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · rw [sm_step2_zero_of_le hu0.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu0] with y hy
    exact sm_step1_zero_of_le (le_of_lt hy)
  · rw [sm_step2_zero_of_le le_rfl]
    refine sm_hasDerivAt_of_Iic_Ici ?_ ?_
    · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (sm_step1_zero_of_le le_rfl)
      intro y hy
      exact sm_step1_zero_of_le hy
    · have hp : HasDerivWithinAt (fun y : ℝ => 30 * y ^ 2 * (1 - y) ^ 2) 0 (Ici 0) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt (s := Ici 0)
      refine hp.congr_of_eventuallyEq ?_ (by simp [sm_step1_zero_of_le le_rfl])
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with y hy
      exact sm_step1_eq_poly hy.1 (le_of_lt hy.2)
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · rw [sm_step2_eq_poly hu0.le hu1.le]
      refine (hpoly u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu0 hu1] with y hy
      exact sm_step1_eq_poly (le_of_lt hy.1) (le_of_lt hy.2)
    · rw [sm_step2_zero_of_ge le_rfl]
      refine sm_hasDerivAt_of_Iic_Ici ?_ ?_
      · have hp : HasDerivWithinAt (fun y : ℝ => 30 * y ^ 2 * (1 - y) ^ 2) 0 (Iic 1) 1 := by
          simpa using (hpoly 1).hasDerivWithinAt (s := Iic 1)
        refine hp.congr_of_eventuallyEq ?_ (by simp [sm_step1_zero_of_ge le_rfl])
        filter_upwards [inter_mem_nhdsWithin (Iic (1 : ℝ)) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
          with y hy
        exact sm_step1_eq_poly (le_of_lt hy.2) hy.1
      · refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (sm_step1_zero_of_ge le_rfl)
        intro y hy
        exact sm_step1_zero_of_ge hy
    · rw [sm_step2_zero_of_ge hu1.le]
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu1] with y hy
      exact sm_step1_zero_of_ge (le_of_lt hy)

lemma sm_step_deriv : deriv sm_step = sm_step1 := by
  ext u
  exact (sm_step_hasDerivAt u).deriv

lemma sm_step1_deriv : deriv sm_step1 = sm_step2 := by
  ext u
  exact (sm_step1_hasDerivAt u).deriv

lemma sm_step_contDiff : ContDiff ℝ 2 sm_step := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (sm_step_hasDerivAt u).differentiableAt, fun h => by simp at h, ?_⟩
  rw [sm_step_deriv]
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (sm_step1_hasDerivAt u).differentiableAt, fun h => by simp at h, ?_⟩
  rw [sm_step1_deriv]
  simpa [contDiff_zero] using sm_step2_continuous

lemma sm_step_mono : Monotone sm_step :=
  monotone_of_deriv_nonneg (fun u => (sm_step_hasDerivAt u).differentiableAt)
    (fun u => by rw [sm_step_deriv]; exact sm_step1_nonneg u)

lemma sm_step_integral_unit : ∫ u in (0 : ℝ)..1, sm_step u = 1 / 2 := by
  have h1 : ∫ u in (0 : ℝ)..1, sm_step u = ∫ u in (0 : ℝ)..1, sm_step (1 - u) := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => sm_step u) (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self] at h
    exact h.symm
  have h2 : ∫ u in (0 : ℝ)..1, sm_step (1 - u) = ∫ u in (0 : ℝ)..1, (1 - sm_step u) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact sm_step_symm u
  rw [h2, intervalIntegral.integral_sub intervalIntegrable_const
      (sm_step_continuous.intervalIntegrable 0 1)] at h1
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
  linarith

/-! ## Section 2: 1D Compactly Supported Bump and `1`-Periodic `C^2` Bump -/

/-- Compactly supported 1D `C^2` bump on `ℝ`: equals `1` on `[a, b]` and `0` outside
`[a - delta, b + delta]`. Defined linearly as a difference of two shifted/rescaled copies of
`sm_step`. -/
noncomputable def sm_bump0 (a b δ u : ℝ) : ℝ :=
  sm_step ((u - (a - δ)) / δ) - sm_step ((u - b) / δ)

/-- Explicit first derivative of `sm_bump0`. -/
noncomputable def sm_bump0_d1 (a b δ u : ℝ) : ℝ :=
  (1 / δ) * sm_step1 ((u - (a - δ)) / δ) - (1 / δ) * sm_step1 ((u - b) / δ)

/-- Explicit second derivative of `sm_bump0`. -/
noncomputable def sm_bump0_d2 (a b δ u : ℝ) : ℝ :=
  (1 / δ ^ 2) * sm_step2 ((u - (a - δ)) / δ) - (1 / δ ^ 2) * sm_step2 ((u - b) / δ)

lemma sm_bump0_continuous (a b δ : ℝ) : Continuous (sm_bump0 a b δ) := by
  unfold sm_bump0
  have h1 : Continuous (fun u : ℝ => (u - (a - δ)) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  have h2 : Continuous (fun u : ℝ => (u - b) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  exact (sm_step_continuous.comp h1).sub (sm_step_continuous.comp h2)

lemma sm_bump0_d1_continuous (a b δ : ℝ) : Continuous (sm_bump0_d1 a b δ) := by
  unfold sm_bump0_d1
  have h1 : Continuous (fun u : ℝ => (u - (a - δ)) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  have h2 : Continuous (fun u : ℝ => (u - b) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  exact (continuous_const.mul (sm_step1_continuous.comp h1)).sub
    (continuous_const.mul (sm_step1_continuous.comp h2))

lemma sm_bump0_d2_continuous (a b δ : ℝ) : Continuous (sm_bump0_d2 a b δ) := by
  unfold sm_bump0_d2
  have h1 : Continuous (fun u : ℝ => (u - (a - δ)) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  have h2 : Continuous (fun u : ℝ => (u - b) / δ) :=
    (continuous_id.sub continuous_const).div_const δ
  exact (continuous_const.mul (sm_step2_continuous.comp h1)).sub
    (continuous_const.mul (sm_step2_continuous.comp h2))

lemma sm_bump0_nonneg {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (u : ℝ) :
    0 ≤ sm_bump0 a b δ u := by
  unfold sm_bump0
  have hle : (u - b) / δ ≤ (u - (a - δ)) / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith [sm_step_mono hle]

lemma sm_bump0_le_one (a b δ u : ℝ) : sm_bump0 a b δ u ≤ 1 := by
  unfold sm_bump0
  linarith [sm_step_le_one ((u - (a - δ)) / δ), sm_step_nonneg ((u - b) / δ)]

lemma sm_bump0_eq_one {a b δ u : ℝ} (hδ : 0 < δ) (ha : a ≤ u) (hb : u ≤ b) :
    sm_bump0 a b δ u = 1 := by
  unfold sm_bump0
  have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [sm_step_one_of_ge h1, sm_step_zero_of_le h2, sub_zero]

lemma sm_bump0_eq_zero_left {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hu : u ≤ a - δ) :
    sm_bump0 a b δ u = 0 := by
  unfold sm_bump0
  have h1 : (u - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [sm_step_zero_of_le h1, sm_step_zero_of_le h2, sub_zero]

lemma sm_bump0_eq_zero_right {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hu : b + δ ≤ u) :
    sm_bump0 a b δ u = 0 := by
  unfold sm_bump0
  have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ (u - b) / δ := (one_le_div hδ).mpr (by linarith)
  rw [sm_step_one_of_ge h1, sm_step_one_of_ge h2, sub_self]

lemma sm_bump0_d1_eq_zero_left {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hu : u ≤ a - δ) :
    sm_bump0_d1 a b δ u = 0 := by
  unfold sm_bump0_d1
  have h1 : (u - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [sm_step1_zero_of_le h1, sm_step1_zero_of_le h2]; ring

lemma sm_bump0_d1_eq_zero_right {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hu : b + δ ≤ u) :
    sm_bump0_d1 a b δ u = 0 := by
  unfold sm_bump0_d1
  have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ (u - b) / δ := (one_le_div hδ).mpr (by linarith)
  rw [sm_step1_zero_of_ge h1, sm_step1_zero_of_ge h2]; ring

lemma sm_bump0_d2_eq_zero_left {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hu : u ≤ a - δ) :
    sm_bump0_d2 a b δ u = 0 := by
  unfold sm_bump0_d2
  have h1 : (u - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [sm_step2_zero_of_le h1, sm_step2_zero_of_le h2]; ring

lemma sm_bump0_d2_eq_zero_right {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hu : b + δ ≤ u) :
    sm_bump0_d2 a b δ u = 0 := by
  unfold sm_bump0_d2
  have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ (u - b) / δ := (one_le_div hδ).mpr (by linarith)
  rw [sm_step2_zero_of_ge h1, sm_step2_zero_of_ge h2]; ring

lemma sm_bump0_hasDerivAt (a b δ u : ℝ) :
    HasDerivAt (sm_bump0 a b δ) (sm_bump0_d1 a b δ u) u := by
  have hlin1 : HasDerivAt (fun x : ℝ => (x - (a - δ)) / δ) (1 / δ) u :=
    ((hasDerivAt_id' u).sub_const (a - δ)).div_const δ
  have hlin2 : HasDerivAt (fun x : ℝ => (x - b) / δ) (1 / δ) u :=
    ((hasDerivAt_id' u).sub_const b).div_const δ
  have h1 := (sm_step_hasDerivAt ((u - (a - δ)) / δ)).comp u hlin1
  have h2 := (sm_step_hasDerivAt ((u - b) / δ)).comp u hlin2
  have hsub := h1.sub h2
  have hval : sm_step1 ((u - (a - δ)) / δ) * (1 / δ) - sm_step1 ((u - b) / δ) * (1 / δ) =
      sm_bump0_d1 a b δ u := by
    unfold sm_bump0_d1; ring
  rw [hval] at hsub
  exact hsub

lemma sm_bump0_d1_hasDerivAt (a b δ u : ℝ) :
    HasDerivAt (sm_bump0_d1 a b δ) (sm_bump0_d2 a b δ u) u := by
  have hlin1 : HasDerivAt (fun x : ℝ => (x - (a - δ)) / δ) (1 / δ) u :=
    ((hasDerivAt_id' u).sub_const (a - δ)).div_const δ
  have hlin2 : HasDerivAt (fun x : ℝ => (x - b) / δ) (1 / δ) u :=
    ((hasDerivAt_id' u).sub_const b).div_const δ
  have h1 := ((sm_step1_hasDerivAt ((u - (a - δ)) / δ)).comp u hlin1).const_mul (1 / δ)
  have h2 := ((sm_step1_hasDerivAt ((u - b) / δ)).comp u hlin2).const_mul (1 / δ)
  have hsub := h1.sub h2
  have hval : (1 / δ) * (sm_step2 ((u - (a - δ)) / δ) * (1 / δ)) -
      (1 / δ) * (sm_step2 ((u - b) / δ) * (1 / δ)) = sm_bump0_d2 a b δ u := by
    unfold sm_bump0_d2; ring
  rw [hval] at hsub
  exact hsub

lemma sm_bump0_d1_abs_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (u : ℝ) :
    |sm_bump0_d1 a b δ u| ≤ 15 / (8 * δ) := by
  unfold sm_bump0_d1
  by_cases hu : u ≤ b
  · have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [sm_step1_zero_of_le h2, mul_zero, sub_zero, abs_mul,
      abs_of_pos (one_div_pos.mpr hδ)]
    calc (1 / δ) * |sm_step1 ((u - (a - δ)) / δ)|
        ≤ (1 / δ) * (15 / 8) := mul_le_mul_of_nonneg_left (sm_step1_abs_le _) (by positivity)
      _ = 15 / (8 * δ) := by ring
  · have hu' : b < u := not_le.mp hu
    have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
    rw [sm_step1_zero_of_ge h1, mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_pos (one_div_pos.mpr hδ)]
    calc (1 / δ) * |sm_step1 ((u - b) / δ)|
        ≤ (1 / δ) * (15 / 8) := mul_le_mul_of_nonneg_left (sm_step1_abs_le _) (by positivity)
      _ = 15 / (8 * δ) := by ring

lemma sm_bump0_d2_abs_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (u : ℝ) :
    |sm_bump0_d2 a b δ u| ≤ 10 / δ ^ 2 := by
  unfold sm_bump0_d2
  by_cases hu : u ≤ b
  · have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [sm_step2_zero_of_le h2, mul_zero, sub_zero, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / δ ^ 2)]
    calc (1 / δ ^ 2) * |sm_step2 ((u - (a - δ)) / δ)|
        ≤ (1 / δ ^ 2) * 10 := mul_le_mul_of_nonneg_left (sm_step2_abs_le _) (by positivity)
      _ = 10 / δ ^ 2 := by ring
  · have hu' : b < u := not_le.mp hu
    have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
    rw [sm_step2_zero_of_ge h1, mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / δ ^ 2)]
    calc (1 / δ ^ 2) * |sm_step2 ((u - b) / δ)|
        ≤ (1 / δ ^ 2) * 10 := mul_le_mul_of_nonneg_left (sm_step2_abs_le _) (by positivity)
      _ = 10 / δ ^ 2 := by ring

/-- Exact integral of `sm_bump0 a b delta` over any interval `[c, d]` containing
`[a - delta, b + delta]`. -/
lemma sm_bump0_integral {a b δ c d : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hc : c ≤ a - δ) (hd : b + δ ≤ d) :
    ∫ u in c..d, sm_bump0 a b δ u = (b - a) + δ := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (sm_bump0 a b δ) volume x y :=
    fun x y => (sm_bump0_continuous a b δ).intervalIntegrable x y
  have hsplit1 : ∫ u in c..d, sm_bump0 a b δ u =
      (∫ u in c..(a - δ), sm_bump0 a b δ u) + (∫ u in (a - δ)..d, sm_bump0 a b δ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint c (a - δ)) (hint (a - δ) d)).symm
  have hsplit2 : ∫ u in (a - δ)..d, sm_bump0 a b δ u =
      (∫ u in (a - δ)..a, sm_bump0 a b δ u) + (∫ u in a..d, sm_bump0 a b δ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint (a - δ) a) (hint a d)).symm
  have hsplit3 : ∫ u in a..d, sm_bump0 a b δ u =
      (∫ u in a..b, sm_bump0 a b δ u) + (∫ u in b..d, sm_bump0 a b δ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b d)).symm
  have hsplit4 : ∫ u in b..d, sm_bump0 a b δ u =
      (∫ u in b..(b + δ), sm_bump0 a b δ u) + (∫ u in (b + δ)..d, sm_bump0 a b δ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint b (b + δ)) (hint (b + δ) d)).symm
  have hleft : ∫ u in c..(a - δ), sm_bump0 a b δ u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      rw [Set.uIcc_of_le hc] at hu
      exact sm_bump0_eq_zero_left hab hδ hu.2
  have hright : ∫ u in (b + δ)..d, sm_bump0 a b δ u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      rw [Set.uIcc_of_le hd] at hu
      exact sm_bump0_eq_zero_right hab hδ hu.1
  have hmid : ∫ u in a..b, sm_bump0 a b δ u = b - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact sm_bump0_eq_one hδ hu.1 hu.2
  have hramp1 : ∫ u in (a - δ)..a, sm_bump0 a b δ u = δ / 2 := by
    have hcongr : ∫ u in (a - δ)..a, sm_bump0 a b δ u =
        ∫ u in (a - δ)..a, sm_step ((u - (a - δ)) / δ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith : a - δ ≤ a)] at hu
      unfold sm_bump0
      have h2 : (u - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hδ.le
      rw [sm_step_zero_of_le h2, sub_zero]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun x => sm_step (x / δ)) (a - δ) (a := a - δ) (b := a)
    simp only [sub_self, sub_sub_cancel] at hsub
    rw [hsub]
    have hdiv := intervalIntegral.integral_comp_div (fun x => sm_step x) (c := δ) hδ.ne' (a := 0) (b := δ)
    simp only [zero_div, div_self hδ.ne', smul_eq_mul] at hdiv
    rw [hdiv, sm_step_integral_unit]
    ring
  have hramp2 : ∫ u in b..(b + δ), sm_bump0 a b δ u = δ / 2 := by
    have hcongr : ∫ u in b..(b + δ), sm_bump0 a b δ u =
        ∫ u in b..(b + δ), (1 - sm_step ((u - b) / δ)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith : b ≤ b + δ)] at hu
      unfold sm_bump0
      have h1 : 1 ≤ (u - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith [hu.1])
      rw [sm_step_one_of_ge h1]
    have hcont2 : Continuous (fun u : ℝ => sm_step ((u - b) / δ)) :=
      sm_step_continuous.comp ((continuous_id.sub continuous_const).div_const δ)
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
        (hcont2.intervalIntegrable b (b + δ))]
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one]
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun x => sm_step (x / δ)) b (a := b) (b := b + δ)
    simp only [sub_self, add_sub_cancel_left] at hsub
    rw [hsub]
    have hdiv := intervalIntegral.integral_comp_div (fun x => sm_step x) (c := δ) hδ.ne' (a := 0) (b := δ)
    simp only [zero_div, div_self hδ.ne', smul_eq_mul] at hdiv
    rw [hdiv, sm_step_integral_unit]
    ring
  rw [hsplit1, hsplit2, hsplit3, hsplit4, hleft, hright, hmid, hramp1, hramp2]
  ring

/-- `1`-periodic `C^2` bump on `ℝ`: agrees with `sm_bump0 a b delta` on `[a - delta, a - delta + 1]`
whenever `b - a + 2 * delta ≤ 1`. -/
noncomputable def sm_bump (a b δ u : ℝ) : ℝ :=
  sm_bump0 a b δ (a - δ + Int.fract (u - (a - δ)))

/-- Explicit first derivative of `sm_bump`. -/
noncomputable def sm_bump_d1 (a b δ u : ℝ) : ℝ :=
  sm_bump0_d1 a b δ (a - δ + Int.fract (u - (a - δ)))

/-- Explicit second derivative of `sm_bump`. -/
noncomputable def sm_bump_d2 (a b δ u : ℝ) : ℝ :=
  sm_bump0_d2 a b δ (a - δ + Int.fract (u - (a - δ)))

/-- Inner `1`-periodic `C^2` minorant of `[a, b]`: equals `1` on `[a + delta, b - delta] + Z`
and `0` outside `[a, b] + Z`. -/
noncomputable def sm_bump_inner (a b δ u : ℝ) : ℝ :=
  sm_bump (a + δ) (b - δ) δ u

lemma sm_bump_periodic (a b δ : ℝ) : Function.Periodic (sm_bump a b δ) 1 := by
  intro u
  unfold sm_bump
  have h : u + 1 - (a - δ) = (u - (a - δ)) + 1 := by ring
  rw [h, Int.fract_add_one]

lemma sm_bump_nonneg {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (u : ℝ) :
    0 ≤ sm_bump a b δ u :=
  sm_bump0_nonneg hab hδ _

lemma sm_bump_le_one (a b δ u : ℝ) : sm_bump a b δ u ≤ 1 :=
  sm_bump0_le_one a b δ _

lemma sm_bump_eq_bump0_of_Ico {a b δ u : ℝ} (h1 : a - δ ≤ u) (h2 : u < a - δ + 1) :
    sm_bump a b δ u = sm_bump0 a b δ u := by
  unfold sm_bump
  have hfr : Int.fract (u - (a - δ)) = u - (a - δ) :=
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr, add_sub_cancel]

lemma sm_bump_eq_bump0_of_Icc {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) (h1 : a - δ ≤ u) (h2 : u ≤ a - δ + 1) :
    sm_bump a b δ u = sm_bump0 a b δ u := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · unfold sm_bump
    have hsub : a - δ + 1 - (a - δ) = 1 := by ring
    rw [hsub, Int.fract_one, add_zero, sm_bump0_eq_zero_left hab hδ le_rfl,
      sm_bump0_eq_zero_right hab hδ (by linarith)]
  · exact sm_bump_eq_bump0_of_Ico h1 hlt

lemma sm_bump_eq_bump0_unit {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    sm_bump a b δ u = sm_bump0 a b δ u := by
  by_cases h1 : a - δ ≤ u
  · rcases eq_or_lt_of_le hu1 with rfl | hlt
    · by_cases hzero : a - δ = 0
      · have hlen : b - a + 2 * δ ≤ 1 := by linarith
        exact sm_bump_eq_bump0_of_Icc hab hδ hlen h1 (by linarith)
      · have hpos : 0 < a - δ := lt_of_le_of_ne ha0 (Ne.symm hzero)
        exact sm_bump_eq_bump0_of_Ico h1 (by linarith)
    · exact sm_bump_eq_bump0_of_Ico h1 (by linarith)
  · have h1' : u < a - δ := not_le.mp h1
    unfold sm_bump
    have hfr : Int.fract (u - (a - δ)) = u - (a - δ) + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⟨-1, ?_⟩⟩
      push_cast; ring
    rw [hfr, show a - δ + (u - (a - δ) + 1) = u + 1 by ring,
      sm_bump0_eq_zero_right hab hδ (by linarith),
      sm_bump0_eq_zero_left hab hδ h1'.le]

lemma sm_bump_eq_one {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) (k : ℤ) (h1 : a + k ≤ u) (h2 : u ≤ b + k) :
    sm_bump a b δ u = 1 := by
  have hper : sm_bump a b δ u = sm_bump a b δ (u - k) := by
    have h := (sm_bump_periodic a b δ).int_mul k (u - k)
    simpa [sub_add_cancel] using h
  rw [hper, sm_bump_eq_bump0_of_Icc hab hδ hlen (by linarith) (by linarith)]
  exact sm_bump0_eq_one hδ (by linarith) (by linarith)

lemma sm_bump_eq_zero_of_outside {a b δ u : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hu : ∀ k : ℤ, u < a - δ + k ∨ b + δ + k < u) :
    sm_bump a b δ u = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊u - (a - δ)⌋ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ u - (a - δ) := hk ▸ Int.floor_le _
  have hk2 : u - (a - δ) < (k : ℝ) + 1 := hk ▸ Int.lt_floor_add_one _
  have hper : sm_bump a b δ u = sm_bump a b δ (u - k) := by
    have h := (sm_bump_periodic a b δ).int_mul k (u - k)
    simpa [sub_add_cancel] using h
  rw [hper, sm_bump_eq_bump0_of_Ico (by linarith) (by linarith)]
  rcases hu k with hlt | hgt
  · exact sm_bump0_eq_zero_left hab hδ (by linarith)
  · exact sm_bump0_eq_zero_right hab hδ (by linarith)

/-- Local glue helper for any function `g : ℝ → ℝ` vanishing outside `(a - delta, b + delta)`
wrapped periodically as `g (a - delta + Int.fract (u - (a - delta)))`. -/
lemma sm_periodic_wrap_hasDerivAt {g g' : ℝ → ℝ} {a δ : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg0 : g (a - δ) = 0) (hg1 : g (a - δ + 1) = 0)
    (hg'0 : g' (a - δ) = 0) (hg'1 : g' (a - δ + 1) = 0)
    (u : ℝ) :
    HasDerivAt (fun x => g (a - δ + Int.fract (x - (a - δ))))
      (g' (a - δ + Int.fract (u - (a - δ)))) u := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊u - (a - δ)⌋ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ u - (a - δ) := hk ▸ Int.floor_le _
  have hk2 : u - (a - δ) < (k : ℝ) + 1 := hk ▸ Int.lt_floor_add_one _
  rcases eq_or_lt_of_le hk1 with hkeq | hklt
  · have hu : u = a - δ + k := by linarith
    have hfr_u : Int.fract (u - (a - δ)) = 0 := by
      rw [hu, add_sub_cancel_left]; exact Int.fract_intCast k
    rw [hfr_u, add_zero, hg'0]
    refine sm_hasDerivAt_of_Iic_Ici ?_ ?_
    · have hleft : HasDerivWithinAt (fun x : ℝ => g (x + (1 - (k : ℝ)))) 0 (Iic u) u := by
        have hcomp := (hg (u + (1 - (k : ℝ)))).comp_add_const u (1 - (k : ℝ))
        rw [show u + (1 - (k : ℝ)) = a - δ + 1 by linarith, hg'1] at hcomp
        exact hcomp.hasDerivWithinAt
      refine hleft.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin (Iic u) (Ioi_mem_nhds (by linarith : u - 1 < u))]
          with y hy
        have hy_le : y ≤ u := hy.1
        have hy_gt : u - 1 < y := hy.2
        rcases eq_or_lt_of_le hy_le with hyeq | hylt
        · rw [hyeq, hfr_u, add_zero, hg0, show u + (1 - (k : ℝ)) = a - δ + 1 by linarith, hg1]
        · have hfry : Int.fract (y - (a - δ)) = y - (a - δ) - ((k : ℝ) - 1) := by
            rw [Int.fract_eq_iff]
            refine ⟨by linarith, by linarith, ⟨k - 1, ?_⟩⟩
            push_cast; ring
          rw [hfry]; congr 1; ring
      · rw [hfr_u, add_zero, hg0, show u + (1 - (k : ℝ)) = a - δ + 1 by linarith, hg1]
    · have hright : HasDerivWithinAt (fun x : ℝ => g (x + -(k : ℝ))) 0 (Ici u) u := by
        have hcomp := (hg (u + -(k : ℝ))).comp_add_const u (-(k : ℝ))
        rw [show u + -(k : ℝ) = a - δ by linarith, hg'0] at hcomp
        exact hcomp.hasDerivWithinAt
      refine hright.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin (Ici u) (Iio_mem_nhds (by linarith : u < u + 1))]
          with y hy
        have hy_ge : u ≤ y := hy.1
        have hy_lt : y < u + 1 := hy.2
        have hfry : Int.fract (y - (a - δ)) = y - (a - δ) - (k : ℝ) := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
        rw [hfry]; congr 1; ring
      · rw [hfr_u, add_zero, show u + -(k : ℝ) = a - δ by linarith]
  · have hfr_u : Int.fract (u - (a - δ)) = u - (a - δ) - (k : ℝ) := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
    have hmain : HasDerivAt (fun x : ℝ => g (x + -(k : ℝ))) (g' (u + -(k : ℝ))) u :=
      (hg (u + -(k : ℝ))).comp_add_const u (-(k : ℝ))
    rw [hfr_u, show a - δ + (u - (a - δ) - (k : ℝ)) = u + -(k : ℝ) by ring]
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : a - δ + (k : ℝ) < u)
        (by linarith : u < a - δ + (k : ℝ) + 1)] with y hy
    have hfry : Int.fract (y - (a - δ)) = y - (a - δ) - (k : ℝ) := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hy.1], by linarith [hy.2], ⟨k, by ring⟩⟩
    rw [hfry]; congr 1; ring

lemma sm_periodic_wrap_continuous {g : ℝ → ℝ} {a δ : ℝ}
    (hg : Continuous g) (hmatch : g (a - δ) = g (a - δ + 1)) :
    Continuous (fun x => g (a - δ + Int.fract (x - (a - δ)))) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊u - (a - δ)⌋ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ u - (a - δ) := hk ▸ Int.floor_le _
  have hk2 : u - (a - δ) < (k : ℝ) + 1 := hk ▸ Int.lt_floor_add_one _
  rcases eq_or_lt_of_le hk1 with hkeq | hklt
  · have hu : u = a - δ + (k : ℝ) := by linarith
    have hfr_u : Int.fract (u - (a - δ)) = 0 := by
      rw [hu, add_sub_cancel_left]; exact Int.fract_intCast k
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hleft : ContinuousWithinAt (fun x : ℝ => g (x - (k : ℝ) + 1)) (Iio u) u :=
        (hg.comp ((continuous_id.sub continuous_const).add continuous_const)).continuousWithinAt
      refine hleft.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin (Iio u) (Ioi_mem_nhds (by linarith : u - 1 < u))]
          with y hy
        have hylt : y < u := hy.1
        have hygt : u - 1 < y := hy.2
        have hfry : Int.fract (y - (a - δ)) = y - (a - δ) - ((k : ℝ) - 1) := by
          rw [Int.fract_eq_iff]
          refine ⟨by linarith, by linarith, ⟨k - 1, ?_⟩⟩
          push_cast; ring
        rw [hfry]; congr 1; ring
      · rw [hfr_u, add_zero, show u - (k : ℝ) + 1 = a - δ + 1 by linarith, hmatch]
    · have hright : ContinuousWithinAt (fun x : ℝ => g (x - (k : ℝ))) (Ioi u) u :=
        (hg.comp (continuous_id.sub continuous_const)).continuousWithinAt
      refine hright.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin (Ioi u) (Iio_mem_nhds (by linarith : u < u + 1))]
          with y hy
        have hygt : u < y := hy.1
        have hylt : y < u + 1 := hy.2
        have hfry : Int.fract (y - (a - δ)) = y - (a - δ) - (k : ℝ) := by
          rw [Int.fract_eq_iff]
          exact ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
        rw [hfry]; congr 1; ring
      · rw [hfr_u, add_zero, show u - (k : ℝ) = a - δ by linarith]
  · have hmain : ContinuousAt (fun x : ℝ => g (x - (k : ℝ))) u :=
      (hg.comp (continuous_id.sub continuous_const)).continuousAt
    refine hmain.congr ?_
    filter_upwards [Ioo_mem_nhds (by linarith : a - δ + (k : ℝ) < u)
        (by linarith : u < a - δ + (k : ℝ) + 1)] with y hy
    have hfry : Int.fract (y - (a - δ)) = y - (a - δ) - (k : ℝ) := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hy.1], by linarith [hy.2], ⟨k, by ring⟩⟩
    rw [hfry]; congr 1; ring

lemma sm_bump_hasDerivAt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) (u : ℝ) :
    HasDerivAt (sm_bump a b δ) (sm_bump_d1 a b δ u) u :=
  sm_periodic_wrap_hasDerivAt (sm_bump0_hasDerivAt a b δ)
    (sm_bump0_eq_zero_left hab hδ le_rfl)
    (sm_bump0_eq_zero_right hab hδ (by linarith))
    (sm_bump0_d1_eq_zero_left hab hδ le_rfl)
    (sm_bump0_d1_eq_zero_right hab hδ (by linarith)) u

lemma sm_bump_d1_hasDerivAt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) (u : ℝ) :
    HasDerivAt (sm_bump_d1 a b δ) (sm_bump_d2 a b δ u) u :=
  sm_periodic_wrap_hasDerivAt (sm_bump0_d1_hasDerivAt a b δ)
    (sm_bump0_d1_eq_zero_left hab hδ le_rfl)
    (sm_bump0_d1_eq_zero_right hab hδ (by linarith))
    (sm_bump0_d2_eq_zero_left hab hδ le_rfl)
    (sm_bump0_d2_eq_zero_right hab hδ (by linarith)) u

lemma sm_bump_d2_continuous {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) :
    Continuous (sm_bump_d2 a b δ) :=
  sm_periodic_wrap_continuous (sm_bump0_d2_continuous a b δ)
    (by rw [sm_bump0_d2_eq_zero_left hab hδ le_rfl,
      sm_bump0_d2_eq_zero_right hab hδ (by linarith)])

lemma sm_bump_contDiff {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) :
    ContDiff ℝ 2 (sm_bump a b δ) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (sm_bump_hasDerivAt hab hδ hlen u).differentiableAt, fun h => by simp at h, ?_⟩
  have hd1 : deriv (sm_bump a b δ) = sm_bump_d1 a b δ := by
    ext u; exact (sm_bump_hasDerivAt hab hδ hlen u).deriv
  rw [hd1, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (sm_bump_d1_hasDerivAt hab hδ hlen u).differentiableAt, fun h => by simp at h, ?_⟩
  have hd2 : deriv (sm_bump_d1 a b δ) = sm_bump_d2 a b δ := by
    ext u; exact (sm_bump_d1_hasDerivAt hab hδ hlen u).deriv
  rw [hd2]
  simpa [contDiff_zero] using sm_bump_d2_continuous hab hδ hlen

lemma sm_bump_deriv_abs_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) (u : ℝ) :
    |deriv (sm_bump a b δ) u| ≤ 15 / (8 * δ) := by
  rw [(sm_bump_hasDerivAt hab hδ hlen u).deriv]
  exact sm_bump0_d1_abs_le hab hδ _

lemma sm_bump_deriv2_abs_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) (u : ℝ) :
    |deriv (deriv (sm_bump a b δ)) u| ≤ 10 / δ ^ 2 := by
  have hd1 : deriv (sm_bump a b δ) = sm_bump_d1 a b δ := by
    ext x; exact (sm_bump_hasDerivAt hab hδ hlen x).deriv
  rw [hd1, (sm_bump_d1_hasDerivAt hab hδ hlen u).deriv]
  exact sm_bump0_d2_abs_le hab hδ _

lemma sm_bump_integral {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) :
    ∫ u in (0 : ℝ)..1, sm_bump a b δ u = (b - a) + δ := by
  have hper := (sm_bump_periodic a b δ).intervalIntegral_add_eq (a - δ) 0
  rw [zero_add] at hper
  rw [← hper]
  have hcongr : ∫ u in (a - δ)..(a - δ + 1), sm_bump a b δ u =
      ∫ u in (a - δ)..(a - δ + 1), sm_bump0 a b δ u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact sm_bump_eq_bump0_of_Icc hab hδ hlen hu.1 hu.2
  rw [hcongr]
  exact sm_bump0_integral hab hδ le_rfl (by linarith)

lemma sm_bump_inner_eq_one {a b δ u : ℝ} (hab : a + 2 * δ ≤ b) (hδ : 0 < δ)
    (hlen : b - a ≤ 1) (k : ℤ) (h1 : a + δ + k ≤ u) (h2 : u ≤ b - δ + k) :
    sm_bump_inner a b δ u = 1 :=
  sm_bump_eq_one (by linarith) hδ (by linarith) k h1 h2

lemma sm_bump_inner_eq_zero_of_outside {a b δ u : ℝ} (hab : a + 2 * δ ≤ b) (hδ : 0 < δ)
    (hu : ∀ k : ℤ, u < a + k ∨ b + k < u) :
    sm_bump_inner a b δ u = 0 := by
  refine sm_bump_eq_zero_of_outside (by linarith) hδ ?_
  intro k
  simpa [add_sub_cancel_right, sub_add_cancel] using hu k

lemma sm_bump_inner_integral {a b δ : ℝ} (hab : a + 2 * δ ≤ b) (hδ : 0 < δ)
    (hlen : b - a ≤ 1) :
    ∫ u in (0 : ℝ)..1, sm_bump_inner a b δ u = (b - a) - δ := by
  unfold sm_bump_inner
  rw [sm_bump_integral (by linarith) hδ (by linarith)]
  ring

end Cyc5Mitsui
