import Mathlib

/-!
# Smooth positive-definite kernel and Laplace/Fourier bounds for Conrey (1989)

Constructs an explicit `C^3` plateau `plat L₀` on `[0, L₀]`, its positive-definite
autocorrelation `kernG L₀` on `[-L₀, L₀]`, a local `C^3` bump `chi0` on `[-1/2, 1/2]`,
the decomposition `kernG = G0 + Gp + Gp(-·)` with `tsupport (Gp L₀) ⊆ [1/4, L₀]`,
cubic Laplace decay bounds for `GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic`,
and Fourier/Plancherel identities for `hatG` and `hatChi0`.
-/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped BigOperators FourierTransform Topology

namespace Conrey1989

/-! ## Explicit C^3 ramp on [0, 1] -/

def rampPoly (x : ℝ) : ℝ :=
  35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7

def rampPoly₁ (x : ℝ) : ℝ :=
  140 * x ^ 3 - 420 * x ^ 4 + 420 * x ^ 5 - 140 * x ^ 6

def rampPoly₂ (x : ℝ) : ℝ :=
  420 * x ^ 2 - 1680 * x ^ 3 + 2100 * x ^ 4 - 840 * x ^ 5

def rampPoly₃ (x : ℝ) : ℝ :=
  840 * x - 5040 * x ^ 2 + 8400 * x ^ 3 - 4200 * x ^ 4

lemma hasDerivAt_rampPoly (x : ℝ) : HasDerivAt rampPoly (rampPoly₁ x) x := by
  unfold rampPoly rampPoly₁
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have h6 : HasDerivAt (fun t : ℝ => t ^ 6) (6 * x ^ 5) x := by simpa using hasDerivAt_pow 6 x
  have h7 : HasDerivAt (fun t : ℝ => t ^ 7) (7 * x ^ 6) x := by simpa using hasDerivAt_pow 7 x
  convert (((h4.const_mul 35).sub (h5.const_mul 84)).add (h6.const_mul 70)).sub (h7.const_mul 20) using 1
  ring

lemma hasDerivAt_rampPoly₁ (x : ℝ) : HasDerivAt rampPoly₁ (rampPoly₂ x) x := by
  unfold rampPoly₁ rampPoly₂
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have h6 : HasDerivAt (fun t : ℝ => t ^ 6) (6 * x ^ 5) x := by simpa using hasDerivAt_pow 6 x
  convert (((h3.const_mul 140).sub (h4.const_mul 420)).add (h5.const_mul 420)).sub (h6.const_mul 140) using 1
  ring

lemma hasDerivAt_rampPoly₂ (x : ℝ) : HasDerivAt rampPoly₂ (rampPoly₃ x) x := by
  unfold rampPoly₂ rampPoly₃
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  convert (((h2.const_mul 420).sub (h3.const_mul 1680)).add (h4.const_mul 2100)).sub (h5.const_mul 840) using 1
  ring

def ramp (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < 1 then rampPoly x else 1

def ramp₁ (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then rampPoly₁ x else 0

def ramp₂ (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then rampPoly₂ x else 0

def ramp₃ (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then rampPoly₃ x else 0

lemma hasDerivAt_piecewise_unit {f p q : ℝ → ℝ} (cL cR : ℝ)
    (hfL : ∀ x ≤ 0, f x = cL) (hfM : ∀ x, 0 < x → x < 1 → f x = p x)
    (hfR : ∀ x, 1 ≤ x → f x = cR)
    (hp : ∀ x, HasDerivAt p (q x) x)
    (hp0 : p 0 = cL) (hp1 : p 1 = cR) (hq0 : q 0 = 0) (hq1 : q 1 = 0) (x : ℝ) :
    HasDerivAt f (if 0 < x ∧ x < 1 then q x else 0) x := by
  by_cases hx0 : x < 0
  · rw [if_neg (by intro h; linarith [h.1])]
    exact (hasDerivAt_const x cL).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy => hfL y (le_of_lt hy))
  · by_cases hx0' : x = 0
    · subst hx0'
      rw [if_neg (by simp)]
      have hL : HasDerivWithinAt f 0 (Iic 0) 0 := by
        refine (hasDerivWithinAt_const 0 (Iic 0) cL).congr (fun y hy => hfL y hy) (hfL 0 le_rfl)
      have hR : HasDerivWithinAt f 0 (Ici 0) 0 := by
        have h1 : HasDerivWithinAt p 0 (Ici 0) 0 := by simpa [hq0] using (hp 0).hasDerivWithinAt
        refine h1.congr_of_eventuallyEq ?_ (by rw [hfL 0 le_rfl, hp0])
        have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE (by norm_num)
        refine Filter.eventually_of_mem hmem fun y hy => ?_
        rcases eq_or_lt_of_le hy.1 with rfl | hypos
        · rw [hfL 0 le_rfl, hp0]
        · exact hfM y hypos hy.2
      have hu := hL.union hR
      rw [Iic_union_Ici] at hu
      exact hu.hasDerivAt Filter.univ_mem
    · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx0) (Ne.symm hx0')
      by_cases hx1 : x < 1
      · rw [if_pos ⟨hxpos, hx1⟩]
        exact (hp x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hxpos hx1) fun y hy => hfM y hy.1 hy.2)
      · by_cases hx1' : x = 1
        · subst hx1'
          rw [if_neg (by simp)]
          have hL : HasDerivWithinAt f 0 (Iic 1) 1 := by
            have h1 : HasDerivWithinAt p 0 (Iic 1) 1 := by simpa [hq1] using (hp 1).hasDerivWithinAt
            refine h1.congr_of_eventuallyEq ?_ (by rw [hfR 1 le_rfl, hp1])
            have hmem : Ioc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := Ioc_mem_nhdsLE (by norm_num)
            refine Filter.eventually_of_mem hmem fun y hy => ?_
            rcases eq_or_lt_of_le hy.2 with rfl | hylt
            · rw [hfR 1 le_rfl, hp1]
            · exact hfM y hy.1 hylt
          have hR : HasDerivWithinAt f 0 (Ici 1) 1 := by
            refine (hasDerivWithinAt_const 1 (Ici 1) cR).congr (fun y hy => hfR y hy) (hfR 1 le_rfl)
          have hu := hL.union hR
          rw [Iic_union_Ici] at hu
          exact hu.hasDerivAt Filter.univ_mem
        · have hxgt1 : 1 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm hx1')
          rw [if_neg (by intro h; linarith [h.2])]
          exact (hasDerivAt_const x cR).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hxgt1) fun y hy => hfR y (le_of_lt hy))

lemma hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (ramp₁ x) x := by
  refine hasDerivAt_piecewise_unit 0 1
    (fun y hy => by simp [ramp, hy])
    (fun y h0 h1 => by simp [ramp, not_le.mpr h0, h1])
    (fun y h1 => by simp [ramp, not_le.mpr (lt_of_lt_of_le zero_lt_one h1), not_lt.mpr h1])
    hasDerivAt_rampPoly (by norm_num [rampPoly]) (by norm_num [rampPoly])
    (by norm_num [rampPoly₁]) (by norm_num [rampPoly₁]) x

lemma hasDerivAt_ramp₁ (x : ℝ) : HasDerivAt ramp₁ (ramp₂ x) x := by
  refine hasDerivAt_piecewise_unit 0 0
    (fun y hy => by simp [ramp₁, not_lt.mpr hy])
    (fun y h0 h1 => by simp [ramp₁, h0, h1])
    (fun y h1 => by simp [ramp₁, not_lt.mpr h1])
    hasDerivAt_rampPoly₁ (by norm_num [rampPoly₁]) (by norm_num [rampPoly₁])
    (by norm_num [rampPoly₂]) (by norm_num [rampPoly₂]) x

lemma hasDerivAt_ramp₂ (x : ℝ) : HasDerivAt ramp₂ (ramp₃ x) x := by
  refine hasDerivAt_piecewise_unit 0 0
    (fun y hy => by simp [ramp₂, not_lt.mpr hy])
    (fun y h0 h1 => by simp [ramp₂, h0, h1])
    (fun y h1 => by simp [ramp₂, not_lt.mpr h1])
    hasDerivAt_rampPoly₂ (by norm_num [rampPoly₂]) (by norm_num [rampPoly₂])
    (by norm_num [rampPoly₃]) (by norm_num [rampPoly₃]) x

lemma continuous_ramp : Continuous ramp :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ramp x).continuousAt

lemma continuous_ramp₁ : Continuous ramp₁ :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ramp₁ x).continuousAt

lemma continuous_ramp₂ : Continuous ramp₂ :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ramp₂ x).continuousAt

lemma continuous_ramp₃ : Continuous ramp₃ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h0 : x < 0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds h0) fun y hy => by simp [ramp₃, not_lt.mpr (le_of_lt (mem_Iio.mp hy))])
  · by_cases h1 : 1 < x
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun y hy => by simp [ramp₃, not_lt.mpr (le_of_lt (mem_Ioi.mp hy))])
    · have hp : Continuous rampPoly₃ := by unfold rampPoly₃; fun_prop
      by_cases h01 : 0 < x ∧ x < 1
      · exact hp.continuousAt.congr
          (Filter.eventually_of_mem (Ioo_mem_nhds h01.1 h01.2) fun y hy => by simp [ramp₃, hy.1, hy.2])
      · have hxv : x = 0 ∨ x = 1 := by
          rcases eq_or_lt_of_le (not_lt.mp h0) with rfl | hpos
          · left; rfl
          · right; linarith [not_lt.mp h1, not_and.mp h01 hpos]
        have hpx0 : rampPoly₃ x = 0 := by rcases hxv with rfl | rfl <;> norm_num [rampPoly₃]
        have hrx0 : ramp₃ x = 0 := by rcases hxv with rfl | rfl <;> simp [ramp₃]
        rw [ContinuousAt, hrx0, Metric.tendsto_nhds]
        intro ε hε
        have hpt := Metric.tendsto_nhds.mp (hp.continuousAt (x := x)) ε hε
        rw [hpx0] at hpt
        refine hpt.mono fun y hy => ?_
        by_cases hy01 : 0 < y ∧ y < 1
        · simpa [ramp₃, hy01] using hy
        · simpa [ramp₃, hy01] using hε

lemma ramp₁_nonneg (x : ℝ) : 0 ≤ ramp₁ x := by
  unfold ramp₁
  split_ifs with h
  · have : rampPoly₁ x = 140 * x ^ 3 * (1 - x) ^ 3 := by unfold rampPoly₁; ring
    rw [this]
    have h1 : 0 ≤ x := h.1.le
    have h2 : 0 ≤ 1 - x := by linarith [h.2]
    positivity
  · exact le_rfl

lemma ramp_monotone : Monotone ramp :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_ramp x).differentiableAt)
    (fun x => by rw [(hasDerivAt_ramp x).deriv]; exact ramp₁_nonneg x)

lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  by_cases h : x ≤ 0
  · simp [ramp, h]
  · have h0 : ramp 0 = 0 := by simp [ramp]
    exact h0 ▸ ramp_monotone (le_of_not_ge h)

lemma ramp_le_one (x : ℝ) : ramp x ≤ 1 := by
  by_cases h : 1 ≤ x
  · simp [ramp, not_le.mpr (lt_of_lt_of_le zero_lt_one h), not_lt.mpr h]
  · have h1 : ramp 1 = 1 := by simp [ramp]
    exact h1 ▸ ramp_monotone (le_of_not_ge h)

lemma ramp_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by simp [ramp, hx]

lemma ramp_eq_one_of_ge {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by
  simp [ramp, not_le.mpr (lt_of_lt_of_le zero_lt_one hx), not_lt.mpr hx]

lemma abs_ramp₁_le (x : ℝ) : |ramp₁ x| ≤ 3 := by
  rw [abs_of_nonneg (ramp₁_nonneg x)]
  unfold ramp₁
  split_ifs with h
  · have hfac : rampPoly₁ x = 140 * (x * (1 - x)) ^ 3 := by unfold rampPoly₁; ring
    rw [hfac]
    have hq : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hqn : 0 ≤ x * (1 - x) := mul_nonneg h.1.le (by linarith [h.2])
    have hpow : (x * (1 - x)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hqn hq 3
    linarith
  · norm_num

lemma abs_ramp₂_le (x : ℝ) : |ramp₂ x| ≤ 6000 := by
  unfold ramp₂
  split_ifs with h
  · unfold rampPoly₂
    have hx : |x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], h.2.le⟩
    have hp : ∀ k : ℕ, |x ^ k| ≤ 1 := fun k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
    have e1 := abs_sub (420 * x ^ 2 - 1680 * x ^ 3 + 2100 * x ^ 4) (840 * x ^ 5)
    have e2 := abs_add_le (420 * x ^ 2 - 1680 * x ^ 3) (2100 * x ^ 4)
    have e3 := abs_sub (420 * x ^ 2) (1680 * x ^ 3)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 420),
      abs_of_pos (by norm_num : (0 : ℝ) < 1680), abs_of_pos (by norm_num : (0 : ℝ) < 2100),
      abs_of_pos (by norm_num : (0 : ℝ) < 840)] at e1 e2 e3
    linarith [hp 2, hp 3, hp 4, hp 5]
  · norm_num

lemma abs_ramp₃_le (x : ℝ) : |ramp₃ x| ≤ 20000 := by
  unfold ramp₃
  split_ifs with h
  · unfold rampPoly₃
    have hx : |x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], h.2.le⟩
    have hp : ∀ k : ℕ, |x ^ k| ≤ 1 := fun k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
    have e1 := abs_sub (840 * x - 5040 * x ^ 2 + 8400 * x ^ 3) (4200 * x ^ 4)
    have e2 := abs_add_le (840 * x - 5040 * x ^ 2) (8400 * x ^ 3)
    have e3 := abs_sub (840 * x) (5040 * x ^ 2)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 840),
      abs_of_pos (by norm_num : (0 : ℝ) < 5040), abs_of_pos (by norm_num : (0 : ℝ) < 8400),
      abs_of_pos (by norm_num : (0 : ℝ) < 4200)] at e1 e2 e3
    linarith [hp 1, hp 2, hp 3, hp 4]
  · norm_num

/-! ## C^3 plateau on [0, L₀] -/

def plat (L₀ y : ℝ) : ℝ := ramp y * ramp (L₀ - y)

def plat₁ (L₀ y : ℝ) : ℝ := ramp₁ y * ramp (L₀ - y) - ramp y * ramp₁ (L₀ - y)

def plat₂ (L₀ y : ℝ) : ℝ :=
  ramp₂ y * ramp (L₀ - y) - 2 * ramp₁ y * ramp₁ (L₀ - y) + ramp y * ramp₂ (L₀ - y)

def plat₃ (L₀ y : ℝ) : ℝ :=
  ramp₃ y * ramp (L₀ - y) - 3 * ramp₂ y * ramp₁ (L₀ - y) +
    3 * ramp₁ y * ramp₂ (L₀ - y) - ramp y * ramp₃ (L₀ - y)

lemma hasDerivAt_plat (L₀ y : ℝ) : HasDerivAt (plat L₀) (plat₁ L₀ y) y := by
  unfold plat plat₁
  have h1 : HasDerivAt ramp (ramp₁ y) y := hasDerivAt_ramp y
  have h2 : HasDerivAt (fun t : ℝ => ramp (L₀ - t)) (ramp₁ (L₀ - y) * (-1)) y :=
    (hasDerivAt_ramp (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
  convert h1.mul h2 using 1
  ring

lemma hasDerivAt_plat₁ (L₀ y : ℝ) : HasDerivAt (plat₁ L₀) (plat₂ L₀ y) y := by
  unfold plat₁ plat₂
  have hr0 : HasDerivAt (fun t : ℝ => ramp (L₀ - t)) (ramp₁ (L₀ - y) * (-1)) y :=
    (hasDerivAt_ramp (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
  have hr1 : HasDerivAt (fun t : ℝ => ramp₁ (L₀ - t)) (ramp₂ (L₀ - y) * (-1)) y :=
    (hasDerivAt_ramp₁ (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
  have h1 := (hasDerivAt_ramp₁ y).mul hr0
  have h2 := (hasDerivAt_ramp y).mul hr1
  convert h1.sub h2 using 1
  ring

lemma hasDerivAt_plat₂ (L₀ y : ℝ) : HasDerivAt (plat₂ L₀) (plat₃ L₀ y) y := by
  unfold plat₂ plat₃
  have hr0 : HasDerivAt (fun t : ℝ => ramp (L₀ - t)) (ramp₁ (L₀ - y) * (-1)) y :=
    (hasDerivAt_ramp (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
  have hr1 : HasDerivAt (fun t : ℝ => ramp₁ (L₀ - t)) (ramp₂ (L₀ - y) * (-1)) y :=
    (hasDerivAt_ramp₁ (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
  have hr2 : HasDerivAt (fun t : ℝ => ramp₂ (L₀ - t)) (ramp₃ (L₀ - y) * (-1)) y :=
    (hasDerivAt_ramp₂ (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
  have h1 := (hasDerivAt_ramp₂ y).mul hr0
  have h2 := ((hasDerivAt_ramp₁ y).const_mul 2).mul hr1
  have h3 := (hasDerivAt_ramp y).mul hr2
  convert (h1.sub h2).add h3 using 1
  ring

lemma continuous_plat (L₀ : ℝ) : Continuous (plat L₀) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_plat L₀ y).continuousAt

lemma continuous_plat₁ (L₀ : ℝ) : Continuous (plat₁ L₀) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_plat₁ L₀ y).continuousAt

lemma continuous_plat₂ (L₀ : ℝ) : Continuous (plat₂ L₀) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_plat₂ L₀ y).continuousAt

lemma continuous_plat₃ (L₀ : ℝ) : Continuous (plat₃ L₀) := by
  unfold plat₃
  have hs : Continuous (fun y : ℝ => L₀ - y) := continuous_const.sub continuous_id
  exact ((((continuous_ramp₃.mul (continuous_ramp.comp hs)).sub
    ((continuous_const.mul continuous_ramp₂).mul (continuous_ramp₁.comp hs))).add
    ((continuous_const.mul continuous_ramp₁).mul (continuous_ramp₂.comp hs))).sub
    (continuous_ramp.mul (continuous_ramp₃.comp hs)))

lemma plat_nonneg (L₀ y : ℝ) : 0 ≤ plat L₀ y :=
  mul_nonneg (ramp_nonneg y) (ramp_nonneg (L₀ - y))

lemma plat_le_one (L₀ y : ℝ) : plat L₀ y ≤ 1 :=
  mul_le_one₀ (ramp_le_one y) (ramp_nonneg (L₀ - y)) (ramp_le_one (L₀ - y))

lemma plat_eq_zero_of_le (L₀ y : ℝ) (hy : y ≤ 0) : plat L₀ y = 0 := by
  simp [plat, ramp_eq_zero_of_le hy]

lemma plat_eq_zero_of_ge (L₀ y : ℝ) (hy : L₀ ≤ y) : plat L₀ y = 0 := by
  simp [plat, ramp_eq_zero_of_le (by linarith : L₀ - y ≤ 0)]

lemma plat_eq_one_of_mem {L₀ y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ L₀ - 1) : plat L₀ y = 1 := by
  simp [plat, ramp_eq_one_of_ge h1, ramp_eq_one_of_ge (by linarith : 1 ≤ L₀ - y)]

lemma plat₁_eq_zero_of_mem {L₀ y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ L₀ - 1) : plat₁ L₀ y = 0 := by
  have ha : ramp₁ y = 0 := by simp [ramp₁, not_lt.mpr h1]
  have hb : ramp₁ (L₀ - y) = 0 := by simp [ramp₁, not_lt.mpr (by linarith : 1 ≤ L₀ - y)]
  simp [plat₁, ha, hb]

lemma plat₁_eq_ramp₁ {L₀ y : ℝ} (hL : 2 ≤ L₀) (hy : y ≤ 1) : plat₁ L₀ y = ramp₁ y := by
  have h1 : 1 ≤ L₀ - y := by linarith
  have hb : ramp₁ (L₀ - y) = 0 := by simp [ramp₁, not_lt.mpr h1]
  simp [plat₁, ramp_eq_one_of_ge h1, hb]

lemma plat₁_eq_neg_ramp₁ {L₀ y : ℝ} (hL : 2 ≤ L₀) (hy : L₀ - 1 ≤ y) :
    plat₁ L₀ y = -ramp₁ (L₀ - y) := by
  have h1 : 1 ≤ y := by linarith
  have ha : ramp₁ y = 0 := by simp [ramp₁, not_lt.mpr h1]
  simp [plat₁, ramp_eq_one_of_ge h1, ha]

lemma integral_abs_plat₁_eq_two {L₀ : ℝ} (hL : 4 ≤ L₀) :
    ∫ y in (0 : ℝ)..L₀, |plat₁ L₀ y| = 2 := by
  have hcont : Continuous (fun y => |plat₁ L₀ y|) := (continuous_plat₁ L₀).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 L₀)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 1 (L₀ - 1)) (hcont.intervalIntegrable (L₀ - 1) L₀)]
  have hI1 : ∫ y in (0 : ℝ)..1, |plat₁ L₀ y| = 1 := by
    have heq : ∀ y ∈ uIcc (0 : ℝ) 1, |plat₁ L₀ y| = ramp₁ y := fun y hy => by
      rw [Set.uIcc_of_le (by norm_num)] at hy
      rw [plat₁_eq_ramp₁ (by linarith) hy.2, abs_of_nonneg (ramp₁_nonneg y)]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_ramp y)
        (continuous_ramp₁.intervalIntegrable 0 1),
      ramp_eq_one_of_ge le_rfl, ramp_eq_zero_of_le le_rfl, sub_zero]
  have hI2 : ∫ y in (1 : ℝ)..(L₀ - 1), |plat₁ L₀ y| = 0 := by
    have heq : ∀ y ∈ uIcc (1 : ℝ) (L₀ - 1), |plat₁ L₀ y| = 0 := fun y hy => by
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [plat₁_eq_zero_of_mem hy.1 hy.2, abs_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hI3 : ∫ y in (L₀ - 1)..L₀, |plat₁ L₀ y| = 1 := by
    have heq : ∀ y ∈ uIcc (L₀ - 1) L₀, |plat₁ L₀ y| = ramp₁ (L₀ - y) := fun y hy => by
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [plat₁_eq_neg_ramp₁ (by linarith) hy.1, abs_neg, abs_of_nonneg (ramp₁_nonneg _)]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ uIcc (L₀ - 1) L₀,
        HasDerivAt (fun t => (-1 : ℝ) * ramp (L₀ - t)) (ramp₁ (L₀ - y)) y := fun y _ => by
      have hsub : HasDerivAt (fun t : ℝ => ramp (L₀ - t)) (ramp₁ (L₀ - y) * (-1)) y :=
        (hasDerivAt_ramp (L₀ - y)).comp y ((hasDerivAt_id y).const_sub L₀)
      have hmul := hsub.const_mul (-1 : ℝ)
      have hval : (-1 : ℝ) * (ramp₁ (L₀ - y) * (-1)) = ramp₁ (L₀ - y) := by ring
      rwa [hval] at hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_ramp₁.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    simp [ramp_eq_zero_of_le le_rfl, ramp_eq_one_of_ge le_rfl]
  linarith

/-! ## Positive-definite autocorrelation kernel `kernG` and its Fourier transform `hatG` -/

def kernG (L₀ u : ℝ) : ℝ :=
  (1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat L₀ (y + u)

def kernG₁ (L₀ u : ℝ) : ℝ :=
  (1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₁ L₀ (y + u)

def kernG₂ (L₀ u : ℝ) : ℝ :=
  (1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₂ L₀ (y + u)

def kernG₃ (L₀ u : ℝ) : ℝ :=
  (1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₃ L₀ (y + u)

lemma plat_mul_plat_eq_zero_outside {L₀ u y : ℝ} (hy : y ∉ Icc (0 : ℝ) L₀) :
    plat L₀ y * plat L₀ (y + u) = 0 := by
  have h0 : plat L₀ y = 0 := by
    by_cases h1 : y ≤ 0
    · exact plat_eq_zero_of_le L₀ y h1
    · exact plat_eq_zero_of_ge L₀ y (le_of_not_ge fun h2 => hy ⟨le_of_not_ge h1, h2⟩)
  simp [h0]

lemma kernG_eq_integral_univ {L₀ : ℝ} (hL : 0 ≤ L₀) (u : ℝ) :
    kernG L₀ u = (1 / L₀) * ∫ y : ℝ, plat L₀ y * plat L₀ (y + u) := by
  unfold kernG
  congr 1
  rw [intervalIntegral.integral_of_le hL, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    plat_mul_plat_eq_zero_outside hy

lemma kernG_even {L₀ : ℝ} (hL : 0 ≤ L₀) (u : ℝ) : kernG L₀ (-u) = kernG L₀ u := by
  rw [kernG_eq_integral_univ hL (-u), kernG_eq_integral_univ hL u]
  congr 1
  have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => plat L₀ y * plat L₀ (y + u)) (-u)
  rw [← h1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring_nf

lemma kernG_nonneg {L₀ : ℝ} (hL : 0 < L₀) (u : ℝ) : 0 ≤ kernG L₀ u := by
  unfold kernG
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hL.le fun y _ =>
    mul_nonneg (plat_nonneg L₀ y) (plat_nonneg L₀ (y + u))

lemma kernG_eq_zero_of_abs_ge {L₀ : ℝ} (hL : 0 ≤ L₀) {u : ℝ} (hu : L₀ ≤ |u|) :
    kernG L₀ u = 0 := by
  unfold kernG
  suffices h : ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat L₀ (y + u) = 0 by rw [h, mul_zero]
  have hcongr : ∀ y ∈ uIcc (0 : ℝ) L₀, plat L₀ y * plat L₀ (y + u) = 0 := fun y hy => by
    rw [Set.uIcc_of_le hL] at hy
    rcases le_abs.mp hu with hu1 | hu2
    · rw [plat_eq_zero_of_ge L₀ (y + u) (by linarith [hy.1]), mul_zero]
    · rw [plat_eq_zero_of_le L₀ (y + u) (by linarith [hy.2]), mul_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

lemma kernG_le_triangle {L₀ : ℝ} (hL : 0 < L₀) (u : ℝ) :
    kernG L₀ u ≤ max 0 (1 - |u| / L₀) := by
  by_cases hu : L₀ ≤ |u|
  · rw [kernG_eq_zero_of_abs_ge hL.le hu]; exact le_max_left _ _
  · push_neg at hu
    have hnonneg : 0 ≤ 1 - |u| / L₀ := by
      rw [sub_nonneg, div_le_one hL]; exact hu.le
    refine le_trans ?_ (le_max_right 0 (1 - |u| / L₀))
    have hcases : ∀ v : ℝ, 0 ≤ v → v < L₀ → kernG L₀ v ≤ 1 - v / L₀ := fun v hv0 hvL => by
      unfold kernG
      have hcont : Continuous (fun y => plat L₀ y * plat L₀ (y + v)) :=
        (continuous_plat L₀).mul ((continuous_plat L₀).comp (continuous_id.add continuous_const))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (L₀ - v)) (hcont.intervalIntegrable (L₀ - v) L₀)]
      have h2 : ∫ y in (L₀ - v)..L₀, plat L₀ y * plat L₀ (y + v) = 0 := by
        have hcongr : ∀ y ∈ uIcc (L₀ - v) L₀, plat L₀ y * plat L₀ (y + v) = 0 := fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          rw [plat_eq_zero_of_ge L₀ (y + v) (by linarith [hy.1]), mul_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have h1 : ∫ y in (0 : ℝ)..(L₀ - v), plat L₀ y * plat L₀ (y + v) ≤ L₀ - v := by
        calc ∫ y in (0 : ℝ)..(L₀ - v), plat L₀ y * plat L₀ (y + v)
            ≤ ∫ _ in (0 : ℝ)..(L₀ - v), (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hcont.intervalIntegrable _ _) intervalIntegrable_const fun y _ =>
                mul_le_one₀ (plat_le_one L₀ y) (plat_nonneg L₀ (y + v)) (plat_le_one L₀ (y + v))
          _ = L₀ - v := by simp
      rw [h2, add_zero]
      calc (1 / L₀) * ∫ y in (0 : ℝ)..(L₀ - v), plat L₀ y * plat L₀ (y + v)
          ≤ (1 / L₀) * (L₀ - v) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 - v / L₀ := by field_simp [hL.ne']
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu ⊢; exact hcases u hu0 hu
    · rw [abs_of_nonpos hu0] at hu ⊢; rw [← kernG_even hL.le u]
      exact hcases (-u) (by linarith) hu

lemma kernG_ge_linear {L₀ : ℝ} (hL : 4 ≤ L₀) {u : ℝ} (hu : |u| ≤ L₀ - 2) :
    1 - (2 + |u|) / L₀ ≤ kernG L₀ u := by
  have hLpos : 0 < L₀ := by linarith
  have hcases : ∀ v : ℝ, 0 ≤ v → v ≤ L₀ - 2 → 1 - (2 + v) / L₀ ≤ kernG L₀ v := fun v hv0 hvL => by
    unfold kernG
    have hcont : Continuous (fun y => plat L₀ y * plat L₀ (y + v)) :=
      (continuous_plat L₀).mul ((continuous_plat L₀).comp (continuous_id.add continuous_const))
    have hge : L₀ - 2 - v ≤ ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat L₀ (y + v) := by
      have hsub1 : ∫ y in (1 : ℝ)..(L₀ - 1 - v), plat L₀ y * plat L₀ (y + v) = L₀ - 2 - v := by
        have heq : ∀ y ∈ uIcc (1 : ℝ) (L₀ - 1 - v), plat L₀ y * plat L₀ (y + v) = 1 := fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          rw [plat_eq_one_of_mem hy.1 (by linarith [hy.2]),
            plat_eq_one_of_mem (by linarith [hy.1]) (by linarith [hy.2]), mul_one]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 L₀),
        ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 1 (L₀ - 1 - v)) (hcont.intervalIntegrable (L₀ - 1 - v) L₀)]
      have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..1, plat L₀ y * plat L₀ (y + v) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
          mul_nonneg (plat_nonneg L₀ y) (plat_nonneg L₀ (y + v))
      have hnn3 : 0 ≤ ∫ y in (L₀ - 1 - v)..L₀, plat L₀ y * plat L₀ (y + v) :=
        intervalIntegral.integral_nonneg (by linarith) fun y _ =>
          mul_nonneg (plat_nonneg L₀ y) (plat_nonneg L₀ (y + v))
      linarith
    calc 1 - (2 + v) / L₀ = (1 / L₀) * (L₀ - 2 - v) := by field_simp [hLpos.ne']; ring
      _ ≤ (1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * plat L₀ (y + v) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢; exact hcases u hu0 hu
  · rw [abs_of_nonpos hu0] at hu ⊢; rw [← kernG_even hLpos.le u]
    exact hcases (-u) (by linarith) hu

lemma kernG_zero_bounds {L₀ : ℝ} (hL : 4 ≤ L₀) :
    1 - 2 / L₀ ≤ kernG L₀ 0 ∧ kernG L₀ 0 ≤ 1 := by
  have h1 := kernG_ge_linear hL (u := 0) (by simp; linarith)
  have h2 := kernG_le_triangle (by linarith : 0 < L₀) 0
  simp only [abs_zero, add_zero, zero_div, sub_zero] at h1 h2
  exact ⟨h1, by simpa using h2⟩

lemma kernG_sq_integral_ge {L₀ : ℝ} (hL : 4 ≤ L₀) :
    (2 / 3 : ℝ) * L₀ - 4 ≤ ∫ u in (-L₀)..L₀, (kernG L₀ u) ^ 2 := by
  have hLpos : 0 < L₀ := by linarith
  have hcont_k : Continuous (kernG L₀) := by
    unfold kernG
    refine continuous_const.mul ?_
    have hc : Continuous (fun p : ℝ × ℝ => plat L₀ p.2 * plat L₀ (p.2 + p.1)) :=
      ((continuous_plat L₀).comp continuous_snd).mul
        ((continuous_plat L₀).comp (continuous_snd.add continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L₀
  have hcont_sq : Continuous (fun u => (kernG L₀ u) ^ 2) := hcont_k.pow 2
  have hsplit : ∫ u in (-L₀)..L₀, (kernG L₀ u) ^ 2 ≥ ∫ u in (-(L₀ - 2))..(L₀ - 2), (kernG L₀ u) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-L₀) (-(L₀ - 2)))
      (hcont_sq.intervalIntegrable (-(L₀ - 2)) L₀),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-(L₀ - 2)) (L₀ - 2))
      (hcont_sq.intervalIntegrable (L₀ - 2) L₀)]
    have h1 : 0 ≤ ∫ u in (-L₀)..(-(L₀ - 2)), (kernG L₀ u) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
    have h3 : 0 ≤ ∫ u in (L₀ - 2)..L₀, (kernG L₀ u) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
    linarith
  have heven_int : ∫ u in (-(L₀ - 2))..(L₀ - 2), (kernG L₀ u) ^ 2 =
      2 * ∫ u in (0 : ℝ)..(L₀ - 2), (kernG L₀ u) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-(L₀ - 2)) 0) (hcont_sq.intervalIntegrable 0 (L₀ - 2))]
    have hneg : ∫ u in (-(L₀ - 2))..(0 : ℝ), (kernG L₀ u) ^ 2 =
        ∫ u in (0 : ℝ)..(L₀ - 2), (kernG L₀ u) ^ 2 := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun u => (kernG L₀ u) ^ 2) (a := -(L₀ - 2)) (b := 0)
      simp only [neg_zero, neg_neg] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ => by rw [kernG_even hLpos.le]
    linarith
  have hlow : ∫ u in (0 : ℝ)..(L₀ - 2), (1 - (2 + u) / L₀) ^ 2 ≤
      ∫ u in (0 : ℝ)..(L₀ - 2), (kernG L₀ u) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (((continuous_const.sub ((continuous_const.add continuous_id).div_const L₀)).pow 2).intervalIntegrable _ _)
      (hcont_sq.intervalIntegrable _ _) fun u hu => ?_
    have hnn : 0 ≤ 1 - (2 + u) / L₀ := by
      rw [sub_nonneg, div_le_one hLpos]; linarith [hu.2]
    have hge := kernG_ge_linear hL (u := u) (by rw [abs_of_nonneg hu.1]; exact hu.2)
    rw [abs_of_nonneg hu.1] at hge
    exact pow_le_pow_left₀ hnn hge 2
  have heval : ∫ u in (0 : ℝ)..(L₀ - 2), (1 - (2 + u) / L₀) ^ 2 =
      (L₀ / 3) * (1 - 2 / L₀) ^ 3 := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) (L₀ - 2),
        HasDerivAt (fun t : ℝ => -(L₀ / 3) * (1 - (2 + t) / L₀) ^ 3)
          ((1 - (2 + u) / L₀) ^ 2) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - (2 + t) / L₀) (-(1 / L₀)) u := by
        have ha : HasDerivAt (fun t : ℝ => (2 + t) / L₀) (1 / L₀) u := by
          have hb := ((hasDerivAt_id u).const_add (2 : ℝ)).div_const L₀
          have hval : (1 : ℝ) / L₀ = 1 / L₀ := rfl
          exact hb
        have hc := ha.const_sub (1 : ℝ)
        exact hc
      have h2 := h1.pow 3
      have h3 := h2.const_mul (-(L₀ / 3))
      have hval : -(L₀ / 3) * (((3 : ℕ) : ℝ) * (1 - (2 + u) / L₀) ^ (3 - 1) * -(1 / L₀)) =
          (1 - (2 + u) / L₀) ^ 2 := by
        norm_num
        field_simp [hLpos.ne']
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub ((continuous_const.add continuous_id).div_const L₀)).pow 2).intervalIntegrable _ _)]
    have htop : 1 - (2 + (L₀ - 2)) / L₀ = 0 := by field_simp [hLpos.ne']; ring
    rw [htop]
    ring
  have hcube : (2 / 3 : ℝ) * L₀ - 4 ≤ 2 * ((L₀ / 3) * (1 - 2 / L₀) ^ 3) := by
    have h1 : 2 * ((L₀ / 3) * (1 - 2 / L₀) ^ 3) - ((2 / 3 : ℝ) * L₀ - 4) =
        (8 / L₀) * (1 - 2 / (3 * L₀)) := by
      field_simp [hLpos.ne']; ring
    have h2 : 0 ≤ (8 / L₀) * (1 - 2 / (3 * L₀)) := by
      have hlt : 2 / (3 * L₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  linarith

lemma hasDerivAt_integral_shift {L₀ : ℝ} (hL : 0 ≤ L₀) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'c : Continuous f') (M : ℝ) (hM : ∀ x, |f' x| ≤ M) (u : ℝ) :
    HasDerivAt (fun t => (1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * f (y + t))
      ((1 / L₀) * ∫ y in (0 : ℝ)..L₀, plat L₀ y * f' (y + u)) u := by
  refine HasDerivAt.const_mul (1 / L₀) ?_
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f' 0)) (hM 0)
  have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => plat L₀ y * f (y + t))
    (F' := fun t y => plat L₀ y * f' (y + t))
    (μ := volume) (x₀ := u) (a := 0) (b := L₀) (s := Metric.ball u 1) (bound := fun _ => M)
    (Metric.ball_mem_nhds u zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      ((continuous_plat L₀).mul (hcont_f.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (((continuous_plat L₀).mul (hcont_f.comp (continuous_id.add continuous_const))).intervalIntegrable 0 L₀)
    (((continuous_plat L₀).mul (hf'c.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y _ t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (plat_nonneg L₀ y)]
      exact (mul_le_mul_of_nonneg_right (plat_le_one L₀ y) (abs_nonneg _)).trans
        (by rw [one_mul]; exact hM (y + t)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y _ t _ => by
      have hd := (hf (y + t)).comp t ((hasDerivAt_id t).const_add y)
      simpa using hd.const_mul (plat L₀ y))
  exact h.2

lemma hasDerivAt_kernG {L₀ : ℝ} (hL : 0 ≤ L₀) (u : ℝ) :
    HasDerivAt (kernG L₀) (kernG₁ L₀ u) u := by
  refine hasDerivAt_integral_shift hL (hasDerivAt_plat L₀) (continuous_plat₁ L₀) 6 (fun x => ?_) u
  unfold plat₁
  have e1 := abs_sub (ramp₁ x * ramp (L₀ - x)) (ramp x * ramp₁ (L₀ - x))
  have h1 : |ramp₁ x * ramp (L₀ - x)| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact mul_le_mul (abs_ramp₁_le x) (ramp_le_one _) (ramp_nonneg _) (by norm_num) |>.trans (by norm_num)
  have h2 : |ramp x * ramp₁ (L₀ - x)| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact mul_le_mul (ramp_le_one x) (abs_ramp₁_le _) (abs_nonneg _) zero_le_one |>.trans (by norm_num)
  linarith

lemma hasDerivAt_kernG₁ {L₀ : ℝ} (hL : 0 ≤ L₀) (u : ℝ) :
    HasDerivAt (kernG₁ L₀) (kernG₂ L₀ u) u := by
  refine hasDerivAt_integral_shift hL (hasDerivAt_plat₁ L₀) (continuous_plat₂ L₀) 12100 (fun x => ?_) u
  unfold plat₂
  have e1 := abs_add_le (ramp₂ x * ramp (L₀ - x) - 2 * ramp₁ x * ramp₁ (L₀ - x)) (ramp x * ramp₂ (L₀ - x))
  have e2 := abs_sub (ramp₂ x * ramp (L₀ - x)) (2 * ramp₁ x * ramp₁ (L₀ - x))
  have h1 : |ramp₂ x * ramp (L₀ - x)| ≤ 6000 := by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact (mul_le_mul (abs_ramp₂_le x) (ramp_le_one _) (ramp_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : |2 * ramp₁ x * ramp₁ (L₀ - x)| ≤ 18 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha := abs_ramp₁_le x
    have hb := abs_ramp₁_le (L₀ - x)
    nlinarith [abs_nonneg (ramp₁ x), abs_nonneg (ramp₁ (L₀ - x))]
  have h3 : |ramp x * ramp₂ (L₀ - x)| ≤ 6000 := by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact (mul_le_mul (ramp_le_one x) (abs_ramp₂_le _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  linarith

lemma hasDerivAt_kernG₂ {L₀ : ℝ} (hL : 0 ≤ L₀) (u : ℝ) :
    HasDerivAt (kernG₂ L₀) (kernG₃ L₀ u) u := by
  refine hasDerivAt_integral_shift hL (hasDerivAt_plat₂ L₀) (continuous_plat₃ L₀) 150000 (fun x => ?_) u
  unfold plat₃
  have e1 := abs_sub (ramp₃ x * ramp (L₀ - x) - 3 * ramp₂ x * ramp₁ (L₀ - x) + 3 * ramp₁ x * ramp₂ (L₀ - x))
    (ramp x * ramp₃ (L₀ - x))
  have e2 := abs_add_le (ramp₃ x * ramp (L₀ - x) - 3 * ramp₂ x * ramp₁ (L₀ - x)) (3 * ramp₁ x * ramp₂ (L₀ - x))
  have e3 := abs_sub (ramp₃ x * ramp (L₀ - x)) (3 * ramp₂ x * ramp₁ (L₀ - x))
  have h1 : |ramp₃ x * ramp (L₀ - x)| ≤ 20000 := by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact (mul_le_mul (abs_ramp₃_le x) (ramp_le_one _) (ramp_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : |3 * ramp₂ x * ramp₁ (L₀ - x)| ≤ 54000 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have ha := abs_ramp₂_le x
    have hb := abs_ramp₁_le (L₀ - x)
    nlinarith [abs_nonneg (ramp₂ x), abs_nonneg (ramp₁ (L₀ - x))]
  have h3 : |3 * ramp₁ x * ramp₂ (L₀ - x)| ≤ 54000 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have ha := abs_ramp₁_le x
    have hb := abs_ramp₂_le (L₀ - x)
    nlinarith [abs_nonneg (ramp₁ x), abs_nonneg (ramp₂ (L₀ - x))]
  have h4 : |ramp x * ramp₃ (L₀ - x)| ≤ 20000 := by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
    exact (mul_le_mul (ramp_le_one x) (abs_ramp₃_le _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  linarith

lemma continuous_kernG {L₀ : ℝ} (hL : 0 ≤ L₀) : Continuous (kernG L₀) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_kernG hL u).continuousAt

lemma continuous_kernG₁ {L₀ : ℝ} (hL : 0 ≤ L₀) : Continuous (kernG₁ L₀) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_kernG₁ hL u).continuousAt

lemma continuous_kernG₂ {L₀ : ℝ} (hL : 0 ≤ L₀) : Continuous (kernG₂ L₀) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_kernG₂ hL u).continuousAt

lemma continuous_kernG₃ (L₀ : ℝ) : Continuous (kernG₃ L₀) := by
  unfold kernG₃
  refine continuous_const.mul ?_
  have hc : Continuous (fun p : ℝ × ℝ => plat L₀ p.2 * plat₃ L₀ (p.2 + p.1)) :=
    ((continuous_plat L₀).comp continuous_snd).mul
      ((continuous_plat₃ L₀).comp (continuous_snd.add continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L₀

lemma plat₁_eq_zero_outside {L₀ y : ℝ} (hL : 4 ≤ L₀) (hy : y ∉ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀) :
    plat₁ L₀ y = 0 := by
  simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hy
  have h1 : ramp₁ y = 0 := by
    unfold ramp₁; split_ifs with h
    · exfalso; rcases hy.1 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h2 : ramp₁ (L₀ - y) = 0 := by
    unfold ramp₁; split_ifs with h
    · exfalso; rcases hy.2 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  simp [plat₁, h1, h2]

lemma plat₂_eq_zero_outside {L₀ y : ℝ} (hL : 4 ≤ L₀) (hy : y ∉ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀) :
    plat₂ L₀ y = 0 := by
  simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hy
  have h1 : ramp₁ y = 0 := by
    unfold ramp₁; split_ifs with h
    · exfalso; rcases hy.1 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h2 : ramp₁ (L₀ - y) = 0 := by
    unfold ramp₁; split_ifs with h
    · exfalso; rcases hy.2 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h3 : ramp₂ y = 0 := by
    unfold ramp₂; split_ifs with h
    · exfalso; rcases hy.1 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h4 : ramp₂ (L₀ - y) = 0 := by
    unfold ramp₂; split_ifs with h
    · exfalso; rcases hy.2 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  simp [plat₂, h1, h2, h3, h4]

lemma plat₃_eq_zero_outside {L₀ y : ℝ} (hL : 4 ≤ L₀) (hy : y ∉ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀) :
    plat₃ L₀ y = 0 := by
  simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hy
  have h1 : ramp₁ y = 0 := by
    unfold ramp₁; split_ifs with h
    · exfalso; rcases hy.1 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h2 : ramp₁ (L₀ - y) = 0 := by
    unfold ramp₁; split_ifs with h
    · exfalso; rcases hy.2 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h3 : ramp₂ y = 0 := by
    unfold ramp₂; split_ifs with h
    · exfalso; rcases hy.1 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h4 : ramp₂ (L₀ - y) = 0 := by
    unfold ramp₂; split_ifs with h
    · exfalso; rcases hy.2 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h5 : ramp₃ y = 0 := by
    unfold ramp₃; split_ifs with h
    · exfalso; rcases hy.1 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  have h6 : ramp₃ (L₀ - y) = 0 := by
    unfold ramp₃; split_ifs with h
    · exfalso; rcases hy.2 with hlt | hgt <;> linarith [h.1, h.2]
    · rfl
  simp [plat₃, h1, h2, h3, h4, h5, h6]

lemma integral_abs_shift_le_two_mul {L₀ M : ℝ} (hL : 4 ≤ L₀) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_zero : ∀ y, y ∉ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀ → g y = 0)
    (hg_bd : ∀ y, |g y| ≤ M) (u : ℝ) :
    ∫ y in (0 : ℝ)..L₀, |plat L₀ y * g (y + u)| ≤ 2 * M := by
  have hint_g : Integrable (fun y : ℝ => |g y|) := by
    have hcs : HasCompactSupport (fun y : ℝ => |g y|) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := L₀)) fun y hy => ?_
      by_contra hnot
      have hne : g y ≠ 0 := by simpa [Function.mem_support] using hy
      have hmem : y ∈ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀ := by
        by_contra h0; exact hne (hg_zero y h0)
      rcases hmem with h1 | h2
      · exact hnot ⟨h1.1, by linarith [h1.2]⟩
      · exact hnot ⟨by linarith [h2.1], h2.2⟩
    exact hg_cont.abs.integrable_of_hasCompactSupport hcs
  have hint_shift : Integrable (fun y : ℝ => |g (y + u)|) :=
    hint_g.comp_add_right u
  have h1 : ∫ y in (0 : ℝ)..L₀, |plat L₀ y * g (y + u)| ≤ ∫ y : ℝ, |g (y + u)| := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ L₀)]
    calc ∫ y in Ioc (0 : ℝ) L₀, |plat L₀ y * g (y + u)|
        ≤ ∫ y in Ioc (0 : ℝ) L₀, |g (y + u)| := by
          refine MeasureTheory.setIntegral_mono_on
            (((continuous_plat L₀).mul (hg_cont.comp (continuous_id.add continuous_const))).abs.integrableOn_Ioc)
            hint_shift.integrableOn measurableSet_Ioc fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (plat_nonneg L₀ y)]
          exact (mul_le_mul_of_nonneg_right (plat_le_one L₀ y) (abs_nonneg _)).trans (by rw [one_mul])
      _ ≤ ∫ y : ℝ, |g (y + u)| :=
          MeasureTheory.setIntegral_le_integral hint_shift (Filter.Eventually.of_forall fun y => abs_nonneg _)
  have h2 : ∫ y : ℝ, |g (y + u)| = ∫ y in (0 : ℝ)..L₀, |g y| := by
    rw [MeasureTheory.integral_add_right_eq_self (fun y => |g y|) u,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ L₀),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hnot : y ∉ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀ := fun h => by
      rcases h with h1 | h2
      · exact hy ⟨h1.1, by linarith [h1.2]⟩
      · exact hy ⟨by linarith [h2.1], h2.2⟩
    rw [hg_zero y hnot, abs_zero]
  have h3 : ∫ y in (0 : ℝ)..L₀, |g y| ≤ 2 * M := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.abs.intervalIntegrable 0 1) (hg_cont.abs.intervalIntegrable 1 L₀),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.abs.intervalIntegrable 1 (L₀ - 1)) (hg_cont.abs.intervalIntegrable (L₀ - 1) L₀)]
    have hmid : ∫ y in (1 : ℝ)..(L₀ - 1), |g y| = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hnot : y ∉ Icc (0 : ℝ) 1 ∪ Icc (L₀ - 1) L₀ := by
        simp only [mem_union, mem_Icc, not_or, not_and_or, not_le]
        exact ⟨Or.inr hy.1, Or.inl hy.2⟩
      rw [hg_zero y hnot, abs_zero]
    have ha : ∫ y in (0 : ℝ)..1, |g y| ≤ M := by
      calc ∫ y in (0 : ℝ)..1, |g y| ≤ ∫ _ in (0 : ℝ)..1, M :=
            intervalIntegral.integral_mono_on zero_le_one (hg_cont.abs.intervalIntegrable _ _)
              intervalIntegrable_const fun y _ => hg_bd y
        _ = M := by simp
    have hb : ∫ y in (L₀ - 1)..L₀, |g y| ≤ M := by
      calc ∫ y in (L₀ - 1)..L₀, |g y| ≤ ∫ _ in (L₀ - 1)..L₀, M :=
            intervalIntegral.integral_mono_on (by linarith) (hg_cont.abs.intervalIntegrable _ _)
              intervalIntegrable_const fun y _ => hg_bd y
        _ = M := by simp
    linarith
  linarith

lemma abs_kernG₁_le {L₀ : ℝ} (hL : 4 ≤ L₀) (u : ℝ) : |kernG₁ L₀ u| ≤ 12 / L₀ := by
  have hLpos : 0 < L₀ := by linarith
  unfold kernG₁
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L₀)]
  have h1 : |∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₁ L₀ (y + u)| ≤
      ∫ y in (0 : ℝ)..L₀, |plat L₀ y * plat₁ L₀ (y + u)| :=
    intervalIntegral.abs_integral_le_integral_abs hLpos.le
  have h2 := integral_abs_shift_le_two_mul hL (by norm_num : (0 : ℝ) ≤ 6)
    (continuous_plat₁ L₀) (fun y hy => plat₁_eq_zero_outside hL hy) (fun x => by
      unfold plat₁
      have e1 := abs_sub (ramp₁ x * ramp (L₀ - x)) (ramp x * ramp₁ (L₀ - x))
      have ha : |ramp₁ x * ramp (L₀ - x)| ≤ 3 := by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
        exact (mul_le_mul (abs_ramp₁_le x) (ramp_le_one _) (ramp_nonneg _) (by norm_num)).trans (by norm_num)
      have hb : |ramp x * ramp₁ (L₀ - x)| ≤ 3 := by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
        exact (mul_le_mul (ramp_le_one x) (abs_ramp₁_le _) (abs_nonneg _) zero_le_one).trans (by norm_num)
      linarith) u
  calc (1 / L₀) * |∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₁ L₀ (y + u)|
      ≤ (1 / L₀) * (2 * 6) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 12 / L₀ := by ring

lemma abs_kernG₂_le {L₀ : ℝ} (hL : 4 ≤ L₀) (u : ℝ) : |kernG₂ L₀ u| ≤ 25000 / L₀ := by
  have hLpos : 0 < L₀ := by linarith
  unfold kernG₂
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L₀)]
  have h1 : |∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₂ L₀ (y + u)| ≤
      ∫ y in (0 : ℝ)..L₀, |plat L₀ y * plat₂ L₀ (y + u)| :=
    intervalIntegral.abs_integral_le_integral_abs hLpos.le
  have h2 := integral_abs_shift_le_two_mul hL (by norm_num : (0 : ℝ) ≤ 12500)
    (continuous_plat₂ L₀) (fun y hy => plat₂_eq_zero_outside hL hy) (fun x => by
      unfold plat₂
      have e1 := abs_add_le (ramp₂ x * ramp (L₀ - x) - 2 * ramp₁ x * ramp₁ (L₀ - x)) (ramp x * ramp₂ (L₀ - x))
      have e2 := abs_sub (ramp₂ x * ramp (L₀ - x)) (2 * ramp₁ x * ramp₁ (L₀ - x))
      have ha : |ramp₂ x * ramp (L₀ - x)| ≤ 6000 := by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
        exact (mul_le_mul (abs_ramp₂_le x) (ramp_le_one _) (ramp_nonneg _) (by norm_num)).trans (by norm_num)
      have hb : |2 * ramp₁ x * ramp₁ (L₀ - x)| ≤ 18 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := abs_ramp₁_le x; have h2 := abs_ramp₁_le (L₀ - x)
        nlinarith [abs_nonneg (ramp₁ x), abs_nonneg (ramp₁ (L₀ - x))]
      have hc : |ramp x * ramp₂ (L₀ - x)| ≤ 6000 := by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
        exact (mul_le_mul (ramp_le_one x) (abs_ramp₂_le _) (abs_nonneg _) zero_le_one).trans (by norm_num)
      linarith) u
  calc (1 / L₀) * |∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₂ L₀ (y + u)|
      ≤ (1 / L₀) * (2 * 12500) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 25000 / L₀ := by ring

lemma abs_kernG₃_le {L₀ : ℝ} (hL : 4 ≤ L₀) (u : ℝ) : |kernG₃ L₀ u| ≤ 300000 / L₀ := by
  have hLpos : 0 < L₀ := by linarith
  unfold kernG₃
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L₀)]
  have h1 : |∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₃ L₀ (y + u)| ≤
      ∫ y in (0 : ℝ)..L₀, |plat L₀ y * plat₃ L₀ (y + u)| :=
    intervalIntegral.abs_integral_le_integral_abs hLpos.le
  have h2 := integral_abs_shift_le_two_mul hL (by norm_num : (0 : ℝ) ≤ 150000)
    (continuous_plat₃ L₀) (fun y hy => plat₃_eq_zero_outside hL hy) (fun x => by
      unfold plat₃
      have e1 := abs_sub (ramp₃ x * ramp (L₀ - x) - 3 * ramp₂ x * ramp₁ (L₀ - x) + 3 * ramp₁ x * ramp₂ (L₀ - x))
        (ramp x * ramp₃ (L₀ - x))
      have e2 := abs_add_le (ramp₃ x * ramp (L₀ - x) - 3 * ramp₂ x * ramp₁ (L₀ - x)) (3 * ramp₁ x * ramp₂ (L₀ - x))
      have e3 := abs_sub (ramp₃ x * ramp (L₀ - x)) (3 * ramp₂ x * ramp₁ (L₀ - x))
      have ha : |ramp₃ x * ramp (L₀ - x)| ≤ 20000 := by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
        exact (mul_le_mul (abs_ramp₃_le x) (ramp_le_one _) (ramp_nonneg _) (by norm_num)).trans (by norm_num)
      have hb : |3 * ramp₂ x * ramp₁ (L₀ - x)| ≤ 54000 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 := abs_ramp₂_le x; have h2 := abs_ramp₁_le (L₀ - x)
        nlinarith [abs_nonneg (ramp₂ x), abs_nonneg (ramp₁ (L₀ - x))]
      have hc : |3 * ramp₁ x * ramp₂ (L₀ - x)| ≤ 54000 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 := abs_ramp₁_le x; have h2 := abs_ramp₂_le (L₀ - x)
        nlinarith [abs_nonneg (ramp₁ x), abs_nonneg (ramp₂ (L₀ - x))]
      have hd : |ramp x * ramp₃ (L₀ - x)| ≤ 20000 := by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _)]
        exact (mul_le_mul (ramp_le_one x) (abs_ramp₃_le _) (abs_nonneg _) zero_le_one).trans (by norm_num)
      linarith) u
  calc (1 / L₀) * |∫ y in (0 : ℝ)..L₀, plat L₀ y * plat₃ L₀ (y + u)|
      ≤ (1 / L₀) * (2 * 150000) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 300000 / L₀ := by ring


end Conrey1989
