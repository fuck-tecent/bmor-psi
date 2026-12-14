import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonCoreFI

/-!
# Type II Dispersion S0/S1 Core: Smooth Polar Sandwich Kernel and Lipschitz Bounds

Provides the continuous, compactly supported, globally Lipschitz smooth polar sandwich kernel
`smoothKernel` used by `TypeIIDispersionS01FI` to prove `bonf_offdiag_S0_S1_main_error_bound`,
together with its explicit Lipschitz constant (`smoothKernel_lipschitz`), exact 2D-to-polar
integral evaluation (`integral_smoothKernel_eq_polar`), and angular sandwich gap bound
(`polar_sandwich_gap_le`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical


/-- Smooth angular bump evaluated directly on `(c, s) = (cos θ, sin θ)` (avoids branch cuts). -/
noncomputable def angBumpCS (isHi : Bool) (η δ_ang c s : ℝ) : ℝ :=
  if isHi then smoothStep ((c + η) / η) * smoothStep ((s - (δ_ang - η)) / η)
  else smoothStep (c / η) * smoothStep ((s - δ_ang) / η)

lemma angBumpCS_eq_angBump (isHi : Bool) (η δ_ang θ : ℝ) :
    angBumpCS isHi η δ_ang (Real.cos θ) (Real.sin θ) =
      if isHi then angBumpHi η δ_ang θ else angBumpLo η δ_ang θ := by
  cases isHi <;> rfl

lemma angBumpCS_nonneg (isHi : Bool) (η δ_ang c s : ℝ) :
    0 ≤ angBumpCS isHi η δ_ang c s := by
  unfold angBumpCS
  split_ifs <;> exact mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _)

lemma angBumpCS_le_one (isHi : Bool) (η δ_ang c s : ℝ) :
    angBumpCS isHi η δ_ang c s ≤ 1 := by
  unfold angBumpCS
  split_ifs <;>
    exact (mul_le_mul (smoothStep_le_one _) (smoothStep_le_one _) (smoothStep_nonneg _) zero_le_one).trans_eq (mul_one _)

lemma smoothStep_lipschitz (u v : ℝ) : |smoothStep u - smoothStep v| ≤ 2 * |u - v| := by
  have h1 : |smoothStep u - smoothStep v| ≤ (15 / 8 : ℝ) * |u - v| := by
    have hdiff : ∀ x : ℝ, DifferentiableAt ℝ smoothStep x := fun x =>
      (hasDerivAt_smoothStep x).differentiableAt
    have hbd : ∀ x : ℝ, ‖deriv smoothStep x‖ ≤ (15 / 8 : ℝ) := fun x => by
      rw [Real.norm_eq_abs, (hasDerivAt_smoothStep x).deriv]; exact abs_smoothStepD1_le x
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x)
      (fun x _ => hbd x) convex_univ (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using hlip
  linarith [abs_nonneg (u - v)]

lemma angBumpCS_lipschitz {η : ℝ} (hη : 0 < η) (isHi : Bool) (δ_ang c₁ s₁ c₂ s₂ : ℝ) :
    |angBumpCS isHi η δ_ang c₁ s₁ - angBumpCS isHi η δ_ang c₂ s₂| ≤
      (2 / η) * (|c₁ - c₂| + |s₁ - s₂|) := by
  have hprod : ∀ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 → 0 ≤ b₂ → b₂ ≤ 1 →
      |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂ ha1 ha1' hb2 hb2'
    have hsplit : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
    rw [hsplit]
    calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
        ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = a₁ * |b₁ - b₂| + |a₁ - a₂| * b₂ := by rw [abs_mul, abs_mul, abs_of_nonneg ha1, abs_of_nonneg hb2]
      _ ≤ 1 * |b₁ - b₂| + |a₁ - a₂| * 1 := by
          have h1 := mul_le_mul_of_nonneg_right ha1' (abs_nonneg (b₁ - b₂))
          have h2 := mul_le_mul_of_nonneg_left hb2' (abs_nonneg (a₁ - a₂))
          linarith
      _ = |a₁ - a₂| + |b₁ - b₂| := by ring
  unfold angBumpCS
  cases isHi
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := hprod (smoothStep (c₁ / η)) (smoothStep ((s₁ - δ_ang) / η))
      (smoothStep (c₂ / η)) (smoothStep ((s₂ - δ_ang) / η))
      (smoothStep_nonneg _) (smoothStep_le_one _) (smoothStep_nonneg _) (smoothStep_le_one _)
    have hc := smoothStep_lipschitz (c₁ / η) (c₂ / η)
    have hs := smoothStep_lipschitz ((s₁ - δ_ang) / η) ((s₂ - δ_ang) / η)
    have hce : |c₁ / η - c₂ / η| = |c₁ - c₂| / η := by rw [← sub_div, abs_div, abs_of_pos hη]
    have hse : |(s₁ - δ_ang) / η - (s₂ - δ_ang) / η| = |s₁ - s₂| / η := by
      rw [← sub_div, show (s₁ - δ_ang) - (s₂ - δ_ang) = s₁ - s₂ by ring, abs_div, abs_of_pos hη]
    rw [hce] at hc; rw [hse] at hs
    have : (2 / η) * (|c₁ - c₂| + |s₁ - s₂|) = 2 * (|c₁ - c₂| / η) + 2 * (|s₁ - s₂| / η) := by ring
    linarith
  · simp only [↓reduceIte]
    have h1 := hprod (smoothStep ((c₁ + η) / η)) (smoothStep ((s₁ - (δ_ang - η)) / η))
      (smoothStep ((c₂ + η) / η)) (smoothStep ((s₂ - (δ_ang - η)) / η))
      (smoothStep_nonneg _) (smoothStep_le_one _) (smoothStep_nonneg _) (smoothStep_le_one _)
    have hc := smoothStep_lipschitz ((c₁ + η) / η) ((c₂ + η) / η)
    have hs := smoothStep_lipschitz ((s₁ - (δ_ang - η)) / η) ((s₂ - (δ_ang - η)) / η)
    have hce : |(c₁ + η) / η - (c₂ + η) / η| = |c₁ - c₂| / η := by
      rw [← sub_div, show (c₁ + η) - (c₂ + η) = c₁ - c₂ by ring, abs_div, abs_of_pos hη]
    have hse : |(s₁ - (δ_ang - η)) / η - (s₂ - (δ_ang - η)) / η| = |s₁ - s₂| / η := by
      rw [← sub_div, show (s₁ - (δ_ang - η)) - (s₂ - (δ_ang - η)) = s₁ - s₂ by ring, abs_div, abs_of_pos hη]
    rw [hce] at hc; rw [hse] at hs
    have : (2 / η) * (|c₁ - c₂| + |s₁ - s₂|) = 2 * (|c₁ - c₂| / η) + 2 * (|s₁ - s₂| / η) := by ring
    linarith

lemma smoothStep_continuous : Continuous smoothStep :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_smoothStep u).continuousAt)

private lemma radBump_eq_prod {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁) (t : ℝ) :
    radBump M₀ M₁ t = smoothStep ((t - M₀ / 2) / (M₀ / 2)) * smoothStep ((2 * M₁ - t) / M₁) := by
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hM₀ hM₀₁
  unfold radBump
  by_cases hA : t ≤ M₀ / 2
  · rw [ite_eq_left_iff.mpr (fun h => (h hA).elim)]
    have hu : (t - M₀ / 2) / (M₀ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [smoothStep_eq_zero_of_le hu, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h => (hA h).elim)]
    by_cases hB : t ≤ M₀
    · rw [ite_eq_left_iff.mpr (fun h => (h hB).elim)]
      have hv : 1 ≤ (2 * M₁ - t) / M₁ := by rw [one_le_div hM₁]; linarith
      rw [smoothStep_eq_one_of_ge hv, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h => (hB h).elim)]
      have hu : 1 ≤ (t - M₀ / 2) / (M₀ / 2) := by rw [one_le_div (by positivity)]; linarith
      rw [smoothStep_eq_one_of_ge hu, one_mul]
      by_cases hC : t ≤ M₁
      · rw [ite_eq_left_iff.mpr (fun h => (h hC).elim)]
        have hv : 1 ≤ (2 * M₁ - t) / M₁ := by rw [one_le_div hM₁]; linarith
        exact (smoothStep_eq_one_of_ge hv).symm
      · rw [ite_eq_right_iff.mpr (fun h => (hC h).elim)]
        by_cases hD : t ≤ 2 * M₁
        · rw [ite_eq_left_iff.mpr (fun h => (h hD).elim)]
        · rw [ite_eq_right_iff.mpr (fun h => (hD h).elim)]
          have hv : (2 * M₁ - t) / M₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hM₁.le
          exact (smoothStep_eq_zero_of_le hv).symm

lemma radBump_continuous {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁) :
    Continuous (radBump M₀ M₁) := by
  have hfun : radBump M₀ M₁ = fun t => smoothStep ((t - M₀ / 2) / (M₀ / 2)) * smoothStep ((2 * M₁ - t) / M₁) :=
    funext (radBump_eq_prod hM₀ hM₀₁)
  rw [hfun]
  exact (smoothStep_continuous.comp ((continuous_id.sub continuous_const).div_const _)).mul
    (smoothStep_continuous.comp ((continuous_const.sub continuous_id).div_const _))

lemma radBump_lipschitz {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁) (t₁ t₂ : ℝ) :
    |radBump M₀ M₁ t₁ - radBump M₀ M₁ t₂| ≤ (6 / M₀) * |t₁ - t₂| := by
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hM₀ hM₀₁
  rw [radBump_eq_prod hM₀ hM₀₁ t₁, radBump_eq_prod hM₀ hM₀₁ t₂]
  set a₁ := smoothStep ((t₁ - M₀ / 2) / (M₀ / 2))
  set a₂ := smoothStep ((t₂ - M₀ / 2) / (M₀ / 2))
  set b₁ := smoothStep ((2 * M₁ - t₁) / M₁)
  set b₂ := smoothStep ((2 * M₁ - t₂) / M₁)
  have ha1_le : a₁ ≤ 1 := smoothStep_le_one _
  have hb2_le : b₂ ≤ 1 := smoothStep_le_one _
  have ha1_nn : 0 ≤ a₁ := smoothStep_nonneg _
  have hb2_nn : 0 ≤ b₂ := smoothStep_nonneg _
  have hsp : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsp]
  have htri : |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
    calc _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = a₁ * |b₁ - b₂| + |a₁ - a₂| * b₂ := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha1_nn, abs_of_nonneg hb2_nn]
      _ ≤ 1 * |b₁ - b₂| + |a₁ - a₂| * 1 := by
          have h1 := mul_le_mul_of_nonneg_right ha1_le (abs_nonneg (b₁ - b₂))
          have h2 := mul_le_mul_of_nonneg_left hb2_le (abs_nonneg (a₁ - a₂))
          linarith
      _ = |a₁ - a₂| + |b₁ - b₂| := by ring
  have ha : |a₁ - a₂| ≤ (4 / M₀) * |t₁ - t₂| := by
    have h1 : |a₁ - a₂| ≤ 2 * |(t₁ - M₀ / 2) / (M₀ / 2) - (t₂ - M₀ / 2) / (M₀ / 2)| :=
      smoothStep_lipschitz _ _
    have h2 : |(t₁ - M₀ / 2) / (M₀ / 2) - (t₂ - M₀ / 2) / (M₀ / 2)| = 2 * |t₁ - t₂| / M₀ := by
      rw [← sub_div, show (t₁ - M₀ / 2) - (t₂ - M₀ / 2) = t₁ - t₂ by ring, abs_div,
        abs_of_pos (by positivity : 0 < M₀ / 2)]; ring
    rw [h2] at h1
    linarith [show 2 * (2 * |t₁ - t₂| / M₀) = (4 / M₀) * |t₁ - t₂| by ring]
  have hb : |b₁ - b₂| ≤ (2 / M₀) * |t₁ - t₂| := by
    have h1 : |b₁ - b₂| ≤ 2 * |(2 * M₁ - t₁) / M₁ - (2 * M₁ - t₂) / M₁| :=
      smoothStep_lipschitz _ _
    have h2 : |(2 * M₁ - t₁) / M₁ - (2 * M₁ - t₂) / M₁| = |t₁ - t₂| / M₁ := by
      rw [← sub_div, show (2 * M₁ - t₁) - (2 * M₁ - t₂) = -(t₁ - t₂) by ring, abs_div, abs_neg, abs_of_pos hM₁]
    rw [h2] at h1
    have h3 : |t₁ - t₂| / M₁ ≤ |t₁ - t₂| / M₀ := div_le_div_of_nonneg_left (abs_nonneg _) hM₀ hM₀₁
    linarith [show 2 * (|t₁ - t₂| / M₀) = (2 / M₀) * |t₁ - t₂| by ring]
  have : (4 / M₀) * |t₁ - t₂| + (2 / M₀) * |t₁ - t₂| = (6 / M₀) * |t₁ - t₂| := by ring
  linarith

/-- Globally continuous, compactly supported, smooth polar sandwich kernel on `ℝ × ℝ`
(no branch cuts, safe denominators outside the support). -/
noncomputable def smoothKernel (isHi : Bool) (η δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt)
    (p : ℝ × ℝ) : ℝ :=
  let r_safe := Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2))
  let nz1 := Real.sqrt (z₁.norm : ℝ)
  let nz2 := Real.sqrt (z₂.norm : ℝ)
  let c1 := (p.1 * (z₁.re : ℝ) - p.2 * (z₁.im : ℝ)) / (r_safe * nz1)
  let s1 := (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) / (r_safe * nz1)
  let c2 := (p.1 * (z₂.re : ℝ) - p.2 * (z₂.im : ℝ)) / (r_safe * nz2)
  let s2 := (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ)) / (r_safe * nz2)
  let im1_safe := max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * nz1) (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ))
  let im2_safe := max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * nz2) (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ))
  radBump (M₀ : ℝ) (M₁ : ℝ) (p.1 ^ 2 + p.2 ^ 2) *
    angBumpCS isHi η δ_ang c1 s1 * angBumpCS isHi η δ_ang c2 s2 /
    Real.sqrt (im1_safe * im2_safe)

lemma smoothKernel_nonneg (isHi : Bool) (η δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) (p : ℝ × ℝ) :
    0 ≤ smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ p := by
  unfold smoothKernel
  exact div_nonneg (mul_nonneg (mul_nonneg (radBump_nonneg _ _ _) (angBumpCS_nonneg _ _ _ _ _))
    (angBumpCS_nonneg _ _ _ _ _)) (Real.sqrt_nonneg _)

lemma smoothKernel_eq_zero_of_norm_gt {isHi : Bool} {η δ_ang : ℝ} {M₀ M₁ : ℕ}
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (z₁ z₂ : GaussianInt) {p : ℝ × ℝ}
    (hp : 2 * (M₁ : ℝ) < p.1 ^ 2 + p.2 ^ 2) :
    smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ p = 0 := by
  unfold smoothKernel
  rw [radBump_eq_zero_of_ge (by exact_mod_cast hM₀) (by exact_mod_cast hM₀₁) hp.le]
  simp

lemma smoothKernel_continuous (isHi : Bool) {η δ_ang : ℝ} (_hη : 0 < η) (hδ : 0 < δ_ang)
    {M₀ M₁ : ℕ} (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    Continuous (smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂) := by
  unfold smoothKernel
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₀₁R : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
  have hnz1 : 0 < Real.sqrt (z₁.norm : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hz₁)
  have hnz2 : 0 < Real.sqrt (z₂.norm : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hz₂)
  have hrad_cont : Continuous (fun p : ℝ × ℝ => radBump (M₀ : ℝ) (M₁ : ℝ) (p.1 ^ 2 + p.2 ^ 2)) :=
    (radBump_continuous hM₀p hM₀₁R).comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hr_cont : Continuous (fun p : ℝ × ℝ => Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
  have hr_ne : ∀ p : ℝ × ℝ, Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ) ≠ 0 :=
    fun p => mul_ne_zero (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))).ne' hnz1.ne'
  have hr_ne2 : ∀ p : ℝ × ℝ, Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ) ≠ 0 :=
    fun p => mul_ne_zero (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))).ne' hnz2.ne'
  have hs_cont : Continuous smoothStep := smoothStep_continuous
  have hc1_cont : Continuous (fun p : ℝ × ℝ => (p.1 * (z₁.re : ℝ) - p.2 * (z₁.im : ℝ)) /
      (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ))) :=
    ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).div
      (hr_cont.mul continuous_const) hr_ne
  have hs1_cont : Continuous (fun p : ℝ × ℝ => (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) /
      (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ))) :=
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).div
      (hr_cont.mul continuous_const) hr_ne
  have hc2_cont : Continuous (fun p : ℝ × ℝ => (p.1 * (z₂.re : ℝ) - p.2 * (z₂.im : ℝ)) /
      (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ))) :=
    ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).div
      (hr_cont.mul continuous_const) hr_ne2
  have hs2_cont : Continuous (fun p : ℝ × ℝ => (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ)) /
      (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ))) :=
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).div
      (hr_cont.mul continuous_const) hr_ne2
  have hang_cont : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g →
      Continuous (fun p => angBumpCS isHi η δ_ang (f p) (g p)) := by
    intro f g hf hg
    unfold angBumpCS
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hs_cont.comp (hf.div_const η)).mul (hs_cont.comp ((hg.sub continuous_const).div_const η))
    · simp only [↓reduceIte]
      exact (hs_cont.comp ((hf.add continuous_const).div_const η)).mul
        (hs_cont.comp ((hg.sub continuous_const).div_const η))
  have him1_cont : Continuous (fun p : ℝ × ℝ =>
      max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₁.norm : ℝ))
          (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ))) :=
    continuous_const.max ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
  have him2_cont : Continuous (fun p : ℝ × ℝ =>
      max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₂.norm : ℝ))
          (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ))) :=
    continuous_const.max ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
  have hden_ne : ∀ p : ℝ × ℝ,
      Real.sqrt (max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₁.norm : ℝ))
          (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) *
        max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₂.norm : ℝ))
          (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ))) ≠ 0 := by
    intro p
    refine (Real.sqrt_pos.mpr (mul_pos ?_ ?_)).ne'
    · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  exact ((hrad_cont.mul (hang_cont hc1_cont hs1_cont)).mul (hang_cont hc2_cont hs2_cont)).div
    (Real.continuous_sqrt.comp (him1_cont.mul him2_cont)) hden_ne

lemma smoothKernel_le {isHi : Bool} {η δ_ang : ℝ} (hδ : 0 < δ_ang)
    {M₀ M₁ D₀ : ℕ} (hM₀ : 1 ≤ M₀) (hD₀ : 1 ≤ D₀)
    {z₁ z₂ : GaussianInt} (hz₁ : (D₀ : ℤ) ≤ z₁.norm) (hz₂ : (D₀ : ℤ) ≤ z₂.norm) (p : ℝ × ℝ) :
    smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ p ≤
      8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) := by
  unfold smoothKernel
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hnum : radBump (M₀ : ℝ) (M₁ : ℝ) (p.1 ^ 2 + p.2 ^ 2) *
      angBumpCS isHi η δ_ang
        ((p.1 * (z₁.re : ℝ) - p.2 * (z₁.im : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ)))
        ((p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ))) *
      angBumpCS isHi η δ_ang
        ((p.1 * (z₂.re : ℝ) - p.2 * (z₂.im : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ)))
        ((p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ))) ≤ 1 := by
    have h1 := radBump_le_one (M₀ : ℝ) (M₁ : ℝ) (p.1 ^ 2 + p.2 ^ 2)
    have h2 := angBumpCS_le_one isHi η δ_ang
      ((p.1 * (z₁.re : ℝ) - p.2 * (z₁.im : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ)))
      ((p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₁.norm : ℝ)))
    have h3 := angBumpCS_le_one isHi η δ_ang
      ((p.1 * (z₂.re : ℝ) - p.2 * (z₂.im : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ)))
      ((p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ)) / (Real.sqrt (max ((M₀ : ℝ) / 4) (p.1 ^ 2 + p.2 ^ 2)) * Real.sqrt (z₂.norm : ℝ)))
    have h12 : radBump (M₀ : ℝ) (M₁ : ℝ) (p.1 ^ 2 + p.2 ^ 2) * _ ≤ 1 :=
      (mul_le_mul h1 h2 (angBumpCS_nonneg _ _ _ _ _) zero_le_one).trans_eq (mul_one _)
    exact (mul_le_mul h12 h3 (angBumpCS_nonneg _ _ _ _ _) zero_le_one).trans_eq (mul_one _)
  have hden_ge : δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) / 8 ≤
      Real.sqrt (max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₁.norm : ℝ))
          (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) *
        max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₂.norm : ℝ))
          (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ))) := by
    have hsq1 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₁.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hz₁)
    have hsq2 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₂.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hz₂)
    have hm1 : (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (D₀ : ℝ) ≤
        max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₁.norm : ℝ))
          (p.1 * (z₁.im : ℝ) + p.2 * (z₁.re : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsq1 (by positivity)).trans (le_max_left _ _)
    have hm2 : (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (D₀ : ℝ) ≤
        max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₂.norm : ℝ))
          (p.1 * (z₂.im : ℝ) + p.2 * (z₂.re : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans (le_max_left _ _)
    have hprod := mul_le_mul hm1 hm2 (by positivity) (by positivity)
    have hsq := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_mul_self (by positivity)] at hsq
    have hrew : (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (D₀ : ℝ) =
        δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) / 8 := by
      rw [Real.sqrt_div hM₀p.le, show Real.sqrt 4 = 2 by norm_num, Real.sqrt_mul hM₀p.le]; ring
    rwa [hrew] at hsq
  calc _ ≤ 1 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) / 8) :=
        div_le_div₀ zero_le_one hnum (by positivity) hden_ge
    _ = 8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) := by ring

/-- Pointwise sandwich for `smoothKernel` on any integer `w` with `w.norm ≥ M₀ / 2`:
`smoothKernel false ... (w.re, w.im) ≤ sharp_indicator_weight w ≤ smoothKernel true ... (w.re, w.im)`. -/
lemma smoothKernel_sandwich {η δ_ang : ℝ} (hδ : 0 < δ_ang) (_hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ : ℕ} (hM₀ : 4 ≤ M₀) (hD₀ : 1 ≤ D₀)
    {z₁ z₂ : GaussianInt} (hz₁ : (D₀ : ℤ) ≤ z₁.norm) (hz₂ : (D₀ : ℤ) ≤ z₂.norm)
    (h1_le : 1 ≤ δ_ang * Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ)))
    {w : GaussianInt} (hw_lo : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm) :
    smoothKernel false η δ_ang M₀ M₁ z₁ z₂ ((w.re : ℝ), (w.im : ℝ)) ≤
      (if (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
          (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
      else 0) ∧
    (if (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
        (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ)) then
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
    else 0) ≤
      smoothKernel true η δ_ang M₀ M₁ z₁ z₂ ((w.re : ℝ), (w.im : ℝ)) := by
  have hM₀_ge : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
    have : M₀ ≤ 4 * (M₀ / 2) := by omega
    have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hwn_eq : ((w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2) = (w.norm : ℝ) := by
    rw [gnorm_eq]; push_cast; rfl
  have hwn_ge : (M₀ : ℝ) / 4 ≤ (w.norm : ℝ) := by
    have h1 : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hw_lo
    rw [Int.cast_natCast] at h1; linarith
  have hwn_pos : (0 : ℝ) < (w.norm : ℝ) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast (by omega : 0 < M₀)) (by norm_num)) hwn_ge
  have hrsafe : Real.sqrt (max ((M₀ : ℝ) / 4) ((w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2)) = Real.sqrt (w.norm : ℝ) := by
    rw [hwn_eq, max_eq_right hwn_ge]
  have hnz_eq : ∀ z : GaussianInt, 0 < z.norm →
      Real.sqrt (w.norm : ℝ) * Real.sqrt (z.norm : ℝ) = Real.sqrt ((w * z).norm : ℝ) := fun z hz => by
    rw [← Real.sqrt_mul hwn_pos.le, Zsqrtd.norm_mul, Int.cast_mul]
  have hz1_pos : (0 : ℤ) < z₁.norm := by omega
  have hz2_pos : (0 : ℤ) < z₂.norm := by omega
  have hre_eq : ∀ z : GaussianInt, (w.re : ℝ) * (z.re : ℝ) - (w.im : ℝ) * (z.im : ℝ) = ((w * z).re : ℝ) := fun z => by
    rw [gmul_re]; push_cast; rfl
  have him_eq : ∀ z : GaussianInt, (w.re : ℝ) * (z.im : ℝ) + (w.im : ℝ) * (z.re : ℝ) = ((w * z).im : ℝ) := fun z => by
    rw [gmul_im]; push_cast; rfl
  -- Angle of `w * z`: `(c, s) = (cos θ, sin θ)` for `θ = Complex.arg (gToComplex (w * z))`
  have hcs_arg : ∀ z : GaussianInt, 0 < z.norm →
      let θ := Complex.arg (gToComplex (w * z))
      ((w * z).re : ℝ) / Real.sqrt ((w * z).norm : ℝ) = Real.cos θ ∧
      ((w * z).im : ℝ) / Real.sqrt ((w * z).norm : ℝ) = Real.sin θ := by
    intro z hz
    have hnorm_pos : (0 : ℝ) < ((w * z).norm : ℝ) := by
      rw [Zsqrtd.norm_mul, Int.cast_mul]; exact mul_pos hwn_pos (by exact_mod_cast hz)
    have hne : gToComplex (w * z) ≠ 0 := by
      intro h0
      have hre0 : ((w * z).re : ℝ) = 0 := congrArg Complex.re h0
      have him0 : ((w * z).im : ℝ) = 0 := congrArg Complex.im h0
      have hsq0 : ((w * z).norm : ℝ) = 0 := by rw [gnorm_eq]; push_cast; rw [hre0, him0]; ring
      linarith
    have hnorm_c : ‖gToComplex (w * z)‖ = Real.sqrt ((w * z).norm : ℝ) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change Real.sqrt (((w * z).re : ℝ) * ((w * z).re : ℝ) + ((w * z).im : ℝ) * ((w * z).im : ℝ)) = _
      rw [gnorm_eq]; push_cast; congr 1; ring
    exact ⟨by rw [Complex.cos_arg hne, hnorm_c]; rfl, by rw [Complex.sin_arg, hnorm_c]; rfl⟩
  -- For `w * z`: sharp condition matches `0 < cos θ ∧ δ_ang ≤ sin θ`
  have hcond_iff : ∀ z : GaussianInt, (D₀ : ℤ) ≤ z.norm →
      ((1 ≤ (w * z).re ∧ 1 ≤ (w * z).im ∧ δ_ang * Real.sqrt ((w * z).norm : ℝ) ≤ ((w * z).im : ℝ)) ↔
      (0 < Real.cos (Complex.arg (gToComplex (w * z))) ∧ δ_ang ≤ Real.sin (Complex.arg (gToComplex (w * z))))) := by
    intro z hz
    have hz_pos : (0 : ℤ) < z.norm := by omega
    have hnorm_pos : (0 : ℝ) < ((w * z).norm : ℝ) := by
      rw [Zsqrtd.norm_mul, Int.cast_mul]; exact mul_pos hwn_pos (by exact_mod_cast hz_pos)
    have hsq_pos : 0 < Real.sqrt ((w * z).norm : ℝ) := Real.sqrt_pos.mpr hnorm_pos
    obtain ⟨hcos, hsin⟩ := hcs_arg z hz_pos
    rw [← hcos, ← hsin, div_pos_iff_of_pos_right hsq_pos, le_div_iff₀ hsq_pos]
    constructor
    · rintro ⟨hre, _, him⟩; exact ⟨by exact_mod_cast (by omega : (0 : ℤ) < (w * z).re), him⟩
    · rintro ⟨hre, him⟩
      have hre1 : 1 ≤ (w * z).re := by
        have : (0 : ℤ) < (w * z).re := by exact_mod_cast hre
        omega
      have him1 : 1 ≤ (w * z).im := by
        have hlo_wz : (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ)) ≤ ((w * z).norm : ℝ) := by
          rw [Zsqrtd.norm_mul, Int.cast_mul]
          have h1 : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hw_lo
          rw [Int.cast_natCast] at h1
          exact mul_le_mul h1 (by exact_mod_cast hz) (by positivity) hwn_pos.le
        have him_ge1 : (1 : ℝ) ≤ ((w * z).im : ℝ) :=
          h1_le.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo_wz) hδ.le).trans him)
        exact_mod_cast him_ge1
      exact ⟨hre1, him1, him⟩
  -- Also whenever `angBumpHi ≠ 0`, `im_safe = (w * z).im`!
  have him_safe_eq : ∀ (isHi : Bool) (z : GaussianInt), (D₀ : ℤ) ≤ z.norm →
      angBumpCS isHi η δ_ang
        (((w * z).re : ℝ) / Real.sqrt ((w * z).norm : ℝ))
        (((w * z).im : ℝ) / Real.sqrt ((w * z).norm : ℝ)) ≠ 0 →
      max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ)) ((w * z).im : ℝ) = ((w * z).im : ℝ) := by
    intro isHi z hz hne
    have hz_pos : (0 : ℤ) < z.norm := by omega
    obtain ⟨hcos, hsin⟩ := hcs_arg z hz_pos
    rw [hcos, hsin, angBumpCS_eq_angBump] at hne
    have hsin_ge : δ_ang / 2 ≤ Real.sin (Complex.arg (gToComplex (w * z))) := by
      by_contra hlt; push Not at hlt
      apply hne
      have hhi0 := angBumpHi_eq_zero_of_sin_lt hη hη4 hlt
      cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hle := angBumpLo_le_angBumpHi (δ_ang := δ_ang) hη (Complex.arg (gToComplex (w * z)))
        linarith [angBumpLo_nonneg η δ_ang (Complex.arg (gToComplex (w * z)))]
      · simp only [↓reduceIte]; exact hhi0
    rw [← hsin, le_div_iff₀ (Real.sqrt_pos.mpr (by rw [Zsqrtd.norm_mul, Int.cast_mul]; exact mul_pos hwn_pos (by exact_mod_cast hz_pos)))] at hsin_ge
    rw [max_eq_right]
    have h1 : Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ) ≤ Real.sqrt ((w * z).norm : ℝ) := by
      rw [← hnz_eq z hz_pos]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hwn_ge) (Real.sqrt_nonneg _)
    have h2 : (δ_ang / 4) * (Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ)) ≤ (δ_ang / 4) * Real.sqrt ((w * z).norm : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [Real.sqrt_nonneg ((w * z).norm : ℝ)]
  -- Unfold and prove lower & upper bounds cleanly
  have hsk_rw : ∀ isHi : Bool,
      smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ ((w.re : ℝ), (w.im : ℝ)) =
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
          (if isHi then angBumpHi η δ_ang (Complex.arg (gToComplex (w * z₁)))
           else angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₁)))) *
          (if isHi then angBumpHi η δ_ang (Complex.arg (gToComplex (w * z₂)))
           else angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₂)))) /
          Real.sqrt (max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₁.norm : ℝ)) ((w * z₁).im : ℝ) *
                     max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₂.norm : ℝ)) ((w * z₂).im : ℝ)) := by
    intro isHi
    unfold smoothKernel
    dsimp only
    rw [hrsafe, hwn_eq, hnz_eq z₁ hz1_pos, hnz_eq z₂ hz2_pos, hre_eq, him_eq, hre_eq, him_eq,
      (hcs_arg z₁ hz1_pos).1, (hcs_arg z₁ hz1_pos).2, (hcs_arg z₂ hz2_pos).1, (hcs_arg z₂ hz2_pos).2,
      angBumpCS_eq_angBump, angBumpCS_eq_angBump]
  constructor
  · -- Lower bound
    by_cases h0 : smoothKernel false η δ_ang M₀ M₁ z₁ z₂ ((w.re : ℝ), (w.im : ℝ)) = 0
    · rw [h0]
      split_ifs
      · exact div_nonneg (radBump_nonneg _ _ _) (Real.sqrt_nonneg _)
      · exact le_refl 0
    · rw [hsk_rw false] at h0 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      have ha1_ne : angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₁))) ≠ 0 := by
        intro h; rw [h] at h0; simp at h0
      have ha2_ne : angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₂))) ≠ 0 := by
        intro h; rw [h] at h0; simp at h0
      have hc1 : 0 < Real.cos (Complex.arg (gToComplex (w * z₁))) ∧ δ_ang ≤ Real.sin (Complex.arg (gToComplex (w * z₁))) := by
        by_contra hn
        have hle := angBumpLo_le_indicator (δ_ang := δ_ang) hη (Complex.arg (gToComplex (w * z₁)))
        rw [ite_eq_right_iff.mpr (fun h => (hn h).elim)] at hle
        exact ha1_ne (le_antisymm hle (angBumpLo_nonneg _ _ _))
      have hc2 : 0 < Real.cos (Complex.arg (gToComplex (w * z₂))) ∧ δ_ang ≤ Real.sin (Complex.arg (gToComplex (w * z₂))) := by
        by_contra hn
        have hle := angBumpLo_le_indicator (δ_ang := δ_ang) hη (Complex.arg (gToComplex (w * z₂)))
        rw [ite_eq_right_iff.mpr (fun h => (hn h).elim)] at hle
        exact ha2_ne (le_antisymm hle (angBumpLo_nonneg _ _ _))
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨(hcond_iff z₁ hz₁).mpr hc1, (hcond_iff z₂ hz₂).mpr hc2⟩).elim)]
      have hs1 := him_safe_eq false z₁ hz₁ (by
        rw [(hcs_arg z₁ hz1_pos).1, (hcs_arg z₁ hz1_pos).2, angBumpCS_eq_angBump]; exact ha1_ne)
      have hs2 := him_safe_eq false z₂ hz₂ (by
        rw [(hcs_arg z₂ hz2_pos).1, (hcs_arg z₂ hz2_pos).2, angBumpCS_eq_angBump]; exact ha2_ne)
      rw [hs1, hs2]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h1 : angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₁))) ≤ 1 := angBumpLo_le_one _ _ _
      have h2 : angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₂))) ≤ 1 := angBumpLo_le_one _ _ _
      calc radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
              angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₁))) *
              angBumpLo η δ_ang (Complex.arg (gToComplex (w * z₂)))
          ≤ radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (radBump_nonneg _ _ _)) h2
              (angBumpLo_nonneg _ _ _) (mul_nonneg (radBump_nonneg _ _ _) zero_le_one)
        _ = radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) := by ring
  · -- Upper bound
    by_cases hcond :
        (1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im ∧ δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ)) ∧
        (1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im ∧ δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ))
    · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim), hsk_rw true]
      simp only [↓reduceIte]
      have hc1 := (hcond_iff z₁ hz₁).mp hcond.1
      have hc2 := (hcond_iff z₂ hz₂).mp hcond.2
      have ha1 : angBumpHi η δ_ang (Complex.arg (gToComplex (w * z₁))) = 1 :=
        le_antisymm (angBumpHi_le_one _ _ _)
          (by have := indicator_le_angBumpHi (δ_ang := δ_ang) hη (Complex.arg (gToComplex (w * z₁)))
              rwa [ite_eq_left_iff.mpr (fun h => (h hc1).elim)] at this)
      have ha2 : angBumpHi η δ_ang (Complex.arg (gToComplex (w * z₂))) = 1 :=
        le_antisymm (angBumpHi_le_one _ _ _)
          (by have := indicator_le_angBumpHi (δ_ang := δ_ang) hη (Complex.arg (gToComplex (w * z₂)))
              rwa [ite_eq_left_iff.mpr (fun h => (h hc2).elim)] at this)
      have hs1 := him_safe_eq true z₁ hz₁ (by
        rw [(hcs_arg z₁ hz1_pos).1, (hcs_arg z₁ hz1_pos).2, angBumpCS_eq_angBump]; simp [ha1])
      have hs2 := him_safe_eq true z₂ hz₂ (by
        rw [(hcs_arg z₂ hz2_pos).1, (hcs_arg z₂ hz2_pos).2, angBumpCS_eq_angBump]; simp [ha2])
      rw [ha1, ha2, hs1, hs2, mul_one, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
      exact smoothKernel_nonneg true η δ_ang M₀ M₁ z₁ z₂ _

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]
    exact (by linarith : a - c ≤ a - b).trans (le_abs_self _)
  · rw [max_eq_left ha, max_eq_right hb, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm]; exact (by linarith : b - c ≤ b - a).trans (le_abs_self _)
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma smoothKernel_ang_lip (isHi : Bool) {η δ_ang : ℝ} (hη : 0 < η)
    {M₀ D₀ : ℕ} (hM₀ : 4 ≤ M₀) (hD₀ : 1 ≤ D₀)
    {u v : ℝ × ℝ}
    (hrs_diff : |Real.sqrt (max ((M₀ : ℝ) / 4) (u.1 ^ 2 + u.2 ^ 2)) -
                 Real.sqrt (max ((M₀ : ℝ) / 4) (v.1 ^ 2 + v.2 ^ 2))| ≤
                5 * (|u.1 - v.1| + |u.2 - v.2|))
    {z : GaussianInt} (hz_lo : (D₀ : ℤ) ≤ z.norm) :
    let rs : ℝ × ℝ → ℝ := fun w => Real.sqrt (max ((M₀ : ℝ) / 4) (w.1 ^ 2 + w.2 ^ 2))
    let nz := Real.sqrt (z.norm : ℝ)
    |angBumpCS isHi η δ_ang ((u.1 * (z.re : ℝ) - u.2 * (z.im : ℝ)) / (rs u * nz))
                            ((u.1 * (z.im : ℝ) + u.2 * (z.re : ℝ)) / (rs u * nz)) -
     angBumpCS isHi η δ_ang ((v.1 * (z.re : ℝ) - v.2 * (z.im : ℝ)) / (rs v * nz))
                            ((v.1 * (z.im : ℝ) + v.2 * (z.re : ℝ)) / (rs v * nz))| ≤
      (88 / (η * Real.sqrt (M₀ : ℝ))) * (|u.1 - v.1| + |u.2 - v.2|) := by
  intro rs nz
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hnz_pos : 0 < nz := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : (0 : ℤ) < z.norm))
  set d_uv : ℝ := |u.1 - v.1| + |u.2 - v.2|
  have hrs_ge : ∀ w : ℝ × ℝ, Real.sqrt (M₀ : ℝ) / 2 ≤ rs w := fun w => by
    dsimp only [rs]
    calc Real.sqrt (M₀ : ℝ) / 2 = Real.sqrt ((M₀ : ℝ) / 4) := by rw [Real.sqrt_div hM₀p.le]; norm_num
      _ ≤ Real.sqrt (max ((M₀ : ℝ) / 4) (w.1 ^ 2 + w.2 ^ 2)) := Real.sqrt_le_sqrt (le_max_left _ _)
  have hre_le : |(z.re : ℝ)| ≤ nz := by
    have : ((z.re : ℝ)) ^ 2 ≤ (z.norm : ℝ) := by rw [gnorm_eq]; push_cast; linarith [sq_nonneg (z.im : ℝ)]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
  have him_le : |(z.im : ℝ)| ≤ nz := by
    have : ((z.im : ℝ)) ^ 2 ≤ (z.norm : ℝ) := by rw [gnorm_eq]; push_cast; linarith [sq_nonneg (z.re : ℝ)]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
  have hlin_diff : ∀ (a b : ℝ), |a| ≤ nz → |b| ≤ nz →
      |(u.1 * a + u.2 * b) / (rs u * nz) - (v.1 * a + v.2 * b) / (rs v * nz)| ≤
        (22 / Real.sqrt (M₀ : ℝ)) * d_uv := by
    intro a b ha hb
    have hru_pos : 0 < rs u := lt_of_lt_of_le (by positivity) (hrs_ge u)
    have hrv_pos : 0 < rs v := lt_of_lt_of_le (by positivity) (hrs_ge v)
    have hsp : (u.1 * a + u.2 * b) / (rs u * nz) - (v.1 * a + v.2 * b) / (rs v * nz) =
        ((u.1 - v.1) * a + (u.2 - v.2) * b) / (rs u * nz) +
        (v.1 * a + v.2 * b) * (rs v - rs u) / (rs u * rs v * nz) := by
      field_simp [hru_pos.ne', hrv_pos.ne', hnz_pos.ne']; ring
    rw [hsp]
    have ht1 : |((u.1 - v.1) * a + (u.2 - v.2) * b) / (rs u * nz)| ≤ (2 / Real.sqrt (M₀ : ℝ)) * d_uv := by
      rw [abs_div, abs_of_pos (mul_pos hru_pos hnz_pos)]
      have hnum : |(u.1 - v.1) * a + (u.2 - v.2) * b| ≤ nz * d_uv := by
        calc _ ≤ |(u.1 - v.1) * a| + |(u.2 - v.2) * b| := abs_add_le _ _
          _ = |u.1 - v.1| * |a| + |u.2 - v.2| * |b| := by rw [abs_mul, abs_mul]
          _ ≤ |u.1 - v.1| * nz + |u.2 - v.2| * nz := by
              have h1 := mul_le_mul_of_nonneg_left ha (abs_nonneg (u.1 - v.1))
              have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg (u.2 - v.2))
              linarith
          _ = nz * d_uv := by dsimp only [d_uv]; ring
      have hden : (Real.sqrt (M₀ : ℝ) / 2) * nz ≤ rs u * nz :=
        mul_le_mul_of_nonneg_right (hrs_ge u) hnz_pos.le
      calc _ ≤ (nz * d_uv) / ((Real.sqrt (M₀ : ℝ) / 2) * nz) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (2 / Real.sqrt (M₀ : ℝ)) * d_uv := by field_simp [hnz_pos.ne', (Real.sqrt_pos.mpr hM₀p).ne']
    have ht2 : |(v.1 * a + v.2 * b) * (rs v - rs u) / (rs u * rs v * nz)| ≤
        (20 / Real.sqrt (M₀ : ℝ)) * d_uv := by
      have hcs : |v.1 * a + v.2 * b| ≤ 2 * rs v * nz := by
        have hsq1 : (v.1 * a + v.2 * b) ^ 2 ≤ (v.1 ^ 2 + v.2 ^ 2) * (a ^ 2 + b ^ 2) := by
          have hid : (v.1 ^ 2 + v.2 ^ 2) * (a ^ 2 + b ^ 2) - (v.1 * a + v.2 * b) ^ 2 = (v.1 * b - v.2 * a) ^ 2 := by ring
          linarith [sq_nonneg (v.1 * b - v.2 * a)]
        have hsq2 : v.1 ^ 2 + v.2 ^ 2 ≤ rs v ^ 2 := by
          dsimp only [rs]; rw [Real.sq_sqrt (le_trans (by positivity) (le_max_left _ _))]
          exact le_max_right _ _
        have hsq3 : a ^ 2 + b ^ 2 ≤ 4 * nz ^ 2 := by
          have ha2 : a ^ 2 ≤ nz ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
          have hb2 : b ^ 2 ≤ nz ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
          linarith [sq_nonneg nz]
        have hsq4 : (v.1 * a + v.2 * b) ^ 2 ≤ (2 * rs v * nz) ^ 2 := by
          calc (v.1 * a + v.2 * b) ^ 2 ≤ (v.1 ^ 2 + v.2 ^ 2) * (a ^ 2 + b ^ 2) := hsq1
            _ ≤ rs v ^ 2 * (4 * nz ^ 2) := mul_le_mul hsq2 hsq3 (by positivity) (by positivity)
            _ = (2 * rs v * nz) ^ 2 := by ring
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hsq4).trans (by rw [Real.sqrt_sq (by positivity)])
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < rs u * rs v * nz), abs_sub_comm]
      have hnum : |v.1 * a + v.2 * b| * |rs u - rs v| ≤ (2 * rs v * nz) * (5 * d_uv) :=
        mul_le_mul hcs hrs_diff (abs_nonneg _) (by positivity)
      have hden : (Real.sqrt (M₀ : ℝ) / 2) * rs v * nz ≤ rs u * rs v * nz :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrs_ge u) hrv_pos.le) hnz_pos.le
      calc _ ≤ ((2 * rs v * nz) * (5 * d_uv)) / ((Real.sqrt (M₀ : ℝ) / 2) * rs v * nz) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (20 / Real.sqrt (M₀ : ℝ)) * d_uv := by
            field_simp [hrv_pos.ne', hnz_pos.ne', (Real.sqrt_pos.mpr hM₀p).ne']; ring
    have htri := abs_add_le (((u.1 - v.1) * a + (u.2 - v.2) * b) / (rs u * nz))
      ((v.1 * a + v.2 * b) * (rs v - rs u) / (rs u * rs v * nz))
    linarith [show (2 / Real.sqrt (M₀ : ℝ)) * d_uv + (20 / Real.sqrt (M₀ : ℝ)) * d_uv = (22 / Real.sqrt (M₀ : ℝ)) * d_uv by ring]
  have hc_diff := hlin_diff (z.re : ℝ) (-(z.im : ℝ)) hre_le (by rwa [abs_neg])
  have hs_diff := hlin_diff (z.im : ℝ) (z.re : ℝ) him_le hre_le
  have hc_rew : (u.1 * (z.re : ℝ) - u.2 * (z.im : ℝ)) / (rs u * nz) =
      (u.1 * (z.re : ℝ) + u.2 * (-(z.im : ℝ))) / (rs u * nz) := by ring
  have hc_rew2 : (v.1 * (z.re : ℝ) - v.2 * (z.im : ℝ)) / (rs v * nz) =
      (v.1 * (z.re : ℝ) + v.2 * (-(z.im : ℝ))) / (rs v * nz) := by ring
  rw [hc_rew, hc_rew2]
  have hang_lip := angBumpCS_lipschitz hη isHi δ_ang
    ((u.1 * (z.re : ℝ) + u.2 * (-(z.im : ℝ))) / (rs u * nz))
    ((u.1 * (z.im : ℝ) + u.2 * (z.re : ℝ)) / (rs u * nz))
    ((v.1 * (z.re : ℝ) + v.2 * (-(z.im : ℝ))) / (rs v * nz))
    ((v.1 * (z.im : ℝ) + v.2 * (z.re : ℝ)) / (rs v * nz))
  calc _ ≤ (2 / η) * ((22 / Real.sqrt (M₀ : ℝ)) * d_uv + (22 / Real.sqrt (M₀ : ℝ)) * d_uv) :=
        hang_lip.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = (88 / (η * Real.sqrt (M₀ : ℝ))) * d_uv := by ring

private lemma smoothKernel_den_lip {δ_ang : ℝ} (hδ : 0 < δ_ang)
    {M₀ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hD₀ : 1 ≤ D₀) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (u v : ℝ × ℝ) :
    let ims : GaussianInt → ℝ × ℝ → ℝ := fun z w =>
      max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ))
          (w.1 * (z.im : ℝ) + w.2 * (z.re : ℝ))
    |1 / Real.sqrt (ims z₁ u * ims z₂ u) - 1 / Real.sqrt (ims z₁ v * ims z₂ v)| ≤
      (512 / (δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * (|u.1 - v.1| + |u.2 - v.2|) := by
  intro ims
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD₁2R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
  set d_uv : ℝ := |u.1 - v.1| + |u.2 - v.2|
  have hd_nn : 0 ≤ d_uv := by positivity
  have hims_ge : ∀ z : GaussianInt, (D₀ : ℤ) ≤ z.norm → ∀ w : ℝ × ℝ,
      (δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ) ≤ ims z w := fun z hz w => by
    dsimp only [ims]
    have h1 : Real.sqrt ((M₀ : ℝ) / 4) = Real.sqrt (M₀ : ℝ) / 2 := by
      rw [Real.sqrt_div hM₀p.le]; norm_num
    have h2 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hz)
    calc (δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)
        = (δ_ang / 4) * (Real.sqrt (M₀ : ℝ) / 2) * Real.sqrt (D₀ : ℝ) := by ring
      _ ≤ (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := le_max_left _ _
  have hims_inv_le : ∀ z : GaussianInt, (D₀ : ℤ) ≤ z.norm → ∀ w : ℝ × ℝ,
      1 / Real.sqrt (ims z w) ≤ 4 / Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by
    intro z hz w
    have hge := hims_ge z hz w
    have hsq : Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 4 ≤ Real.sqrt (ims z w) := by
      have h1 : (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 16 ≤ ims z w := by
        have hpos : 0 ≤ δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ) := by positivity
        linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div (by positivity), show Real.sqrt 16 = 4 by norm_num] at h2
    calc 1 / Real.sqrt (ims z w)
        ≤ 1 / (Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 4) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      _ = 4 / Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by ring
  have hims_inv_diff : ∀ z : GaussianInt, (D₀ : ℤ) ≤ z.norm → z.norm ≤ (D₁ : ℤ) →
      |1 / Real.sqrt (ims z u) - 1 / Real.sqrt (ims z v)| ≤
        (64 * Real.sqrt (D₀ : ℝ) /
          ((δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) *
            Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)))) * d_uv := by
    intro z hz_lo hz_hi
    set A := ims z u
    set B := ims z v
    set m := (δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)
    have hm_pos : 0 < m := by positivity
    have hA_ge : m ≤ A := hims_ge z hz_lo u
    have hB_ge : m ≤ B := hims_ge z hz_lo v
    have hA_pos : 0 < A := lt_of_lt_of_le hm_pos hA_ge
    have hB_pos : 0 < B := lt_of_lt_of_le hm_pos hB_ge
    have hdiff_AB : |A - B| ≤ 2 * Real.sqrt (D₀ : ℝ) * d_uv := by
      dsimp only [A, B, ims]
      have hmax := abs_max_sub_max_le
        ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ))
        (u.1 * (z.im : ℝ) + u.2 * (z.re : ℝ)) (v.1 * (z.im : ℝ) + v.2 * (z.re : ℝ))
      have hlin : (u.1 * (z.im : ℝ) + u.2 * (z.re : ℝ)) - (v.1 * (z.im : ℝ) + v.2 * (z.re : ℝ)) =
          (u.1 - v.1) * (z.im : ℝ) + (u.2 - v.2) * (z.re : ℝ) := by ring
      have hz_le : Real.sqrt (z.norm : ℝ) ≤ 2 * Real.sqrt (D₀ : ℝ) := by
        have h1 : (z.norm : ℝ) ≤ 4 * (D₀ : ℝ) := by
          have : (z.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hz_hi
          linarith
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
      have hre : |(z.re : ℝ)| ≤ 2 * Real.sqrt (D₀ : ℝ) := by
        have h1 : (z.re : ℝ) ^ 2 ≤ (z.norm : ℝ) := by rw [gnorm_eq]; push_cast; linarith [sq_nonneg (z.im : ℝ)]
        have h2 : |(z.re : ℝ)| ≤ Real.sqrt (z.norm : ℝ) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        exact h2.trans hz_le
      have him : |(z.im : ℝ)| ≤ 2 * Real.sqrt (D₀ : ℝ) := by
        have h1 : (z.im : ℝ) ^ 2 ≤ (z.norm : ℝ) := by rw [gnorm_eq]; push_cast; linarith [sq_nonneg (z.re : ℝ)]
        have h2 : |(z.im : ℝ)| ≤ Real.sqrt (z.norm : ℝ) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        exact h2.trans hz_le
      refine hmax.trans ?_
      rw [hlin]
      calc |(u.1 - v.1) * (z.im : ℝ) + (u.2 - v.2) * (z.re : ℝ)|
          ≤ |(u.1 - v.1) * (z.im : ℝ)| + |(u.2 - v.2) * (z.re : ℝ)| := abs_add_le _ _
        _ = |u.1 - v.1| * |(z.im : ℝ)| + |u.2 - v.2| * |(z.re : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ |u.1 - v.1| * (2 * Real.sqrt (D₀ : ℝ)) + |u.2 - v.2| * (2 * Real.sqrt (D₀ : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left him (abs_nonneg (u.1 - v.1))
            have h2 := mul_le_mul_of_nonneg_left hre (abs_nonneg (u.2 - v.2))
            linarith
        _ = 2 * Real.sqrt (D₀ : ℝ) * d_uv := by dsimp only [d_uv]; ring
    have hid : 1 / Real.sqrt A - 1 / Real.sqrt B =
        (B - A) / (Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B)) := by
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have hsum : Real.sqrt A + Real.sqrt B ≠ 0 := by positivity
      field_simp [hsA, hsB, hsum]
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
      calc (Real.sqrt B - Real.sqrt A) * (Real.sqrt A + Real.sqrt B)
          = Real.sqrt B ^ 2 - Real.sqrt A ^ 2 := by ring
        _ = B - A := by rw [hsqA, hsqB]
    rw [hid, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B))]
    have hden_ge : 2 * m * Real.sqrt m ≤ Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B) := by
      have h1 : Real.sqrt m ≤ Real.sqrt A := Real.sqrt_le_sqrt hA_ge
      have h2 : Real.sqrt m ≤ Real.sqrt B := Real.sqrt_le_sqrt hB_ge
      have h3 : m ≤ Real.sqrt A * Real.sqrt B := by
        calc m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm_pos.le).symm
          _ ≤ Real.sqrt A * Real.sqrt B := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h4 : 2 * Real.sqrt m ≤ Real.sqrt A + Real.sqrt B := by linarith
      calc 2 * m * Real.sqrt m = m * (2 * Real.sqrt m) := by ring
        _ ≤ (Real.sqrt A * Real.sqrt B) * (Real.sqrt A + Real.sqrt B) :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
    have hm_sq : Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 4 ≤ Real.sqrt m := by
      have h1 : (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 16 ≤ m := by
        dsimp only [m]
        have hpos : 0 ≤ δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ) := by positivity
        linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div (by positivity), show Real.sqrt 16 = 4 by norm_num] at h2
    have hden_ge2 : (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 16 ≤ 2 * m * Real.sqrt m := by
      have h2m : 2 * m = (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 4 := by dsimp only [m]; ring
      rw [h2m]
      calc _ = ((δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 4) *
              (Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm_sq (by positivity)
    calc |A - B| / (Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B))
        ≤ (2 * Real.sqrt (D₀ : ℝ) * d_uv) /
            ((δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) *
              Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) / 16) :=
          div_le_div₀ (by positivity) hdiff_AB (by positivity) (hden_ge2.trans hden_ge)
      _ = (32 * Real.sqrt (D₀ : ℝ) /
            ((δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) *
              Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)))) * d_uv := by ring
      _ ≤ (64 * Real.sqrt (D₀ : ℝ) /
            ((δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) *
              Real.sqrt (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)))) * d_uv := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (D₀ : ℝ)]) (by positivity)) hd_nn
  have hpos1u : 0 ≤ ims z₁ u := le_trans (by positivity) (hims_ge z₁ hz₁_lo u)
  have hpos1v : 0 ≤ ims z₁ v := le_trans (by positivity) (hims_ge z₁ hz₁_lo v)
  have hfac : ∀ w : ℝ × ℝ, 0 ≤ ims z₁ w →
      1 / Real.sqrt (ims z₁ w * ims z₂ w) = (1 / Real.sqrt (ims z₁ w)) * (1 / Real.sqrt (ims z₂ w)) := by
    intro w hw; rw [Real.sqrt_mul hw]; ring
  rw [hfac u hpos1u, hfac v hpos1v]
  set a1 := 1 / Real.sqrt (ims z₁ u); set b1 := 1 / Real.sqrt (ims z₁ v)
  set a2 := 1 / Real.sqrt (ims z₂ u); set b2 := 1 / Real.sqrt (ims z₂ v)
  have hsp : a1 * a2 - b1 * b2 = (a1 - b1) * a2 + b1 * (a2 - b2) := by ring
  rw [hsp]
  set S := δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)
  have hS_pos : 0 < S := by positivity
  have hsqS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_pos.le
  have h1 : |(a1 - b1) * a2| ≤ (256 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a2)]
    have hm := mul_le_mul (hims_inv_diff z₁ hz₁_lo hz₁_hi) (hims_inv_le z₂ hz₂_lo u) (by positivity) (by positivity)
    have hrew : (64 * Real.sqrt (D₀ : ℝ) / (S * Real.sqrt S)) * d_uv * (4 / Real.sqrt S) =
        (256 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv := by
      have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
      have hsq2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
      field_simp [hS_pos.ne', hne]; rw [hsq2]; ring
    linarith
  have h2 : |b1 * (a2 - b2)| ≤ (256 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b1)]
    have hm := mul_le_mul (hims_inv_le z₁ hz₁_lo v) (hims_inv_diff z₂ hz₂_lo hz₂_hi) (abs_nonneg _) (by positivity)
    have hrew : (4 / Real.sqrt S) * ((64 * Real.sqrt (D₀ : ℝ) / (S * Real.sqrt S)) * d_uv) =
        (256 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv := by
      have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
      have hsq2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
      field_simp [hS_pos.ne', hne]; rw [hsq2]; ring
    linarith
  have hS2 : 512 * Real.sqrt (D₀ : ℝ) / S ^ 2 = 512 / (δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by
    dsimp only [S]
    have hsqM : Real.sqrt (M₀ : ℝ) ^ 2 = (M₀ : ℝ) := Real.sq_sqrt hM₀p.le
    have hsqD : Real.sqrt (D₀ : ℝ) ^ 2 = (D₀ : ℝ) := Real.sq_sqrt hD₀p.le
    have hneD : Real.sqrt (D₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₀p).ne'
    have hneM : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
    have hS2_eq : (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) ^ 2 = δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ) := by
      calc (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) ^ 2
          = δ_ang ^ 2 * (Real.sqrt (M₀ : ℝ) ^ 2) * (Real.sqrt (D₀ : ℝ) ^ 2) := by ring
        _ = δ_ang ^ 2 * (M₀ : ℝ) * (D₀ : ℝ) := by rw [hsqM, hsqD]
    rw [hS2_eq]
    field_simp [hδ.ne', hM₀p.ne', hD₀p.ne', hneD]
    rw [hsqD]
  calc |(a1 - b1) * a2 + b1 * (a2 - b2)|
      ≤ |(a1 - b1) * a2| + |b1 * (a2 - b2)| := abs_add_le _ _
    _ ≤ (512 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv := by
        linarith [show (256 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv + (256 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv =
          (512 * Real.sqrt (D₀ : ℝ) / S ^ 2) * d_uv by ring]
    _ = (512 / (δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by rw [hS2]

/-- Global Lipschitz bound on `smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂`:
`|smoothKernel p - smoothKernel q| ≤ (4000 / (η * δ_ang^2 * M₀ * √D₀)) * (|p.1 - q.1| + |p.2 - q.2|)`. -/
theorem smoothKernel_lipschitz (isHi : Bool) {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ D₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hD₀ : 1 ≤ D₀) (_hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    {z₁ z₂ : GaussianInt}
    (hz₁_lo : (D₀ : ℤ) ≤ z₁.norm) (hz₁_hi : z₁.norm ≤ (D₁ : ℤ))
    (hz₂_lo : (D₀ : ℤ) ≤ z₂.norm) (hz₂_hi : z₂.norm ≤ (D₁ : ℤ))
    (p q : ℝ × ℝ) :
    |smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ p - smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ q| ≤
      (4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * (|p.1 - q.1| + |p.2 - q.2|) := by
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hD₀p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hM₀₁R : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
  have hM₁2R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
  set L_tot : ℝ := 4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))
  have hL_nn : 0 ≤ L_tot := by positivity
  by_cases hboth : 2 * (M₁ : ℝ) < p.1 ^ 2 + p.2 ^ 2 ∧ 2 * (M₁ : ℝ) < q.1 ^ 2 + q.2 ^ 2
  · rw [smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hboth.1,
        smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hboth.2, sub_self, abs_zero]
    positivity
  have hsym : ∀ u v : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M₁ : ℝ) →
      |smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ u - smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ v| ≤
        L_tot * (|u.1 - v.1| + |u.2 - v.2|) := by
    intro u v hu_in
    by_cases hfar : Real.sqrt (M₀ : ℝ) ≤ |u.1 - v.1| + |u.2 - v.2|
    · have hFu := smoothKernel_le (isHi := isHi) (η := η) (M₀ := M₀) (M₁ := M₁) (D₀ := D₀) hδ (by omega) hD₀ hz₁_lo hz₂_lo u
      have hFv := smoothKernel_le (isHi := isHi) (η := η) (M₀ := M₀) (M₁ := M₁) (D₀ := D₀) hδ (by omega) hD₀ hz₁_lo hz₂_lo v
      have hFu0 := smoothKernel_nonneg isHi η δ_ang M₀ M₁ z₁ z₂ u
      have hFv0 := smoothKernel_nonneg isHi η δ_ang M₀ M₁ z₁ z₂ v
      have hdiff : |smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ u - smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ v| ≤
          8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hle_L : 8 / (δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) ≤ L_tot * Real.sqrt (M₀ : ℝ) := by
        dsimp only [L_tot]
        have hsq : Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) = Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ) :=
          Real.sqrt_mul hM₀p.le _
        rw [hsq]
        have hηδ : η * δ_ang ≤ 1 := by nlinarith
        have hMsq : Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) := Real.mul_self_sqrt hM₀p.le
        rw [div_le_iff₀ (by positivity)]
        have hrew : 4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) * Real.sqrt (M₀ : ℝ) *
            (δ_ang * (Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) = 4000 / (η * δ_ang) := by
          have h1 : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
          have h2 : Real.sqrt (D₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₀p).ne'
          field_simp [hη.ne', hδ.ne', hM₀p.ne', h1, h2]
          rw [Real.sq_sqrt hM₀p.le]
        rw [hrew, le_div_iff₀ (by positivity)]
        linarith
      exact hdiff.trans (hle_L.trans (mul_le_mul_of_nonneg_left hfar hL_nn))
    · push Not at hfar
      have hu1_le : |u.1| ≤ 2 * Real.sqrt (M₀ : ℝ) := by
        have h1 : u.1 ^ 2 ≤ 4 * (M₀ : ℝ) := by linarith [sq_nonneg u.2]
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
      have hu2_le : |u.2| ≤ 2 * Real.sqrt (M₀ : ℝ) := by
        have h1 : u.2 ^ 2 ≤ 4 * (M₀ : ℝ) := by linarith [sq_nonneg u.1]
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
      have hv1_le : |v.1| ≤ 3 * Real.sqrt (M₀ : ℝ) := by
        have h1 : |v.1| ≤ |u.1| + |u.1 - v.1| := by
          have := abs_sub_abs_le_abs_sub v.1 u.1; rw [abs_sub_comm] at this; linarith
        linarith [abs_nonneg (u.2 - v.2)]
      have hv2_le : |v.2| ≤ 3 * Real.sqrt (M₀ : ℝ) := by
        have h1 : |v.2| ≤ |u.2| + |u.2 - v.2| := by
          have := abs_sub_abs_le_abs_sub v.2 u.2; rw [abs_sub_comm] at this; linarith
        linarith [abs_nonneg (u.1 - v.1)]
      set d_uv : ℝ := |u.1 - v.1| + |u.2 - v.2|
      have hd_nn : 0 ≤ d_uv := by positivity
      have hsq_diff : |(u.1 ^ 2 + u.2 ^ 2) - (v.1 ^ 2 + v.2 ^ 2)| ≤ 5 * Real.sqrt (M₀ : ℝ) * d_uv := by
        have h1 : (u.1 ^ 2 + u.2 ^ 2) - (v.1 ^ 2 + v.2 ^ 2) =
            (u.1 + v.1) * (u.1 - v.1) + (u.2 + v.2) * (u.2 - v.2) := by ring
        rw [h1]
        have hs1 : |u.1 + v.1| ≤ 5 * Real.sqrt (M₀ : ℝ) := (abs_add_le u.1 v.1).trans (by linarith)
        have hs2 : |u.2 + v.2| ≤ 5 * Real.sqrt (M₀ : ℝ) := (abs_add_le u.2 v.2).trans (by linarith)
        calc |(u.1 + v.1) * (u.1 - v.1) + (u.2 + v.2) * (u.2 - v.2)|
            ≤ |(u.1 + v.1) * (u.1 - v.1)| + |(u.2 + v.2) * (u.2 - v.2)| := abs_add_le _ _
          _ = |u.1 + v.1| * |u.1 - v.1| + |u.2 + v.2| * |u.2 - v.2| := by rw [abs_mul, abs_mul]
          _ ≤ 5 * Real.sqrt (M₀ : ℝ) * |u.1 - v.1| + 5 * Real.sqrt (M₀ : ℝ) * |u.2 - v.2| := by
              have ha := mul_le_mul_of_nonneg_right hs1 (abs_nonneg (u.1 - v.1))
              have hb := mul_le_mul_of_nonneg_right hs2 (abs_nonneg (u.2 - v.2))
              linarith
          _ = 5 * Real.sqrt (M₀ : ℝ) * d_uv := by dsimp only [d_uv]; ring
      have hrad_diff : |radBump (M₀ : ℝ) (M₁ : ℝ) (u.1 ^ 2 + u.2 ^ 2) -
          radBump (M₀ : ℝ) (M₁ : ℝ) (v.1 ^ 2 + v.2 ^ 2)| ≤ (30 / Real.sqrt (M₀ : ℝ)) * d_uv := by
        have h1 := radBump_lipschitz hM₀p hM₀₁R (u.1 ^ 2 + u.2 ^ 2) (v.1 ^ 2 + v.2 ^ 2)
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hsq_diff (by positivity))
        have hrew : 6 / (M₀ : ℝ) * (5 * Real.sqrt (M₀ : ℝ) * d_uv) = (30 / Real.sqrt (M₀ : ℝ)) * d_uv := by
          have hne : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
          field_simp [hM₀p.ne', hne]
          rw [Real.sq_sqrt hM₀p.le]; ring
        linarith
      let rs : ℝ × ℝ → ℝ := fun w => Real.sqrt (max ((M₀ : ℝ) / 4) (w.1 ^ 2 + w.2 ^ 2))
      have hrs_ge : ∀ w : ℝ × ℝ, Real.sqrt (M₀ : ℝ) / 2 ≤ rs w := fun w => by
        dsimp only [rs]
        calc Real.sqrt (M₀ : ℝ) / 2 = Real.sqrt ((M₀ : ℝ) / 4) := by rw [Real.sqrt_div hM₀p.le]; norm_num
          _ ≤ Real.sqrt (max ((M₀ : ℝ) / 4) (w.1 ^ 2 + w.2 ^ 2)) := Real.sqrt_le_sqrt (le_max_left _ _)
      have hrs_diff : |rs u - rs v| ≤ 5 * d_uv := by
        have hprod : |rs u - rs v| * (rs u + rs v) = |rs u ^ 2 - rs v ^ 2| := by
          have hnn : 0 ≤ rs u + rs v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [← abs_of_nonneg hnn, ← abs_mul]; congr 1; ring
        have hsq_u : rs u ^ 2 = max ((M₀ : ℝ) / 4) (u.1 ^ 2 + u.2 ^ 2) :=
          Real.sq_sqrt (le_trans (by positivity) (le_max_left _ _))
        have hsq_v : rs v ^ 2 = max ((M₀ : ℝ) / 4) (v.1 ^ 2 + v.2 ^ 2) :=
          Real.sq_sqrt (le_trans (by positivity) (le_max_left _ _))
        have hmax_diff : |max ((M₀ : ℝ) / 4) (u.1 ^ 2 + u.2 ^ 2) - max ((M₀ : ℝ) / 4) (v.1 ^ 2 + v.2 ^ 2)| ≤
            |(u.1 ^ 2 + u.2 ^ 2) - (v.1 ^ 2 + v.2 ^ 2)| := abs_max_sub_max_le _ _ _
        have hsum_ge : Real.sqrt (M₀ : ℝ) ≤ rs u + rs v := by linarith [hrs_ge u, hrs_ge v]
        have h1 : |rs u - rs v| * Real.sqrt (M₀ : ℝ) ≤ 5 * Real.sqrt (M₀ : ℝ) * d_uv := by
          calc |rs u - rs v| * Real.sqrt (M₀ : ℝ)
              ≤ |rs u - rs v| * (rs u + rs v) := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
            _ = |max ((M₀ : ℝ) / 4) (u.1 ^ 2 + u.2 ^ 2) - max ((M₀ : ℝ) / 4) (v.1 ^ 2 + v.2 ^ 2)| := by
                rw [hprod, hsq_u, hsq_v]
            _ ≤ |(u.1 ^ 2 + u.2 ^ 2) - (v.1 ^ 2 + v.2 ^ 2)| := hmax_diff
            _ ≤ 5 * Real.sqrt (M₀ : ℝ) * d_uv := hsq_diff
        exact le_of_mul_le_mul_right (h1.trans_eq (by ring)) (Real.sqrt_pos.mpr hM₀p)
      have hang1 := smoothKernel_ang_lip isHi hη (δ_ang := δ_ang) hM₀ hD₀ hrs_diff hz₁_lo
      have hang2 := smoothKernel_ang_lip isHi hη (δ_ang := δ_ang) hM₀ hD₀ hrs_diff hz₂_lo
      have hden_prod_diff := smoothKernel_den_lip hδ hM₀ hD₀ hD₁2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi u v
      let ims : GaussianInt → ℝ × ℝ → ℝ := fun z w =>
        max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ))
            (w.1 * (z.im : ℝ) + w.2 * (z.re : ℝ))
      have hims_ge : ∀ z : GaussianInt, (D₀ : ℤ) ≤ z.norm → ∀ w : ℝ × ℝ,
          (δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ) ≤ ims z w := fun z hz w => by
        dsimp only [ims]
        have h1 : Real.sqrt ((M₀ : ℝ) / 4) = Real.sqrt (M₀ : ℝ) / 2 := by
          rw [Real.sqrt_div hM₀p.le]; norm_num
        have h2 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hz)
        calc (δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)
            = (δ_ang / 4) * (Real.sqrt (M₀ : ℝ) / 2) * Real.sqrt (D₀ : ℝ) := by ring
          _ ≤ (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z.norm : ℝ) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ _ := le_max_left _ _
      set Ru := radBump (M₀ : ℝ) (M₁ : ℝ) (u.1 ^ 2 + u.2 ^ 2)
      set Rv := radBump (M₀ : ℝ) (M₁ : ℝ) (v.1 ^ 2 + v.2 ^ 2)
      set A1u := angBumpCS isHi η δ_ang ((u.1 * (z₁.re : ℝ) - u.2 * (z₁.im : ℝ)) / (rs u * Real.sqrt (z₁.norm : ℝ)))
                                        ((u.1 * (z₁.im : ℝ) + u.2 * (z₁.re : ℝ)) / (rs u * Real.sqrt (z₁.norm : ℝ)))
      set A1v := angBumpCS isHi η δ_ang ((v.1 * (z₁.re : ℝ) - v.2 * (z₁.im : ℝ)) / (rs v * Real.sqrt (z₁.norm : ℝ)))
                                        ((v.1 * (z₁.im : ℝ) + v.2 * (z₁.re : ℝ)) / (rs v * Real.sqrt (z₁.norm : ℝ)))
      set A2u := angBumpCS isHi η δ_ang ((u.1 * (z₂.re : ℝ) - u.2 * (z₂.im : ℝ)) / (rs u * Real.sqrt (z₂.norm : ℝ)))
                                        ((u.1 * (z₂.im : ℝ) + u.2 * (z₂.re : ℝ)) / (rs u * Real.sqrt (z₂.norm : ℝ)))
      set A2v := angBumpCS isHi η δ_ang ((v.1 * (z₂.re : ℝ) - v.2 * (z₂.im : ℝ)) / (rs v * Real.sqrt (z₂.norm : ℝ)))
                                        ((v.1 * (z₂.im : ℝ) + v.2 * (z₂.re : ℝ)) / (rs v * Real.sqrt (z₂.norm : ℝ)))
      set Du := 1 / Real.sqrt (ims z₁ u * ims z₂ u)
      set Dv := 1 / Real.sqrt (ims z₁ v * ims z₂ v)
      have hFu_eq : smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ u = Ru * A1u * A2u * Du := by
        unfold smoothKernel; dsimp only [Ru, A1u, A2u, Du, rs, ims]; ring
      have hFv_eq : smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ v = Rv * A1v * A2v * Dv := by
        unfold smoothKernel; dsimp only [Rv, A1v, A2v, Dv, rs, ims]; ring
      rw [hFu_eq, hFv_eq]
      have htel : Ru * A1u * A2u * Du - Rv * A1v * A2v * Dv =
          (Ru - Rv) * A1u * A2u * Du + Rv * (A1u - A1v) * A2u * Du +
          Rv * A1v * (A2u - A2v) * Du + Rv * A1v * A2v * (Du - Dv) := by ring
      rw [htel]
      have hDu_le : Du ≤ 8 / (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by
        dsimp only [Du]
        have h1 := hims_ge z₁ hz₁_lo u
        have h2 := hims_ge z₂ hz₂_lo u
        have hprod : ((δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) ^ 2 ≤ ims z₁ u * ims z₂ u := by
          rw [sq]; exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
        have hsq : (δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (ims z₁ u * ims z₂ u) := by
          have := Real.sqrt_le_sqrt hprod
          rwa [Real.sqrt_sq (by positivity)] at this
        calc 1 / Real.sqrt (ims z₁ u * ims z₂ u)
            ≤ 1 / ((δ_ang / 8) * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
          _ = 8 / (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by ring
      have hA1u_le : |A1u| ≤ 1 := abs_le.mpr ⟨by linarith [angBumpCS_nonneg isHi η δ_ang ((u.1 * (z₁.re : ℝ) - u.2 * (z₁.im : ℝ)) / (rs u * Real.sqrt (z₁.norm : ℝ))) ((u.1 * (z₁.im : ℝ) + u.2 * (z₁.re : ℝ)) / (rs u * Real.sqrt (z₁.norm : ℝ)))], angBumpCS_le_one _ _ _ _ _⟩
      have hA2u_le : |A2u| ≤ 1 := abs_le.mpr ⟨by linarith [angBumpCS_nonneg isHi η δ_ang ((u.1 * (z₂.re : ℝ) - u.2 * (z₂.im : ℝ)) / (rs u * Real.sqrt (z₂.norm : ℝ))) ((u.1 * (z₂.im : ℝ) + u.2 * (z₂.re : ℝ)) / (rs u * Real.sqrt (z₂.norm : ℝ)))], angBumpCS_le_one _ _ _ _ _⟩
      have hA1v_le : |A1v| ≤ 1 := abs_le.mpr ⟨by linarith [angBumpCS_nonneg isHi η δ_ang ((v.1 * (z₁.re : ℝ) - v.2 * (z₁.im : ℝ)) / (rs v * Real.sqrt (z₁.norm : ℝ))) ((v.1 * (z₁.im : ℝ) + v.2 * (z₁.re : ℝ)) / (rs v * Real.sqrt (z₁.norm : ℝ)))], angBumpCS_le_one _ _ _ _ _⟩
      have hA2v_le : |A2v| ≤ 1 := abs_le.mpr ⟨by linarith [angBumpCS_nonneg isHi η δ_ang ((v.1 * (z₂.re : ℝ) - v.2 * (z₂.im : ℝ)) / (rs v * Real.sqrt (z₂.norm : ℝ))) ((v.1 * (z₂.im : ℝ) + v.2 * (z₂.re : ℝ)) / (rs v * Real.sqrt (z₂.norm : ℝ)))], angBumpCS_le_one _ _ _ _ _⟩
      have hRv_le : |Rv| ≤ 1 := abs_le.mpr ⟨by linarith [radBump_nonneg (M₀ : ℝ) (M₁ : ℝ) (v.1 ^ 2 + v.2 ^ 2)], radBump_le_one _ _ _⟩
      have hDu_abs : |Du| ≤ 8 / (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ Du)]; exact hDu_le
      have hη_le1 : η ≤ 1 := by linarith
      have hδ_le1 : δ_ang ≤ 1 := by linarith
      have hM_sq : Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) := Real.mul_self_sqrt hM₀p.le
      have hT1 : |(Ru - Rv) * A1u * A2u * Du| ≤ (240 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |Ru - Rv| * |A1u| * |A2u| * |Du|
            ≤ ((30 / Real.sqrt (M₀ : ℝ)) * d_uv) * 1 * 1 * (8 / (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hrad_diff hA1u_le (abs_nonneg _) (by positivity))
                hA2u_le (abs_nonneg _) (by positivity)) hDu_abs (abs_nonneg _) (by positivity)
          _ = (240 / (δ_ang * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              have hne : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
              have hneD : Real.sqrt (D₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₀p).ne'
              field_simp [hδ.ne', hM₀p.ne', hne, hneD]
              rw [Real.sq_sqrt hM₀p.le]; ring
          _ ≤ (240 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hd_nn
              have hηδ : η * δ_ang ≤ 1 := (mul_le_mul hη_le1 hδ_le1 hδ.le zero_le_one).trans_eq (mul_one _)
              have hle : η * δ_ang ^ 2 ≤ δ_ang := by
                calc η * δ_ang ^ 2 = (η * δ_ang) * δ_ang := by ring
                  _ ≤ 1 * δ_ang := mul_le_mul_of_nonneg_right hηδ hδ.le
                  _ = δ_ang := one_mul _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM₀p.le) (Real.sqrt_nonneg _)
      have hT2 : |Rv * (A1u - A1v) * A2u * Du| ≤ (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |Rv| * |A1u - A1v| * |A2u| * |Du|
            ≤ 1 * ((88 / (η * Real.sqrt (M₀ : ℝ))) * d_uv) * 1 * (8 / (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hRv_le hang1 (abs_nonneg _) zero_le_one)
                hA2u_le (abs_nonneg _) (by positivity)) hDu_abs (abs_nonneg _) (by positivity)
          _ = (704 / (η * δ_ang * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              have hne : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
              have hneD : Real.sqrt (D₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₀p).ne'
              field_simp [hη.ne', hδ.ne', hM₀p.ne', hne, hneD]
              rw [Real.sq_sqrt hM₀p.le]; ring
          _ ≤ (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hd_nn
              have hle : η * δ_ang ^ 2 ≤ η * δ_ang := by
                calc η * δ_ang ^ 2 = (η * δ_ang) * δ_ang := by ring
                  _ ≤ (η * δ_ang) * 1 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity)
                  _ = η * δ_ang := mul_one _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM₀p.le) (Real.sqrt_nonneg _)
      have hT3 : |Rv * A1v * (A2u - A2v) * Du| ≤ (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |Rv| * |A1v| * |A2u - A2v| * |Du|
            ≤ 1 * 1 * ((88 / (η * Real.sqrt (M₀ : ℝ))) * d_uv) * (8 / (δ_ang * Real.sqrt (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hRv_le hA1v_le (abs_nonneg _) zero_le_one)
                hang2 (abs_nonneg _) (by positivity)) hDu_abs (abs_nonneg _) (by positivity)
          _ = (704 / (η * δ_ang * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              have hne : Real.sqrt (M₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₀p).ne'
              have hneD : Real.sqrt (D₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD₀p).ne'
              field_simp [hη.ne', hδ.ne', hM₀p.ne', hne, hneD]
              rw [Real.sq_sqrt hM₀p.le]; ring
          _ ≤ (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hd_nn
              have hle : η * δ_ang ^ 2 ≤ η * δ_ang := by
                calc η * δ_ang ^ 2 = (η * δ_ang) * δ_ang := by ring
                  _ ≤ (η * δ_ang) * 1 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity)
                  _ = η * δ_ang := mul_one _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM₀p.le) (Real.sqrt_nonneg _)
      have hT4 : |Rv * A1v * A2v * (Du - Dv)| ≤ (512 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
        rw [abs_mul, abs_mul, abs_mul]
        calc |Rv| * |A1v| * |A2v| * |Du - Dv|
            ≤ 1 * 1 * 1 * ((512 / (δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hRv_le hA1v_le (abs_nonneg _) zero_le_one)
                hA2v_le (abs_nonneg _) (by positivity)) hden_prod_diff (abs_nonneg _) (by positivity)
          _ = (512 / (δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by ring
          _ ≤ (512 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) hd_nn
              have hle : η * δ_ang ^ 2 ≤ δ_ang ^ 2 :=
                (mul_le_mul_of_nonneg_right hη_le1 (sq_nonneg δ_ang)).trans_eq (one_mul _)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM₀p.le) (Real.sqrt_nonneg _)
      have hsum4 : |(Ru - Rv) * A1u * A2u * Du + Rv * (A1u - A1v) * A2u * Du +
          Rv * A1v * (A2u - A2v) * Du + Rv * A1v * A2v * (Du - Dv)| ≤
          |(Ru - Rv) * A1u * A2u * Du| + |Rv * (A1u - A1v) * A2u * Du| +
          |Rv * A1v * (A2u - A2v) * Du| + |Rv * A1v * A2v * (Du - Dv)| := by
        have h1 := abs_add_le ((Ru - Rv) * A1u * A2u * Du + Rv * (A1u - A1v) * A2u * Du + Rv * A1v * (A2u - A2v) * Du)
          (Rv * A1v * A2v * (Du - Dv))
        have h2 := abs_add_le ((Ru - Rv) * A1u * A2u * Du + Rv * (A1u - A1v) * A2u * Du)
          (Rv * A1v * (A2u - A2v) * Du)
        have h3 := abs_add_le ((Ru - Rv) * A1u * A2u * Du) (Rv * (A1u - A1v) * A2u * Du)
        linarith
      have h2160 : (240 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv +
          (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv +
          (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv +
          (512 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv ≤ L_tot * d_uv := by
        dsimp only [L_tot]
        have hpos : 0 ≤ d_uv / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by positivity
        have : (240 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv +
            (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv +
            (704 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv +
            (512 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) * d_uv =
            2160 * (d_uv / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) := by ring
        have hL : 4000 / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ)) * d_uv =
            4000 * (d_uv / (η * δ_ang ^ 2 * (M₀ : ℝ) * Real.sqrt (D₀ : ℝ))) := by ring
        linarith
      exact hsum4.trans (by linarith)
  by_cases hp_in : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * (M₁ : ℝ)
  · exact hsym p q hp_in
  · have hq_in : q.1 ^ 2 + q.2 ^ 2 ≤ 2 * (M₁ : ℝ) := by
      by_contra hq_gt; exact hboth ⟨lt_of_not_ge hp_in, lt_of_not_ge hq_gt⟩
    rw [abs_sub_comm]
    have h1 := hsym q p hq_in
    rwa [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2] at h1

/-- Smooth polar angular weight `angBumpCS isHi η δ_ang (cos θ) (sin θ) / √(max (δ_ang / 2) (sin θ))`. -/
noncomputable def smoothAngWeight (isHi : Bool) (η δ_ang θ : ℝ) : ℝ :=
  (if isHi then angBumpHi η δ_ang θ else angBumpLo η δ_ang θ) /
    Real.sqrt (max (δ_ang / 2) (Real.sin θ))

lemma smoothAngWeight_periodic (isHi : Bool) (η δ_ang : ℝ) :
    Function.Periodic (smoothAngWeight isHi η δ_ang) (2 * Real.pi) := by
  intro θ
  unfold smoothAngWeight
  rw [Real.sin_add_two_pi]
  cases isHi
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [angBumpLo_periodic]
  · simp only [↓reduceIte]; rw [angBumpHi_periodic]

lemma smoothAngWeight_continuous (isHi : Bool) {η δ_ang : ℝ} (_hη : 0 < η) (hδ : 0 < δ_ang) :
    Continuous (smoothAngWeight isHi η δ_ang) := by
  unfold smoothAngWeight
  have hnum : Continuous (fun θ => if isHi then angBumpHi η δ_ang θ else angBumpLo η δ_ang θ) := by
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold angBumpLo
      exact (smoothStep_continuous.comp (Real.continuous_cos.div_const _)).mul
        (smoothStep_continuous.comp ((Real.continuous_sin.sub continuous_const).div_const _))
    · simp only [↓reduceIte]
      unfold angBumpHi
      exact (smoothStep_continuous.comp ((Real.continuous_cos.add continuous_const).div_const _)).mul
        (smoothStep_continuous.comp ((Real.continuous_sin.sub continuous_const).div_const _))
  exact hnum.div (Real.continuous_sqrt.comp (continuous_const.max Real.continuous_sin))
    (fun θ => (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))).ne')

/-- Exact 2D-to-polar integral identity for `smoothKernel`:
`∫ x in (-R)..R, ∫ y in (-R)..R, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (x, y) =
 radIntegral M₀ M₁ * (∫ φ in 0..(2π), smoothAngWeight(φ + arg z₁) * smoothAngWeight(φ + arg z₂)) / √(|z₁| * |z₂|)`. -/
theorem integral_smoothKernel_eq_polar (isHi : Bool) {η δ_ang R : ℝ}
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    (hR : Real.sqrt (2 * (M₁ : ℝ)) ≤ R)
    {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    (∫ x in (-R)..R, ∫ y in (-R)..R, smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂ (x, y)) =
      radIntegral M₀ M₁ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₁)) *
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₂))) /
        Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
  set F := smoothKernel isHi η δ_ang M₀ M₁ z₁ z₂
  have hM₀p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hR
  have hF_cont : Continuous F := smoothKernel_continuous isHi hη hδ (by omega) hM₀₁ hz₁ hz₂
  have hF_supp : ∀ p : ℝ × ℝ, 2 * (M₁ : ℝ) < p.1 ^ 2 + p.2 ^ 2 → F p = 0 :=
    fun p hp => smoothKernel_eq_zero_of_norm_gt (by omega) hM₀₁ z₁ z₂ hp
  have hF_int : MeasureTheory.Integrable F (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine hF_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) (fun p hp => ?_))
    by_contra hnot
    have hgt : R < |p.1| ∨ R < |p.2| := by
      by_contra hle; push Not at hle; exact hnot ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
    have hnorm : 2 * (M₁ : ℝ) < p.1 ^ 2 + p.2 ^ 2 := by
      have hR2 : 2 * (M₁ : ℝ) ≤ R ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ))]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
      rcases hgt with h1 | h2
      · have : R ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; exact pow_lt_pow_left₀ h1 hR_pos.le (by norm_num)
        nlinarith [sq_nonneg p.2]
      · have : R ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; exact pow_lt_pow_left₀ h2 hR_pos.le (by norm_num)
        nlinarith [sq_nonneg p.1]
    exact hp (hF_supp p hnorm)
  -- Step 1: Extend box integral `[-R, R] × [-R, R]` to `∫ p : ℝ × ℝ, F p`
  have hbox_eq : (∫ x in (-R)..R, ∫ y in (-R)..R, F (x, y)) = ∫ p : ℝ × ℝ, F p := by
    have hinner : ∀ x : ℝ, (∫ y in (-R)..R, F (x, y)) = ∫ y : ℝ, F (x, y) := fun x => by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hgt : R < |y| := by by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
        have hR2 : 2 * (M₁ : ℝ) ≤ R ^ 2 := by
          rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ))]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
        have : R ^ 2 < y ^ 2 := by rw [← sq_abs y]; exact pow_lt_pow_left₀ hgt hR_pos.le (by norm_num)
        exact hF_supp (x, y) (by nlinarith [sq_nonneg x]))
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have houter : (∫ x in Set.Icc (-R) R, ∫ y : ℝ, F (x, y)) = ∫ x : ℝ, ∫ y : ℝ, F (x, y) :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hgt : R < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
        have hR2 : 2 * (M₁ : ℝ) ≤ R ^ 2 := by
          rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (M₁ : ℝ))]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
        have : R ^ 2 < x ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hgt hR_pos.le (by norm_num)
        exact MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun y =>
          hF_supp (x, y) (by nlinarith [sq_nonneg y]))))
    rw [houter, MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integral_prod F hF_int]
  -- Step 2: Apply `integral_comp_polarCoord_symm`
  rw [hbox_eq, ← integral_comp_polarCoord_symm F, polarCoord_target]
  -- Pointwise polar simplification on `r > 0`!
  set θ₁ := Complex.arg (gToComplex z₁)
  set θ₂ := Complex.arg (gToComplex z₂)
  have hpolar_pt : ∀ (r φ : ℝ), 0 < r →
      r * F (r * Real.cos φ, r * Real.sin φ) =
        radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2) *
          (smoothAngWeight isHi η δ_ang (φ + θ₁) * smoothAngWeight isHi η δ_ang (φ + θ₂)) /
          Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
    intro r φ hr
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq φ
      linear_combination r ^ 2 * h1
    by_cases hr2 : r ^ 2 ≤ (M₀ : ℝ) / 2
    · have hrb0 : radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2) = 0 := radBump_eq_zero_of_le hr2
      dsimp only [F]; unfold smoothKernel; rw [hsq, hrb0]; simp
    · push Not at hr2
      have hrsafe : Real.sqrt (max ((M₀ : ℝ) / 4) ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2)) = r := by
        rw [hsq, max_eq_right (by linarith), Real.sqrt_sq hr.le]
      have hrot : ∀ z : GaussianInt, 0 < z.norm →
          let θ := Complex.arg (gToComplex z)
          let nz := Real.sqrt (z.norm : ℝ)
          ((r * Real.cos φ) * (z.re : ℝ) - (r * Real.sin φ) * (z.im : ℝ)) / (r * nz) = Real.cos (φ + θ) ∧
          ((r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ)) / (r * nz) = Real.sin (φ + θ) ∧
          ((r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ)) = r * nz * Real.sin (φ + θ) := by
        intro z hz θ nz
        have hnz_pos : 0 < nz := Real.sqrt_pos.mpr (by exact_mod_cast hz)
        have hne : gToComplex z ≠ 0 := by
          intro h0
          have hre0 : (z.re : ℝ) = 0 := congrArg Complex.re h0
          have him0 : (z.im : ℝ) = 0 := congrArg Complex.im h0
          have hzn0 : (z.norm : ℝ) = 0 := by rw [gnorm_eq]; push_cast; rw [hre0, him0]; ring
          have : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hz
          linarith
        have hnc : ‖gToComplex z‖ = nz := by
          dsimp only [nz]
          rw [Complex.norm_def, Complex.normSq_apply, gnorm_eq]
          change Real.sqrt ((z.re : ℝ) * (z.re : ℝ) + (z.im : ℝ) * (z.im : ℝ)) = Real.sqrt (((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ))
          push_cast; congr 1; ring
        have hcos_z : (z.re : ℝ) / nz = Real.cos θ := by
          have h1 : (z.re : ℝ) = (gToComplex z).re := rfl
          rw [h1, ← hnc, ← Complex.cos_arg hne]
        have hsin_z : (z.im : ℝ) / nz = Real.sin θ := by
          have h1 : (z.im : ℝ) = (gToComplex z).im := rfl
          rw [h1, ← hnc, ← Complex.sin_arg]
        have h1 : ((r * Real.cos φ) * (z.re : ℝ) - (r * Real.sin φ) * (z.im : ℝ)) / (r * nz) =
            Real.cos (φ + θ) := by
          rw [Real.cos_add, ← hcos_z, ← hsin_z]; field_simp [hr.ne', hnz_pos.ne']
        have h2 : ((r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ)) / (r * nz) =
            Real.sin (φ + θ) := by
          rw [Real.sin_add, ← hcos_z, ← hsin_z]; field_simp [hr.ne', hnz_pos.ne']; ring
        have h3 : (r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ) = r * nz * Real.sin (φ + θ) := by
          rw [← h2]; field_simp [hr.ne', hnz_pos.ne']
        exact ⟨h1, h2, h3⟩
      obtain ⟨hc1, hs1, him1⟩ := hrot z₁ hz₁
      obtain ⟨hc2, hs2, him2⟩ := hrot z₂ hz₂
      dsimp only [F, θ₁, θ₂]; unfold smoothKernel; dsimp only
      rw [hrsafe, hsq, hc1, hs1, hc2, hs2, him1, him2, angBumpCS_eq_angBump, angBumpCS_eq_angBump]
      by_cases hang0 : (if isHi then angBumpHi η δ_ang (φ + Complex.arg (gToComplex z₁)) else angBumpLo η δ_ang (φ + Complex.arg (gToComplex z₁))) = 0 ∨
                       (if isHi then angBumpHi η δ_ang (φ + Complex.arg (gToComplex z₂)) else angBumpLo η δ_ang (φ + Complex.arg (gToComplex z₂))) = 0
      · rcases hang0 with h | h <;> (unfold smoothAngWeight; rw [h]; simp)
      · push Not at hang0
        have hsin_ge : ∀ θ : ℝ, (if isHi then angBumpHi η δ_ang θ else angBumpLo η δ_ang θ) ≠ 0 →
            δ_ang / 2 ≤ Real.sin θ := by
          intro θ hne
          by_contra hlt; push Not at hlt
          apply hne
          have hhi0 := angBumpHi_eq_zero_of_sin_lt hη hη4 hlt
          cases isHi
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hle := angBumpLo_le_angBumpHi (δ_ang := δ_ang) hη θ
            linarith [angBumpLo_nonneg η δ_ang θ]
          · simp only [↓reduceIte]; exact hhi0
        have hsin1 := hsin_ge (φ + Complex.arg (gToComplex z₁)) hang0.1
        have hsin2 := hsin_ge (φ + Complex.arg (gToComplex z₂)) hang0.2
        have hr_ge : Real.sqrt ((M₀ : ℝ) / 4) ≤ r := by
          rw [Real.sqrt_le_left hr.le]; linarith
        have hmax1 : max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₁.norm : ℝ))
            (r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁))) =
            r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁)) := by
          rw [max_eq_right]
          have h1 : (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) ≤ r * Real.sin (φ + Complex.arg (gToComplex z₁)) := by nlinarith
          exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (by ring)
        have hmax2 : max ((δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) * Real.sqrt (z₂.norm : ℝ))
            (r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂))) =
            r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂)) := by
          rw [max_eq_right]
          have h1 : (δ_ang / 4) * Real.sqrt ((M₀ : ℝ) / 4) ≤ r * Real.sin (φ + Complex.arg (gToComplex z₂)) := by nlinarith
          exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (by ring)
        rw [hmax1, hmax2]
        unfold smoothAngWeight
        rw [max_eq_right hsin1, max_eq_right hsin2]
        have hden : Real.sqrt (r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁)) *
            (r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂)))) =
            r * Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) *
              Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₁))) * Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₂))) := by
          have hs1_nn : 0 ≤ Real.sin (φ + Complex.arg (gToComplex z₁)) := by linarith
          have hs2_nn : 0 ≤ Real.sin (φ + Complex.arg (gToComplex z₂)) := by linarith
          have hrew : r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁)) *
              (r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂))) =
              (r ^ 2) * (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) *
              (Real.sin (φ + Complex.arg (gToComplex z₁)) * Real.sin (φ + Complex.arg (gToComplex z₂))) := by ring
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hr.le, Real.sqrt_mul hs1_nn]; ring
        rw [hden]
        have hne_s1 : Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₁))) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hne_s2 : Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₂))) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hne_zz : Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hz₁))
            (Real.sqrt_pos.mpr (by exact_mod_cast hz₂)))).ne'
        field_simp [hr.ne', hne_s1, hne_s2, hne_zz]
  -- Step 3: Restrict `Ioi 0 ×ˢ Ioo (-π) π` to bounded `Ioc 0 R₂ ×ˢ Ioo (-π) π`, then apply `setIntegral_prod`!
  set R₂ := Real.sqrt (2 * (M₁ : ℝ))
  have hR2_pos : 0 < R₂ := Real.sqrt_pos.mpr (by positivity)
  have hrestrict : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (polarCoord.symm p)) =
      ∫ p in Set.Ioc (0 : ℝ) R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (polarCoord.symm p) := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo).nullMeasurableSet
      (Set.prod_mono (fun r hr => hr.1) (fun _ h => h))
      (Filter.Eventually.of_forall (fun p ⟨⟨hp1, hp2⟩, hnot⟩ => ?_))
    have hgt : R₂ < p.1 := by
      by_contra hle; push Not at hle; exact hnot ⟨⟨hp1, hle⟩, hp2⟩
    rw [polarCoord_symm_apply, smul_eq_mul]
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
    have hgt2 : 2 * (M₁ : ℝ) < p.1 ^ 2 := by
      have h1 : R₂ ^ 2 < p.1 ^ 2 := pow_lt_pow_left₀ hgt hR2_pos.le (by norm_num)
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [hF_supp _ (by linarith), mul_zero]
  have hpol_int : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => p.1 • F (polarCoord.symm p))
      (Set.Ioc 0 R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hcont_p : Continuous (fun p : ℝ × ℝ => p.1 • F (polarCoord.symm p)) := by
      have heq : (fun p : ℝ × ℝ => p.1 • F (polarCoord.symm p)) =
          fun p => p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
        ext p; simp [polarCoord_symm_apply, smul_eq_mul]
      rw [heq]
      exact continuous_fst.mul (hF_cont.comp ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
    exact (hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (fun r hr => ⟨hr.1.le, hr.2⟩) (fun φ hφ => ⟨hφ.1.le, hφ.2.le⟩))
  rw [hrestrict, MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod _ hpol_int]
  have hinner_phi : ∀ r ∈ Set.Ioc (0 : ℝ) R₂,
      (∫ φ in Set.Ioo (-Real.pi) Real.pi, r • F (polarCoord.symm (r, φ))) =
      radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight isHi η δ_ang (φ + θ₁) * smoothAngWeight isHi η δ_ang (φ + θ₂)) /
        Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
    intro r hr
    have hpt : ∀ φ : ℝ, r • F (polarCoord.symm (r, φ)) =
        (radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2) / Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) *
          (smoothAngWeight isHi η δ_ang (φ + θ₁) * smoothAngWeight isHi η δ_ang (φ + θ₂)) := fun φ => by
      rw [polarCoord_symm_apply, smul_eq_mul, hpolar_pt r φ hr.1]; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hper : Function.Periodic (fun φ => smoothAngWeight isHi η δ_ang (φ + θ₁) * smoothAngWeight isHi η δ_ang (φ + θ₂)) (2 * Real.pi) :=
      fun φ => by
        dsimp only
        rw [show φ + 2 * Real.pi + θ₁ = (φ + θ₁) + 2 * Real.pi by ring,
            show φ + 2 * Real.pi + θ₂ = (φ + θ₂) + 2 * Real.pi by ring,
            smoothAngWeight_periodic, smoothAngWeight_periodic]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [hshift]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner_phi,
      ← intervalIntegral.integral_of_le hR2_pos.le]
  simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_mul_const]
  unfold radIntegral
  ring

/-- Exact angular sandwich gap between `smoothAngWeight true` and `smoothAngWeight false`:
`I_lo ≤ radIntegral * polarDispKernel ≤ I_hi` and `I_hi - I_lo ≤ 64 * (η / δ_ang) * √(M₁ / D₀)`. -/
theorem polar_sandwich_gap_le {η δ_ang : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {M₀ M₁ D₀ : ℕ} (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hD₀ : 1 ≤ D₀)
    {z₁ z₂ : GaussianInt} (hz₁ : (D₀ : ℤ) ≤ z₁.norm) (hz₂ : (D₀ : ℤ) ≤ z₂.norm) :
    let I := fun isHi : Bool =>
      radIntegral M₀ M₁ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₁)) *
          smoothAngWeight isHi η δ_ang (φ + Complex.arg (gToComplex z₂))) /
        Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))
    I false ≤ radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ ∧
    radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ ≤ I true ∧
    I true - I false ≤ 64 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
  intro I
  set θ₁ := Complex.arg (gToComplex z₁)
  set θ₂ := Complex.arg (gToComplex z₂)
  have hpw : ∀ θ : ℝ,
      0 ≤ smoothAngWeight false η δ_ang θ ∧
      smoothAngWeight false η δ_ang θ ≤ polarAngWeight δ_ang θ ∧
      polarAngWeight δ_ang θ ≤ smoothAngWeight true η δ_ang θ ∧
      smoothAngWeight true η δ_ang θ ≤ Real.sqrt (2 / δ_ang) := by
    intro θ
    unfold smoothAngWeight polarAngWeight
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hden_ge : Real.sqrt (δ_ang / 2) ≤ Real.sqrt (max (δ_ang / 2) (Real.sin θ)) :=
      Real.sqrt_le_sqrt (le_max_left _ _)
    have hden_pos : 0 < Real.sqrt (max (δ_ang / 2) (Real.sin θ)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))
    refine ⟨div_nonneg (angBumpLo_nonneg _ _ _) hden_pos.le, ?_, ?_, ?_⟩
    · by_cases hc : 0 < Real.cos θ ∧ δ_ang ≤ Real.sin θ
      · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim), max_eq_right (by linarith [hc.2] : δ_ang / 2 ≤ Real.sin θ)]
        have hle := angBumpLo_le_indicator (δ_ang := δ_ang) hη θ
        rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)] at hle
        exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
      · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]
        have hle := angBumpLo_le_indicator (δ_ang := δ_ang) hη θ
        rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)] at hle
        have h0 : angBumpLo η δ_ang θ = 0 := le_antisymm hle (angBumpLo_nonneg _ _ _)
        rw [h0, zero_div]
    · by_cases hc : 0 < Real.cos θ ∧ δ_ang ≤ Real.sin θ
      · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim), max_eq_right (by linarith [hc.2] : δ_ang / 2 ≤ Real.sin θ)]
        have hle := indicator_le_angBumpHi (δ_ang := δ_ang) hη θ
        rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)] at hle
        exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
      · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]
        exact div_nonneg (angBumpHi_nonneg η δ_ang θ) hden_pos.le
    · calc angBumpHi η δ_ang θ / Real.sqrt (max (δ_ang / 2) (Real.sin θ))
          ≤ 1 / Real.sqrt (δ_ang / 2) := div_le_div₀ zero_le_one (angBumpHi_le_one _ _ _)
              (Real.sqrt_pos.mpr (by positivity)) hden_ge
        _ = Real.sqrt (2 / δ_ang) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_div (by norm_num)]
            field_simp [(Real.sqrt_pos.mpr hδ).ne']
  have hint_s : ∀ isHi : Bool, IntervalIntegrable
      (fun φ => smoothAngWeight isHi η δ_ang (φ + θ₁) * smoothAngWeight isHi η δ_ang (φ + θ₂))
      MeasureTheory.volume 0 (2 * Real.pi) := fun isHi =>
    (((smoothAngWeight_continuous isHi hη hδ).comp (continuous_id.add continuous_const)).mul
      ((smoothAngWeight_continuous isHi hη hδ).comp (continuous_id.add continuous_const))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hint_mid : IntervalIntegrable
      (fun φ => polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas_pw : Measurable (polarAngWeight δ_ang) := by
      unfold polarAngWeight
      have hs : MeasurableSet {θ : ℝ | 0 < Real.cos θ ∧ δ_ang ≤ Real.sin θ} :=
        (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) Real.continuous_cos.measurable).inter
        (measurableSet_le (measurable_const : Measurable (fun _ : ℝ => δ_ang)) Real.continuous_sin.measurable)
      exact Measurable.ite hs (measurable_const.div (Real.continuous_sqrt.measurable.comp Real.continuous_sin.measurable))
        measurable_const
    have hmeas : Measurable (fun φ => polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)) :=
      (hmeas_pw.comp (measurable_id.add measurable_const)).mul (hmeas_pw.comp (measurable_id.add measurable_const))
    have hbd : ∀ φ : ℝ, ‖polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)‖ ≤ (1 / Real.sqrt δ_ang) ^ 2 := by
      intro φ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (polarAngWeight_nonneg _ _) (polarAngWeight_nonneg _ _)), sq]
      exact mul_le_mul (polarAngWeight_le hδ _) (polarAngWeight_le hδ _) (polarAngWeight_nonneg _ _) (by positivity)
    exact ⟨MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd),
           MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)⟩
  have hrad_nn : 0 ≤ radIntegral M₀ M₁ := by
    unfold radIntegral
    exact intervalIntegral.integral_nonneg (Real.sqrt_nonneg _) (fun r _ => radBump_nonneg _ _ _)
  have hrad_le : radIntegral M₀ M₁ ≤ Real.sqrt (2 * (M₁ : ℝ)) := by
    unfold radIntegral
    have h1 := intervalIntegral.integral_mono_on (Real.sqrt_nonneg (2 * (M₁ : ℝ)))
      (((radBump_continuous (by exact_mod_cast (by omega : 0 < M₀)) (by exact_mod_cast hM₀₁)).comp
        (continuous_pow 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.sqrt (2 * (M₁ : ℝ))))
      (intervalIntegrable_const (a := (0 : ℝ)) (b := Real.sqrt (2 * (M₁ : ℝ))) (c := (1 : ℝ)))
      (fun r _ => radBump_le_one (M₀ : ℝ) (M₁ : ℝ) (r ^ 2))
    simpa using h1
  have hlo_int : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        smoothAngWeight false η δ_ang (φ + θ₁) * smoothAngWeight false η δ_ang (φ + θ₂)) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂) :=
    intervalIntegral.integral_mono_on (by positivity [Real.pi_pos]) (hint_s false) hint_mid (fun φ _ =>
      mul_le_mul (hpw _).2.1 (hpw _).2.1 (hpw _).1 (polarAngWeight_nonneg _ _))
  have hhi_int : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        smoothAngWeight true η δ_ang (φ + θ₁) * smoothAngWeight true η δ_ang (φ + θ₂) :=
    intervalIntegral.integral_mono_on (by positivity [Real.pi_pos]) hint_mid (hint_s true) (fun φ _ =>
      mul_le_mul (hpw _).2.2.1 (hpw _).2.2.1 (polarAngWeight_nonneg _ _) (le_trans (polarAngWeight_nonneg _ _) (hpw _).2.2.1))
  have hmain_eq : radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ =
      radIntegral M₀ M₁ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)) /
      Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
    unfold polarDispKernel; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hmain_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_int hrad_nn) (Real.sqrt_nonneg _)
  · rw [hmain_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi_int hrad_nn) (Real.sqrt_nonneg _)
  · -- Gap bound: `∫ (W_hi₁ W_hi₂ - W_lo₁ W_lo₂) ≤ 32 * η / δ_ang`
    have hgap_pt : ∀ φ : ℝ,
        smoothAngWeight true η δ_ang (φ + θ₁) * smoothAngWeight true η δ_ang (φ + θ₂) -
        smoothAngWeight false η δ_ang (φ + θ₁) * smoothAngWeight false η δ_ang (φ + θ₂) ≤
        (2 / δ_ang) * ((angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁)) +
                       (angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂))) := by
      intro φ
      have hsp : smoothAngWeight true η δ_ang (φ + θ₁) * smoothAngWeight true η δ_ang (φ + θ₂) -
          smoothAngWeight false η δ_ang (φ + θ₁) * smoothAngWeight false η δ_ang (φ + θ₂) =
          smoothAngWeight true η δ_ang (φ + θ₁) *
            (smoothAngWeight true η δ_ang (φ + θ₂) - smoothAngWeight false η δ_ang (φ + θ₂)) +
          (smoothAngWeight true η δ_ang (φ + θ₁) - smoothAngWeight false η δ_ang (φ + θ₁)) *
            smoothAngWeight false η δ_ang (φ + θ₂) := by ring
      rw [hsp]
      have hsub : ∀ θ : ℝ,
          smoothAngWeight true η δ_ang θ - smoothAngWeight false η δ_ang θ ≤
          Real.sqrt (2 / δ_ang) * (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) := fun θ => by
        unfold smoothAngWeight; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← sub_div]
        have hdiff_nn : 0 ≤ angBumpHi η δ_ang θ - angBumpLo η δ_ang θ := by
          have := (angBumpLo_le_indicator (δ_ang := δ_ang) hη θ).trans (indicator_le_angBumpHi hη θ)
          linarith
        have hden_ge : Real.sqrt (δ_ang / 2) ≤ Real.sqrt (max (δ_ang / 2) (Real.sin θ)) :=
          Real.sqrt_le_sqrt (le_max_left _ _)
        calc (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) / Real.sqrt (max (δ_ang / 2) (Real.sin θ))
            ≤ (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) / Real.sqrt (δ_ang / 2) :=
              div_le_div_of_nonneg_left hdiff_nn (Real.sqrt_pos.mpr (by positivity)) hden_ge
          _ = Real.sqrt (2 / δ_ang) * (angBumpHi η δ_ang θ - angBumpLo η δ_ang θ) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_div (by norm_num)]
              field_simp [(Real.sqrt_pos.mpr hδ).ne']
      have hlo_le : smoothAngWeight false η δ_ang (φ + θ₂) ≤ Real.sqrt (2 / δ_ang) :=
        ((hpw _).2.1.trans (hpw _).2.2.1).trans (hpw _).2.2.2
      have h1 : smoothAngWeight true η δ_ang (φ + θ₁) *
          (smoothAngWeight true η δ_ang (φ + θ₂) - smoothAngWeight false η δ_ang (φ + θ₂)) ≤
          Real.sqrt (2 / δ_ang) * (Real.sqrt (2 / δ_ang) * (angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂))) :=
        mul_le_mul (hpw _).2.2.2 (hsub _) (by linarith [(hpw (φ + θ₂)).2.1, (hpw (φ + θ₂)).2.2.1]) (Real.sqrt_nonneg _)
      have h2 : (smoothAngWeight true η δ_ang (φ + θ₁) - smoothAngWeight false η δ_ang (φ + θ₁)) *
          smoothAngWeight false η δ_ang (φ + θ₂) ≤
          (Real.sqrt (2 / δ_ang) * (angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁))) * Real.sqrt (2 / δ_ang) :=
        mul_le_mul (hsub _) hlo_le (hpw _).1 (by
          have := (angBumpLo_le_indicator (δ_ang := δ_ang) hη (φ + θ₁)).trans (indicator_le_angBumpHi hη (φ + θ₁))
          exact mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      have hsq : Real.sqrt (2 / δ_ang) * Real.sqrt (2 / δ_ang) = 2 / δ_ang := Real.mul_self_sqrt (by positivity)
      have heq1 : Real.sqrt (2 / δ_ang) * (Real.sqrt (2 / δ_ang) * (angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂))) =
          (2 / δ_ang) * (angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂)) := by
        rw [← mul_assoc, hsq]
      have heq2 : (Real.sqrt (2 / δ_ang) * (angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁))) * Real.sqrt (2 / δ_ang) =
          (2 / δ_ang) * (angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁)) := by
        calc _ = (Real.sqrt (2 / δ_ang) * Real.sqrt (2 / δ_ang)) * (angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁)) := by ring
          _ = _ := by rw [hsq]
      linarith
    have hη1 : η ≤ 1 / 4 := by linarith
    have hint_rhs1 : IntervalIntegrable (fun φ => angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (((angBumpHi_contDiff hη hη1).continuous.comp (continuous_id.add continuous_const)).sub
        ((angBumpLo_contDiff hη hη1).continuous.comp (continuous_id.add continuous_const))).intervalIntegrable
        (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    have hint_rhs2 : IntervalIntegrable (fun φ => angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (((angBumpHi_contDiff hη hη1).continuous.comp (continuous_id.add continuous_const)).sub
        ((angBumpLo_contDiff hη hη1).continuous.comp (continuous_id.add continuous_const))).intervalIntegrable
        (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    have hshift_gap : ∀ θ₀ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), (angBumpHi η δ_ang (φ + θ₀) - angBumpLo η δ_ang (φ + θ₀))) ≤ 8 * η := by
      intro θ₀
      have hper : Function.Periodic (fun t => angBumpHi η δ_ang t - angBumpLo η δ_ang t) (2 * Real.pi) :=
        fun t => by dsimp only; rw [angBumpHi_periodic, angBumpLo_periodic]
      rw [intervalIntegral.integral_comp_add_right (fun t => angBumpHi η δ_ang t - angBumpLo η δ_ang t) θ₀]
      have heq := hper.intervalIntegral_add_eq θ₀ 0
      rw [zero_add, add_comm] at heq
      rw [zero_add, heq]
      exact integral_angBumpHi_sub_angBumpLo_le hδ hδ4 hη hη4
    have hint_diff : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight true η δ_ang (φ + θ₁) * smoothAngWeight true η δ_ang (φ + θ₂)) -
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          smoothAngWeight false η δ_ang (φ + θ₁) * smoothAngWeight false η δ_ang (φ + θ₂)) ≤
        32 * (η / δ_ang) := by
      rw [← intervalIntegral.integral_sub (hint_s true) (hint_s false)]
      calc _ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
              (2 / δ_ang) * ((angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁)) +
                             (angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂))) :=
            intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
              ((hint_s true).sub (hint_s false)) ((hint_rhs1.add hint_rhs2).const_mul _) (fun φ _ => hgap_pt φ)
        _ = (2 / δ_ang) * ((∫ φ in (0 : ℝ)..(2 * Real.pi), (angBumpHi η δ_ang (φ + θ₁) - angBumpLo η δ_ang (φ + θ₁))) +
                           (∫ φ in (0 : ℝ)..(2 * Real.pi), (angBumpHi η δ_ang (φ + θ₂) - angBumpLo η δ_ang (φ + θ₂)))) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_rhs1 hint_rhs2]
        _ ≤ (2 / δ_ang) * (8 * η + 8 * η) :=
            mul_le_mul_of_nonneg_left (by linarith [hshift_gap θ₁, hshift_gap θ₂]) (by positivity)
        _ = 32 * (η / δ_ang) := by ring
    have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
    have hden_ge : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
      have h1 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₁.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hz₁)
      have h2 : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₂.norm : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hz₂)
      have hprod := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq := Real.sqrt_le_sqrt hprod
      rwa [Real.sqrt_mul_self (Real.sqrt_nonneg _)] at hsq
    have hsq2_le : Real.sqrt (2 * (M₁ : ℝ)) ≤ 2 * Real.sqrt (M₁ : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    dsimp only [I]
    rw [← sub_div, ← mul_sub]
    calc radIntegral M₀ M₁ * ((∫ φ in (0 : ℝ)..(2 * Real.pi), _) - (∫ φ in (0 : ℝ)..(2 * Real.pi), _)) /
            Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))
        ≤ (2 * Real.sqrt (M₁ : ℝ)) * (32 * (η / δ_ang)) / Real.sqrt (D₀ : ℝ) := by
          refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr hD0_pos) hden_ge
          exact mul_le_mul (hrad_le.trans hsq2_le) hint_diff (by linarith [hlo_int, hhi_int]) (by positivity)
      _ = 64 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
          rw [Real.sqrt_div (Nat.cast_nonneg M₁)]; ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
