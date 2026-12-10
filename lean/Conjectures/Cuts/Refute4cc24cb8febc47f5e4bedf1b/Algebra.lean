import Mathlib

namespace RefuteMatchingBudget
noncomputable section

open Finset MeasureTheory Set
open scoped Classical

/-! ### Elementary numerical constants -/

lemma exp_84_gt : (3025 : ℝ) * 10 ^ 33 < Real.exp 84 := by
  have h1 : (27182818 / 10000000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h4 : (545981 / 10000 : ℝ) < Real.exp 4 := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4]
    have hpow : (27182818 / 10000000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hnum : (545981 / 10000 : ℝ) < (27182818 / 10000000 : ℝ) ^ 4 := by norm_num
    linarith
  have he84 : Real.exp 84 = (Real.exp 4) ^ 21 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he84]
  have hpow : (545981 / 10000 : ℝ) ^ 21 < (Real.exp 4) ^ 21 :=
    pow_lt_pow_left₀ h4 (by norm_num) (by norm_num)
  have hnum : (3025 : ℝ) * 10 ^ 33 < (545981 / 10000 : ℝ) ^ 21 := by norm_num
  linarith

lemma exp_neg_84_lt : Real.exp (-84) < 1 / ((3025 : ℝ) * 10 ^ 33) := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) exp_84_gt

lemma log_8e18_lt : Real.log (8000000000000000000 : ℝ) < 218 / 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h4 : (54598 / 1000 : ℝ) < Real.exp 4 := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4]
    have h1' : (27182818 / 10000000 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hpow : (27182818 / 10000000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1' (by norm_num) (by norm_num)
    have hnum : (54598 / 1000 : ℝ) < (27182818 / 10000000 : ℝ) ^ 4 := by norm_num
    linarith
  have h5 : (8000000000000000000 : ℝ) ^ 5 < Real.exp 218 := by
    have he218 : Real.exp 218 = (Real.exp 4) ^ 54 * (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    rw [he218]
    have hp1 : (54598 / 1000 : ℝ) ^ 54 < (Real.exp 4) ^ 54 :=
      pow_lt_pow_left₀ h4 (by norm_num) (by norm_num)
    have hp2 : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hprod : (54598 / 1000 : ℝ) ^ 54 * (2718 / 1000 : ℝ) ^ 2 <
        (Real.exp 4) ^ 54 * (Real.exp 1) ^ 2 :=
      mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
    have hnum : (8000000000000000000 : ℝ) ^ 5 <
        (54598 / 1000 : ℝ) ^ 54 * (2718 / 1000 : ℝ) ^ 2 := by norm_num
    linarith
  have h5' : (8000000000000000000 : ℝ) ^ 5 < (Real.exp (218 / 5)) ^ 5 := by
    rwa [← Real.exp_nat_mul, show (5 : ℕ) * (218 / 5 : ℝ) = 218 by norm_num]
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (Real.exp_pos _).le hle 5
  linarith

/-! ### Exact Gamma and Beta half-integer identities -/

lemma gamma_half_sq (j : ℕ) :
    (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 =
      ((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * Real.pi := by
  induction j with
  | zero =>
    have h32 : Real.Gamma ((0 : ℕ) + 3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      have : ((0 : ℕ) : ℝ) + 3 / 2 = (1 / 2 : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [h32]
    norm_num [Nat.doubleFactorial]
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  | succ j ih =>
    have hstep : Real.Gamma (((j + 1 : ℕ) : ℝ) + 3 / 2) =
        ((2 * j + 3 : ℝ) / 2) * Real.Gamma ((j : ℝ) + 3 / 2) := by
      have heq : (((j + 1 : ℕ) : ℝ) + 3 / 2) = ((j : ℝ) + 3 / 2) + 1 := by
        push_cast
        ring
      have hne : ((j : ℝ) + 3 / 2) ≠ 0 := by positivity
      rw [heq, Real.Gamma_add_one hne]
      ring
    rw [hstep, mul_pow, ih]
    have hdf : Nat.doubleFactorial (2 * (j + 1) + 1) =
        (2 * j + 3) * Nat.doubleFactorial (2 * j + 1) := by
      have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
    rw [hdf]
    push_cast
    ring

private lemma cos_pow_integral_step (m : ℕ) :
    (∫ θ : ℝ in -(Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ (2 * m + 2)) =
      ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) *
        (∫ θ : ℝ in -(Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ (2 * m)) := by
  have hd : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => Real.sin t * (Real.cos t) ^ (2 * m + 1))
        ((2 * m + 2 : ℝ) * (Real.cos θ) ^ (2 * m + 2) -
          (2 * m + 1 : ℝ) * (Real.cos θ) ^ (2 * m)) θ := by
    intro θ _
    have h1 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
    have h2 : HasDerivAt (fun t : ℝ => (Real.cos t) ^ (2 * m + 1))
        (((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m) * (-Real.sin θ)) θ := by
      exact (hasDerivAt_pow (2 * m + 1) (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have h3 := h1.mul h2
    convert h3 using 1
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    push_cast
    calc
      (2 * (m : ℝ) + 2) * Real.cos θ ^ (2 * m + 2) - (2 * (m : ℝ) + 1) * Real.cos θ ^ (2 * m)
          = Real.cos θ * Real.cos θ ^ (2 * m + 1) -
            (2 * (m : ℝ) + 1) * (1 - Real.cos θ ^ 2) * Real.cos θ ^ (2 * m) := by ring
      _ = Real.cos θ * Real.cos θ ^ (2 * m + 1) -
            (2 * (m : ℝ) + 1) * Real.sin θ ^ 2 * Real.cos θ ^ (2 * m) := by rw [← hsc]
      _ = Real.cos θ * Real.cos θ ^ (2 * m + 1) +
            Real.sin θ * ((2 * (m : ℝ) + 1) * Real.cos θ ^ (2 * m) * -Real.sin θ) := by ring
  have hi1 : IntervalIntegrable (fun θ : ℝ => (2 * m + 2 : ℝ) * (Real.cos θ) ^ (2 * m + 2))
      MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (continuous_const.mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (2 * m + 1 : ℝ) * (Real.cos θ) ^ (2 * m))
      MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (continuous_const.mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [Real.cos_pi_div_two, Real.cos_neg, Real.cos_pi_div_two] at hftc
  simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hne]
  linarith

private lemma cos_even_integral (j : ℕ) :
    (∫ θ : ℝ in -(Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ (2 * j + 2)) =
      (2 : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
        ((2 * j + 2).factorial : ℝ) := by
  induction j with
  | zero =>
    have h0 : (∫ θ : ℝ in -(Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ 0) = Real.pi := by
      simp
    have h1 := cos_pow_integral_step 0
    simp only [Nat.cast_zero, mul_zero, zero_add] at h1
    rw [h0] at h1
    rw [show 2 * 0 + 2 = 2 by rfl, h1, gamma_half_sq 0]
    norm_num [Nat.doubleFactorial, Nat.factorial]
    ring
  | succ j ih =>
    have hstep := cos_pow_integral_step (j + 1)
    have heq1 : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
    have heq2 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [heq2] at hstep
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega, hstep, ih,
      gamma_half_sq j, gamma_half_sq (j + 1)]
    have hdf : Nat.doubleFactorial (2 * (j + 1) + 1) =
        (2 * j + 3) * Nat.doubleFactorial (2 * j + 1) := by
      have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
    have hfac : (2 * (j + 1) + 2).factorial =
        (2 * j + 4) * (2 * j + 3) * (2 * j + 2).factorial := by
      rw [heq1, show 2 * j + 4 = (2 * j + 3) + 1 by omega, Nat.factorial_succ,
        show 2 * j + 3 = (2 * j + 2) + 1 by omega, Nat.factorial_succ]
      ring
    rw [hdf, show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by omega, hfac]
    have hne1 : (2 * (j : ℝ) + 4) ≠ 0 := by positivity
    have hne2 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
    have hne3 : ((2 * j + 2).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne1, hne2, hne3]
    ring

lemma beta_half_integral (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x : ℝ in (0 : ℝ)..r, (x * (r - x)) ^ ((j : ℝ) + 1 / 2)) =
      r ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hg_deriv :
      ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => (r / 2) * (1 + Real.sin t)) ((r / 2) * Real.cos θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + Real.sin t) (0 + Real.cos θ) θ :=
      (hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_sin θ)
    simpa using h1.const_mul (r / 2)
  have hg'_cont :
      ContinuousOn (fun t : ℝ => (r / 2) * Real.cos t) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hf_cont : Continuous (fun u : ℝ => (u * (r - u)) ^ ((j : ℝ) + 1 / 2)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).rpow_const
      (fun _ => Or.inr (by positivity))
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv
      (f := fun t : ℝ => (r / 2) * (1 + Real.sin t))
      (f' := fun t : ℝ => (r / 2) * Real.cos t)
      (g := fun u : ℝ => (u * (r - u)) ^ ((j : ℝ) + 1 / 2))
      hg_deriv hg'_cont hf_cont
  dsimp only [Function.comp_def] at hsub
  have hga : (r / 2) * (1 + Real.sin (-(Real.pi / 2))) = 0 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hgb : (r / 2) * (1 + Real.sin (Real.pi / 2)) = r := by
    rw [Real.sin_pi_div_two]
    ring
  rw [hga, hgb] at hsub
  rw [← hsub]
  have heq_on :
      Set.EqOn
        (fun θ : ℝ =>
          ((r / 2 * (1 + Real.sin θ)) * (r - r / 2 * (1 + Real.sin θ))) ^ ((j : ℝ) + 1 / 2) *
            ((r / 2) * Real.cos θ))
        (fun θ : ℝ => (r / 2) ^ (2 * j + 2) * (Real.cos θ) ^ (2 * j + 2))
        (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro θ hθ
    rw [Set.uIcc_of_le hle] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have ha_nn : 0 ≤ (r / 2) * Real.cos θ := mul_nonneg (by linarith) hcos_nn
    have hprod :
        (r / 2 * (1 + Real.sin θ)) * (r - r / 2 * (1 + Real.sin θ)) =
          ((r / 2) * Real.cos θ) ^ 2 := by
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc
        (r / 2 * (1 + Real.sin θ)) * (r - r / 2 * (1 + Real.sin θ))
            = (r / 2) ^ 2 * (1 - Real.sin θ ^ 2) := by ring
        _ = (r / 2) ^ 2 * Real.cos θ ^ 2 := by rw [hsc]
        _ = ((r / 2) * Real.cos θ) ^ 2 := by ring
    dsimp only
    rw [hprod, ← Real.rpow_natCast ((r / 2) * Real.cos θ) 2,
      ← Real.rpow_mul ha_nn]
    have hexp : (2 : ℕ) * ((j : ℝ) + 1 / 2) = ((2 * j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast, ← pow_succ, mul_pow]
  rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const_mul,
    cos_even_integral j]
  have h2pow : (r / 2) ^ (2 * j + 2) * (2 : ℝ) ^ (2 * j + 2) = r ^ (2 * j + 2) := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  calc
    (r / 2) ^ (2 * j + 2) *
        ((2 : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ))
        = ((r / 2) ^ (2 * j + 2) * (2 : ℝ) ^ (2 * j + 2)) *
            (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by ring
    _ = r ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by
      rw [h2pow]

/-! ### Algebraic lower bound on paired mean-square cost -/

def wjDef (ρ : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose 64 j : ℝ) * ρ ^ (2 * (j : ℝ) - 64)

def avgDef (f : ℝ → ℂ) : ℝ :=
  ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|) * ‖f θ‖ ^ 2

lemma wjDef_pos {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ} (hj : j ≤ 64) : 0 < wjDef ρ j := by
  unfold wjDef
  have hc : 0 < (Nat.choose 64 j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  exact mul_pos hc (Real.rpow_pos_of_pos hρ _)

lemma avgDef_nonneg (f : ℝ → ℂ) : 0 ≤ avgDef f := by
  unfold avgDef
  refine setIntegral_nonneg measurableSet_Icc (fun θ hθ => ?_)
  have h1 : 0 ≤ 1 - |θ| := sub_nonneg.mpr (abs_le.mpr hθ)
  exact mul_nonneg h1 (sq_nonneg _)

lemma integrableOn_avg_of_bound {f : ℝ → ℂ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ θ, ‖f θ‖ ≤ M) :
    IntegrableOn (fun θ : ℝ => (1 - |θ|) * ‖f θ‖ ^ 2) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
  have hfin : MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hM : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hb 0)
  have hmeas : AEStronglyMeasurable (fun θ : ℝ => (1 - |θ|) * ‖f θ‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    ((continuous_const.sub continuous_abs).measurable.mul ((hm.norm).pow_const 2)).aestronglyMeasurable
  refine IntegrableOn.of_bound hfin hmeas (M ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  have h1 : 0 ≤ 1 - |θ| := sub_nonneg.mpr (abs_le.mpr hθ)
  have h2 : 1 - |θ| ≤ 1 := by linarith [abs_nonneg θ]
  rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
  calc
    (1 - |θ|) * ‖f θ‖ ^ 2 ≤ 1 * M ^ 2 :=
      mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) (hb θ) 2) (sq_nonneg _) zero_le_one
    _ = M ^ 2 := one_mul _

lemma avgDef_diff_le_amgm {f g : ℝ → ℂ} (hmf : Measurable f) (hmg : Measurable g)
    {Mf Mg : ℝ} (hbf : ∀ θ, ‖f θ‖ ≤ Mf) (hbg : ∀ θ, ‖g θ‖ ≤ Mg) {t : ℝ} (ht : 0 < t) :
    2 * |avgDef f - avgDef g| ≤
      t * avgDef (fun θ => f θ - g θ) + t⁻¹ * (2 * (avgDef f + avgDef g)) := by
  have hif := integrableOn_avg_of_bound hmf hbf
  have hig := integrableOn_avg_of_bound hmg hbg
  have hid : IntegrableOn (fun θ : ℝ => (1 - |θ|) * ‖f θ - g θ‖ ^ 2)
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume :=
    integrableOn_avg_of_bound (hmf.sub hmg) (fun θ =>
      (norm_sub_le (f θ) (g θ)).trans (add_le_add (hbf θ) (hbg θ)))
  have hsub : avgDef f - avgDef g =
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2) := by
    unfold avgDef
    rw [← integral_sub hif hig]
    refine setIntegral_congr_fun measurableSet_Icc (fun θ _ => by ring)
  have hrhs :
      t * avgDef (fun θ => f θ - g θ) + t⁻¹ * (2 * (avgDef f + avgDef g)) =
        ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1,
          (1 - |θ|) * (t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (2 * (‖f θ‖ ^ 2 + ‖g θ‖ ^ 2))) := by
    have hfg_int : IntegrableOn (fun θ : ℝ => (1 - |θ|) * ‖f θ‖ ^ 2 + (1 - |θ|) * ‖g θ‖ ^ 2)
        (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := hif.add hig
    have hterm1 : t * avgDef (fun θ => f θ - g θ) =
        ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, t * ((1 - |θ|) * ‖f θ - g θ‖ ^ 2) := by
      unfold avgDef
      rw [← integral_const_mul]
    have hterm2 : t⁻¹ * (2 * (avgDef f + avgDef g)) =
        ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1,
          t⁻¹ * (2 * ((1 - |θ|) * ‖f θ‖ ^ 2 + (1 - |θ|) * ‖g θ‖ ^ 2)) := by
      unfold avgDef
      rw [← integral_add hif hig, ← integral_const_mul, ← integral_const_mul]
    rw [hterm1, hterm2, ← integral_add (hid.const_mul t) ((hfg_int.const_mul 2).const_mul t⁻¹)]
    refine setIntegral_congr_fun measurableSet_Icc (fun θ _ => by ring)
  have hpt : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      2 * |(1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2)| ≤
        (1 - |θ|) * (t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (2 * (‖f θ‖ ^ 2 + ‖g θ‖ ^ 2))) := by
    intro θ hθ
    have h1 : 0 ≤ 1 - |θ| := sub_nonneg.mpr (abs_le.mpr hθ)
    rw [abs_mul, abs_of_nonneg h1]
    have hsq : |‖f θ‖ ^ 2 - ‖g θ‖ ^ 2| ≤ ‖f θ - g θ‖ * (‖f θ‖ + ‖g θ‖) := by
      have hfac : ‖f θ‖ ^ 2 - ‖g θ‖ ^ 2 = (‖f θ‖ - ‖g θ‖) * (‖f θ‖ + ‖g θ‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (f θ) (g θ))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have ham : 2 * (‖f θ - g θ‖ * (‖f θ‖ + ‖g θ‖)) ≤
        t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (‖f θ‖ + ‖g θ‖) ^ 2 := by
      have h0 : 0 ≤ (Real.sqrt t * ‖f θ - g θ‖ - (Real.sqrt t)⁻¹ * (‖f θ‖ + ‖g θ‖)) ^ 2 :=
        sq_nonneg _
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hinv : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsqt]
      have hmul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst_ne
      have hexp : (Real.sqrt t * ‖f θ - g θ‖ - (Real.sqrt t)⁻¹ * (‖f θ‖ + ‖g θ‖)) ^ 2 =
          t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (‖f θ‖ + ‖g θ‖) ^ 2 -
            2 * (‖f θ - g θ‖ * (‖f θ‖ + ‖g θ‖)) := by
        calc
          (Real.sqrt t * ‖f θ - g θ‖ - (Real.sqrt t)⁻¹ * (‖f θ‖ + ‖g θ‖)) ^ 2
              = (Real.sqrt t) ^ 2 * ‖f θ - g θ‖ ^ 2 +
                ((Real.sqrt t)⁻¹) ^ 2 * (‖f θ‖ + ‖g θ‖) ^ 2 -
                2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖f θ - g θ‖ * (‖f θ‖ + ‖g θ‖)) := by ring
          _ = t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (‖f θ‖ + ‖g θ‖) ^ 2 -
                2 * (‖f θ - g θ‖ * (‖f θ‖ + ‖g θ‖)) := by rw [hsqt, hinv, hmul]; ring
      linarith
    have h2 : (‖f θ‖ + ‖g θ‖) ^ 2 ≤ 2 * (‖f θ‖ ^ 2 + ‖g θ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖f θ‖ - ‖g θ‖)]
    have hcomb : 2 * |‖f θ‖ ^ 2 - ‖g θ‖ ^ 2| ≤
        t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (2 * (‖f θ‖ ^ 2 + ‖g θ‖ ^ 2)) := by
      have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
      nlinarith
    nlinarith
  have habs_int :
      2 * |avgDef f - avgDef g| ≤
        ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, 2 * |(1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2)| := by
    rw [hsub, integral_const_mul]
    have hle := norm_integral_le_integral_norm
      (f := fun θ : ℝ => (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2))
      (μ := MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))
    simp only [Real.norm_eq_abs] at hle
    linarith
  have hi_abs : IntegrableOn (fun θ : ℝ => 2 * |(1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2)|)
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
    have hsub_i : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2))
        (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
      have : (fun θ : ℝ => (1 - |θ|) * (‖f θ‖ ^ 2 - ‖g θ‖ ^ 2)) =
          fun θ => (1 - |θ|) * ‖f θ‖ ^ 2 - (1 - |θ|) * ‖g θ‖ ^ 2 := by ext θ; ring
      rw [this]
      exact hif.sub hig
    exact (hsub_i.abs).const_mul 2
  have hi_rhs : IntegrableOn
      (fun θ : ℝ => (1 - |θ|) * (t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (2 * (‖f θ‖ ^ 2 + ‖g θ‖ ^ 2))))
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
    have : (fun θ : ℝ => (1 - |θ|) * (t * ‖f θ - g θ‖ ^ 2 + t⁻¹ * (2 * (‖f θ‖ ^ 2 + ‖g θ‖ ^ 2)))) =
        fun θ => t * ((1 - |θ|) * ‖f θ - g θ‖ ^ 2) +
          t⁻¹ * (2 * ((1 - |θ|) * ‖f θ‖ ^ 2 + (1 - |θ|) * ‖g θ‖ ^ 2)) := by ext θ; ring
    rw [this]
    exact (hid.const_mul t).add (((hif.add hig).const_mul 2).const_mul t⁻¹)
  rw [hrhs]
  exact habs_int.trans (setIntegral_mono_on hi_abs hi_rhs measurableSet_Icc hpt)

lemma sum_abs_diff_le_sqrt_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (pairs : Finset (ι × ι)) (J : ι → ℕ → ℝ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hm : ∀ χ ∈ s, ∀ j ∈ Finset.range 65, Measurable (J χ j))
    (hb : ∀ χ ∈ s, ∀ j ∈ Finset.range 65, ∃ M : ℝ, ∀ θ, ‖J χ j θ‖ ≤ M)
    (hmem : ∀ v ∈ pairs, v.1 ∈ s ∧ v.2 ∈ s) :
    let lossD := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wjDef ρ j *
      avgDef (fun θ => J v.1 j θ - J v.2 j θ)
    let lossA := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, 2 * wjDef ρ j *
      (avgDef (J v.1 j) + avgDef (J v.2 j))
    (∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wjDef ρ j * |avgDef (J v.1 j) - avgDef (J v.2 j)|) ≤
      Real.sqrt (lossD * lossA) := by
  intro lossD lossA
  set X := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wjDef ρ j * |avgDef (J v.1 j) - avgDef (J v.2 j)|
  have hD_nn : 0 ≤ lossD := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j hj =>
    mul_nonneg (wjDef_pos hρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le (avgDef_nonneg _)
  have hA_nn : 0 ≤ lossA := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (by norm_num) (wjDef_pos hρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le)
      (add_nonneg (avgDef_nonneg _) (avgDef_nonneg _))
  have hX_amgm : ∀ t : ℝ, 0 < t → 2 * X ≤ t * lossD + t⁻¹ * lossA := by
    intro t ht
    have hmul : 2 * X = ∑ v ∈ pairs, ∑ j ∈ Finset.range 65,
        wjDef ρ j * (2 * |avgDef (J v.1 j) - avgDef (J v.2 j)|) := by
      simp only [X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
    have hrhs : t * lossD + t⁻¹ * lossA = ∑ v ∈ pairs, ∑ j ∈ Finset.range 65,
        wjDef ρ j * (t * avgDef (fun θ => J v.1 j θ - J v.2 j θ) +
          t⁻¹ * (2 * (avgDef (J v.1 j) + avgDef (J v.2 j)))) := by
      simp only [lossD, lossA, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, hrhs]
    refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j hj => ?_
    have hw : 0 ≤ wjDef ρ j := (wjDef_pos hρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le
    obtain ⟨M1, hM1⟩ := hb v.1 (hmem v hv).1 j hj
    obtain ⟨M2, hM2⟩ := hb v.2 (hmem v hv).2 j hj
    exact mul_le_mul_of_nonneg_left
      (avgDef_diff_le_amgm (hm v.1 (hmem v hv).1 j hj) (hm v.2 (hmem v hv).2 j hj) hM1 hM2 ht) hw
  by_cases hD0 : lossD = 0
  · have hX0 : X ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have ht : 0 < (lossA + 1) / X := by positivity
      have h1 := hX_amgm ((lossA + 1) / X) ht
      rw [hD0, mul_zero, zero_add, inv_div] at h1
      have h2 : X / (lossA + 1) * lossA ≤ X := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    exact hX0.trans (Real.sqrt_nonneg _)
  · by_cases hA0 : lossA = 0
    · have hX0 : X ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have ht : 0 < X / (lossD + 1) := by positivity
        have h1 := hX_amgm (X / (lossD + 1)) ht
        rw [hA0, mul_zero, add_zero] at h1
        have h2 : X / (lossD + 1) * lossD ≤ X := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      exact hX0.trans (Real.sqrt_nonneg _)
    · have hD_pos : 0 < lossD := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      have hA_pos : 0 < lossA := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let t : ℝ := Real.sqrt (lossA / lossD)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hA_pos hD_pos)
      have h1 := hX_amgm t ht
      have ht_mul : t * lossD = Real.sqrt (lossD * lossA) := by
        dsimp only [t]
        rw [Real.sqrt_div hA_pos.le, div_mul_eq_mul_div,
          show Real.sqrt lossA * lossD = Real.sqrt lossA * (Real.sqrt lossD * Real.sqrt lossD) by
            rw [Real.mul_self_sqrt hD_pos.le],
          mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hD_pos).ne',
          ← Real.sqrt_mul hA_pos.le, mul_comm]
      have ht_inv : t⁻¹ * lossA = Real.sqrt (lossD * lossA) := by
        dsimp only [t]
        rw [Real.sqrt_div hA_pos.le, inv_div, div_mul_eq_mul_div,
          show Real.sqrt lossD * lossA = Real.sqrt lossD * (Real.sqrt lossA * Real.sqrt lossA) by
            rw [Real.mul_self_sqrt hA_pos.le],
          mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hA_pos).ne',
          ← Real.sqrt_mul hD_pos.le]
      linarith

lemma cost_lower_of_partition {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (pairs : Finset (ι × ι)) (sign : ι → ℝ) (J : ι → ℕ → ℝ → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hu : ∀ v ∈ pairs, ∀ u ∈ pairs, v.1 = u.1 ∨ v.2 = u.2 → v = u)
    (hvalid : ∀ v ∈ pairs, v.1 ∈ s ∧ v.2 ∈ s ∧ sign v.1 = 1 ∧ sign v.2 = -1)
    (hsign : ∀ χ ∈ s, |sign χ| = 1)
    (hm : ∀ χ ∈ s, ∀ j ∈ Finset.range 65, Measurable (J χ j))
    (hb : ∀ χ ∈ s, ∀ j ∈ Finset.range 65, ∃ M : ℝ, ∀ θ, ‖J χ j θ‖ ≤ M)
    (S : Finset ℕ) (hS : S ⊆ Finset.range 65) :
    let rest := (s \ pairs.image Prod.fst) \ pairs.image Prod.snd
    let lossD := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wjDef ρ j *
      avgDef (fun θ => J v.1 j θ - J v.2 j θ)
    let lossA := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, 2 * wjDef ρ j *
      (avgDef (J v.1 j) + avgDef (J v.2 j))
    let lossU := ∑ χ ∈ rest, ∑ j ∈ Finset.range 65, wjDef ρ j * avgDef (J χ j)
    (∑ j ∈ S, wjDef ρ j * (-(∑ χ ∈ s, sign χ * avgDef (J χ j)))) ≤
      Real.sqrt (lossD * lossA) + lossU := by
  intro rest lossD lossA lossU
  have h1 := sum_abs_diff_le_sqrt_prod s pairs J ρ hρ hm hb
    (fun v hv => ⟨(hvalid v hv).1, (hvalid v hv).2.1⟩)
  have hsub1 : pairs.image Prod.fst ⊆ s := by
    intro χ hχ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hχ
    exact (hvalid v hv).1
  have hsub2 : pairs.image Prod.snd ⊆ s \ pairs.image Prod.fst := by
    intro χ hχ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hχ
    refine Finset.mem_sdiff.mpr ⟨(hvalid v hv).2.1, ?_⟩
    intro hin
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hin
    have h1' := (hvalid w hw).2.2.1
    rw [heq] at h1'
    linarith [(hvalid v hv).2.2.2]
  have hper_j : ∀ j ∈ Finset.range 65,
      -(∑ χ ∈ s, sign χ * avgDef (J χ j)) ≤
        (∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
          ∑ χ ∈ rest, avgDef (J χ j) := by
    intro j _
    let f : ι → ℝ := fun χ => sign χ * avgDef (J χ j)
    have hfst : (∑ χ ∈ pairs.image Prod.fst, f χ) = ∑ v ∈ pairs, avgDef (J v.1 j) := by
      rw [Finset.sum_image (fun v hv w hw heq => hu v hv w hw (Or.inl heq))]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [f, (hvalid v hv).2.2.1]
    have hsnd : (∑ χ ∈ pairs.image Prod.snd, f χ) = -(∑ v ∈ pairs, avgDef (J v.2 j)) := by
      rw [Finset.sum_image (fun v hv w hw heq => hu v hv w hw (Or.inr heq)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [f, (hvalid v hv).2.2.2]
    have hp1 := Finset.sum_sdiff (f := f) hsub1
    have hp2 := Finset.sum_sdiff (f := f) hsub2
    rw [hfst] at hp1
    rw [hsnd] at hp2
    have hsum_eq : (∑ χ ∈ s, f χ) =
        (∑ v ∈ pairs, (avgDef (J v.1 j) - avgDef (J v.2 j))) + ∑ χ ∈ rest, f χ := by
      rw [Finset.sum_sub_distrib]
      dsimp only [rest]
      linarith
    have hpair_le : -(∑ v ∈ pairs, (avgDef (J v.1 j) - avgDef (J v.2 j))) ≤
        ∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun v _ => neg_le_abs _
    have hrest_le : -(∑ χ ∈ rest, f χ) ≤ ∑ χ ∈ rest, avgDef (J χ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun χ hχ => ?_
      have hχs : χ ∈ s := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hχ).1).1
      have hs1 : -sign χ ≤ 1 := by
        have := (abs_le.mp (hsign χ hχs).le).1
        linarith
      have hnn : 0 ≤ avgDef (J χ j) := avgDef_nonneg _
      dsimp only [f]
      nlinarith
    change -(∑ χ ∈ s, f χ) ≤ _
    linarith
  have hsum_swap :
      (∑ j ∈ Finset.range 65,
        wjDef ρ j * ((∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
          ∑ χ ∈ rest, avgDef (J χ j))) =
        (∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wjDef ρ j * |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
          lossU := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, lossU]
    rw [Finset.sum_comm (s := Finset.range 65) (t := pairs),
      Finset.sum_comm (s := Finset.range 65) (t := rest)]
  have hS_le :
      (∑ j ∈ S, wjDef ρ j * (-(∑ χ ∈ s, sign χ * avgDef (J χ j)))) ≤
        ∑ j ∈ Finset.range 65,
          wjDef ρ j * ((∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
            ∑ χ ∈ rest, avgDef (J χ j)) := by
    have hstep1 :
        (∑ j ∈ S, wjDef ρ j * (-(∑ χ ∈ s, sign χ * avgDef (J χ j)))) ≤
          ∑ j ∈ S,
            wjDef ρ j * ((∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
              ∑ χ ∈ rest, avgDef (J χ j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj65 := hS hj
      have hw := (wjDef_pos hρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj65))).le
      exact mul_le_mul_of_nonneg_left (hper_j j hj65) hw
    have hstep2 :
        (∑ j ∈ S,
            wjDef ρ j * ((∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
              ∑ χ ∈ rest, avgDef (J χ j))) ≤
          ∑ j ∈ Finset.range 65,
            wjDef ρ j * ((∑ v ∈ pairs, |avgDef (J v.1 j) - avgDef (J v.2 j)|) +
              ∑ χ ∈ rest, avgDef (J χ j)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j hj _ => ?_
      have hw := (wjDef_pos hρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le
      exact mul_nonneg hw (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => avgDef_nonneg _))
    exact hstep1.trans hstep2
  linarith

/-! ### Prime-modulus character orthogonality -/

lemma prim_eq_univ_erase_one {p : ℕ} [NeZero p] (hp : p.Prime) :
    Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.IsPrimitive) =
      Finset.univ.erase (1 : DirichletCharacter ℂ p) := by
  ext χ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · intro hprim h1
    subst h1
    have hcond : (1 : DirichletCharacter ℂ p).conductor = 1 := DirichletCharacter.conductor_one
    have hprim' : (1 : DirichletCharacter ℂ p).conductor = p := hprim
    have : p = 1 := by linarith
    exact hp.ne_one this
  · intro hne
    change χ.conductor = p
    have hdvd : χ.conductor ∣ p := χ.conductor_dvd_level
    rcases hp.eq_one_or_self_of_dvd χ.conductor hdvd with h1 | hp_eq
    · exfalso
      have hm : 1 ∈ χ.conductorSet := by
        rw [DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ (one_dvd p), h1]
      obtain ⟨_, ψ, hψ⟩ := hm
      have hψ1 : ψ = 1 := by
        ext x
        rw [Subsingleton.elim x 1, Units.val_one, map_one, map_one]
      have hχ1 : χ = 1 := by
        rw [hψ, hψ1, map_one]
      exact hne hχ1
    · exact hp_eq

lemma sum_char_sign_mul_star {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (n m : ℕ) :
    (∑ χ : DirichletCharacter ℂ p,
      ((χ (-1 : ZMod p)).re : ℂ) * (χ (n : ZMod p) * star (χ (m : ZMod p)))) =
      if ¬ p ∣ n ∧ ¬ p ∣ m ∧ p ∣ (n + m) then ((p - 1 : ℕ) : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hre : ∀ χ : DirichletCharacter ℂ p, ((χ (-1 : ZMod p)).re : ℂ) = χ (-1 : ZMod p) := by
    intro χ
    rcases χ.even_or_odd with h | h
    · change χ (-1 : ZMod p) = 1 at h
      simp [h]
    · change χ (-1 : ZMod p) = -1 at h
      simp [h]
  simp_rw [hre]
  have hnotu0 : ¬ IsUnit (0 : ZMod p) := not_isUnit_zero
  by_cases hn : p ∣ n
  · have hzn : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hn
    have h0 : ∀ χ : DirichletCharacter ℂ p, χ (n : ZMod p) = 0 := fun χ => by
      rw [hzn]
      exact MulChar.map_nonunit χ hnotu0
    simp [hn, h0]
  · by_cases hm : p ∣ m
    · have hzm : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hm
      have h0 : ∀ χ : DirichletCharacter ℂ p, star (χ (m : ZMod p)) = 0 := fun χ => by
        rw [hzm, MulChar.map_nonunit χ hnotu0, star_zero]
      simp [hm, h0]
    · have hzm_ne : (m : ZMod p) ≠ 0 := by
        intro h0
        exact hm ((ZMod.natCast_eq_zero_iff m p).mp h0)
      have hstar : ∀ χ : DirichletCharacter ℂ p,
          star (χ (m : ZMod p)) = χ ((m : ZMod p)⁻¹) := by
        intro χ
        have hmul : χ (m : ZMod p) * χ ((m : ZMod p)⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hzm_ne, map_one]
        have hpow_z : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hzm_ne
        have hpow_c : (χ (m : ZMod p)) ^ (p - 1) = 1 := by
          rw [← map_pow, hpow_z, map_one]
        have hnorm_pow : ‖χ (m : ZMod p)‖ ^ (p - 1) = 1 := by
          rw [← norm_pow, hpow_c, norm_one]
        have hnorm : ‖χ (m : ZMod p)‖ = 1 := by
          have hp1 : p - 1 ≠ 0 := by omega
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · have : ‖χ (m : ZMod p)‖ ^ (p - 1) < 1 ^ (p - 1) :=
              pow_lt_pow_left₀ hlt (norm_nonneg _) hp1
            rw [one_pow] at this
            linarith
          · have : 1 ^ (p - 1) < ‖χ (m : ZMod p)‖ ^ (p - 1) :=
              pow_lt_pow_left₀ hgt zero_le_one hp1
            rw [one_pow] at this
            linarith
        have hsc : χ (m : ZMod p) * star (χ (m : ZMod p)) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
          norm_num
        have hne0 : χ (m : ZMod p) ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hmul
          exact zero_ne_one hmul
        exact mul_left_cancel₀ hne0 (hsc.trans hmul.symm)
      have hrew : ∀ χ : DirichletCharacter ℂ p,
          χ (-1 : ZMod p) * (χ (n : ZMod p) * star (χ (m : ZMod p))) =
            χ ((-(n : ZMod p)) * (m : ZMod p)⁻¹) := by
        intro χ
        rw [hstar χ, ← mul_assoc, ← map_mul, ← map_mul]
        congr 1
        ring
      simp_rw [hrew]
      rw [DirichletCharacter.sum_characters_eq]
      have hiff : (-(n : ZMod p)) * (m : ZMod p)⁻¹ = 1 ↔ p ∣ (n + m) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
        constructor
        · intro h
          have h1 := congr_arg (fun z : ZMod p => z * (m : ZMod p)) h
          rw [mul_assoc, inv_mul_cancel₀ hzm_ne, mul_one, one_mul] at h1
          calc
            (n : ZMod p) + (m : ZMod p) = (n : ZMod p) + (-(n : ZMod p)) := by rw [← h1]
            _ = 0 := add_neg_cancel _
        · intro h
          have h1 : -(n : ZMod p) = (m : ZMod p) := by
            calc
              -(n : ZMod p) = -(n : ZMod p) + ((n : ZMod p) + (m : ZMod p)) := by
                rw [h, add_zero]
              _ = (m : ZMod p) := by ring
          rw [h1, mul_inv_cancel₀ hzm_ne]
      have htot : p.totient = p - 1 := Nat.totient_prime hp
      rw [htot]
      by_cases hdvd : p ∣ (n + m)
      · simp only [hiff.mpr hdvd, hn, hm, hdvd, not_false_eq_true, and_self, ite_true]
      · have hne : (-(n : ZMod p)) * (m : ZMod p)⁻¹ ≠ 1 := fun h => hdvd (hiff.mp h)
        simp only [hne, hdvd, and_false, ite_false]

/-! ### Exact rational numerical inequalities for the 8 active indices -/

def activeSet : Finset ℕ := {0, 1, 2, 3, 56, 57, 58, 59}

lemma activeSet_subset : activeSet ⊆ Finset.range 65 := by
  decide

def cleanCoeff (j : ℕ) : ℝ :=
  if j = 0 then 3951 * (10 : ℝ) ^ 27
  else if j = 1 then 8046 * (10 : ℝ) ^ 25
  else if j = 2 then 2238 * (10 : ℝ) ^ 24
  else if j = 3 then 8015 * (10 : ℝ) ^ 22
  else if j = 56 then 5850 / (10 : ℝ) ^ 28
  else if j = 57 then 7169 / (10 : ℝ) ^ 29
  else if j = 58 then 5209 / (10 : ℝ) ^ 30
  else if j = 59 then 2880 / (10 : ℝ) ^ 31
  else 0

private lemma rpow_neg_nat_eq {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ρ ^ (-(n : ℝ)) = (ρ ^ n)⁻¹ := by
  rw [Real.rpow_neg hρ.le, Real.rpow_natCast]

private lemma rpow_sub_64_left {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ} (hj : j ≤ 32) :
    ρ ^ (2 * (j : ℝ) - 64) = (ρ ^ (64 - 2 * j))⁻¹ := by
  have h1 : 2 * (j : ℝ) - 64 = -((64 - 2 * j : ℕ) : ℝ) := by
    have h2 : 2 * j ≤ 64 := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  rw [h1, rpow_neg_nat_eq hρ]

private lemma rpow_sub_64_right {ρ : ℝ} (_hρ : 0 < ρ) {j : ℕ} (hj : 32 ≤ j) :
    ρ ^ (2 * (j : ℝ) - 64) = ρ ^ (2 * j - 64) := by
  have h1 : 2 * (j : ℝ) - 64 = ((2 * j - 64 : ℕ) : ℝ) := by
    have h2 : 64 ≤ 2 * j := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  rw [h1, Real.rpow_natCast]

private lemma wjDef_left_antitone {ρ b : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ b) {j : ℕ} (hj : j ≤ 32) :
    (b ^ (64 - 2 * j))⁻¹ ≤ ρ ^ (2 * (j : ℝ) - 64) := by
  rw [rpow_sub_64_left hρ hj]
  exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le hle _)

private lemma wjDef_right_monotone {a ρ : ℝ} (ha : 0 < a) (hle : a ≤ ρ) {j : ℕ} (hj : 32 ≤ j) :
    a ^ (2 * j - 64) ≤ ρ ^ (2 * (j : ℝ) - 64) := by
  rw [rpow_sub_64_right (lt_of_lt_of_le ha hle) hj]
  exact pow_le_pow_left₀ ha.le hle _

lemma cleanCoeff_le_margin (j : ℕ) (hj : j ∈ activeSet) :
    cleanCoeff j ≤
      (Nat.choose 64 j : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
        ((99 / 100 : ℝ) * Real.exp 84 *
            ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
          (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
            (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
              1 / 1000000)) := by
  have he84 : (3025 : ℝ) * 10 ^ 33 ≤ Real.exp 84 := exp_84_gt.le
  have hen84 : Real.exp (-84) ≤ 1 / ((3025 : ℝ) * 10 ^ 33) := exp_neg_84_lt.le
  have hpi : (31415 / 10000 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d4
    linarith
  have hmain :
      (99 / 100 : ℝ) * ((3025 : ℝ) * 10 ^ 33) *
            ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
          (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
            (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * (1 / ((3025 : ℝ) * 10 ^ 33)) +
              1 / 1000000) ≤
      (99 / 100 : ℝ) * Real.exp 84 *
            ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
          (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
            (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
              1 / 1000000) := by
    have ht1 :
        (99 / 100 : ℝ) * ((3025 : ℝ) * 10 ^ 33) *
            ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) ≤
        (99 / 100 : ℝ) * Real.exp 84 *
            ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by
      gcongr
    have ht2 :
        (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
            (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
              1 / 1000000) ≤
        (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
            (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * (1 / ((3025 : ℝ) * 10 ^ 33)) +
              1 / 1000000) := by
      gcongr
    linarith
  have hgam :
      ((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * (31415 / 10000 : ℝ) ≤
        (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 := by
    rw [gamma_half_sq j]
    gcongr
  have step : ∀ (c : ℝ),
      0 ≤ c →
      cleanCoeff j ≤ (Nat.choose 64 j : ℝ) *
        (((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * (31415 / 10000 : ℝ)) * c →
      c ≤ (99 / 100 : ℝ) * Real.exp 84 *
            ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
              (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
          (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
            (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
              1 / 1000000) →
      cleanCoeff j ≤
        (Nat.choose 64 j : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
          ((99 / 100 : ℝ) * Real.exp 84 *
              ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
                (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) -
            (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) / ((2 * j + 2).factorial : ℝ) *
              (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
                1 / 1000000)) := by
    intro c hc hle1 hle2
    calc
      cleanCoeff j ≤ (Nat.choose 64 j : ℝ) *
          (((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * (31415 / 10000 : ℝ)) * c := hle1
      _ ≤ (Nat.choose 64 j : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 * c := by
        gcongr
      _ ≤ _ := by
        gcongr
  apply step _ _ _ hmain
  · simp only [activeSet, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.factorial]
  · simp only [activeSet, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [cleanCoeff, Nat.choose, Nat.doubleFactorial, Nat.factorial]

private def Lsum (b : ℝ) : ℝ :=
  (((b ^ 8) ^ 8)⁻¹) * cleanCoeff 0 + (((b ^ 8) ^ 7 * b ^ 6)⁻¹) * cleanCoeff 1 +
  (((b ^ 8) ^ 7 * b ^ 4)⁻¹) * cleanCoeff 2 + (((b ^ 8) ^ 7 * b ^ 2)⁻¹) * cleanCoeff 3

private def Rsum (a : ℝ) : ℝ :=
  ((a ^ 8) ^ 6) * cleanCoeff 56 + ((a ^ 8) ^ 6 * a ^ 2) * cleanCoeff 57 +
  ((a ^ 8) ^ 6 * a ^ 4) * cleanCoeff 58 + ((a ^ 8) ^ 6 * a ^ 6) * cleanCoeff 59

private lemma left_eval_gt : (11 / 20 : ℝ) < Lsum (300 / 100) := by
  unfold Lsum cleanCoeff; norm_num

private lemma mid_eval_gt_1 : (11 / 20 : ℝ) < Lsum (303 / 100) + Rsum (300 / 100) := by
  unfold Lsum Rsum cleanCoeff; norm_num

private lemma mid_eval_gt_2 : (11 / 20 : ℝ) < Lsum (305 / 100) + Rsum (303 / 100) := by
  unfold Lsum Rsum cleanCoeff; norm_num

private lemma mid_eval_gt_3 : (11 / 20 : ℝ) < Lsum (307 / 100) + Rsum (305 / 100) := by
  unfold Lsum Rsum cleanCoeff; norm_num

private lemma mid_eval_gt_4 : (11 / 20 : ℝ) < Lsum (309 / 100) + Rsum (307 / 100) := by
  unfold Lsum Rsum cleanCoeff; norm_num

private lemma mid_eval_gt_5 : (11 / 20 : ℝ) < Lsum (311 / 100) + Rsum (309 / 100) := by
  unfold Lsum Rsum cleanCoeff; norm_num

private lemma mid_eval_gt_6 : (11 / 20 : ℝ) < Lsum (314 / 100) + Rsum (311 / 100) := by
  unfold Lsum Rsum cleanCoeff; norm_num

private lemma right_eval_gt : (11 / 20 : ℝ) < Rsum (314 / 100) := by
  unfold Rsum cleanCoeff; norm_num

lemma rho_sum_gt_eleven_twentieths {ρ : ℝ} (hρ : 0 < ρ) :
    (11 / 20 : ℝ) <
      ∑ j ∈ activeSet, ρ ^ (2 * (j : ℝ) - 64) * cleanCoeff j := by
  set Lρ :=
    ρ ^ (2 * ((0 : ℕ) : ℝ) - 64) * cleanCoeff 0 +
    ρ ^ (2 * ((1 : ℕ) : ℝ) - 64) * cleanCoeff 1 +
    ρ ^ (2 * ((2 : ℕ) : ℝ) - 64) * cleanCoeff 2 +
    ρ ^ (2 * ((3 : ℕ) : ℝ) - 64) * cleanCoeff 3
  set Rρ :=
    ρ ^ (2 * ((56 : ℕ) : ℝ) - 64) * cleanCoeff 56 +
    ρ ^ (2 * ((57 : ℕ) : ℝ) - 64) * cleanCoeff 57 +
    ρ ^ (2 * ((58 : ℕ) : ℝ) - 64) * cleanCoeff 58 +
    ρ ^ (2 * ((59 : ℕ) : ℝ) - 64) * cleanCoeff 59
  have hexpand : (∑ j ∈ activeSet, ρ ^ (2 * (j : ℝ) - 64) * cleanCoeff j) = Lρ + Rρ := by
    simp only [activeSet, Lρ, Rρ]
    norm_num
    ring
  rw [hexpand]
  have hnn : ∀ j : ℕ, 0 ≤ ρ ^ (2 * (j : ℝ) - 64) * cleanCoeff j := by
    intro j
    apply mul_nonneg (Real.rpow_pos_of_pos hρ _).le
    unfold cleanCoeff
    split_ifs <;> positivity
  have hL_nn : 0 ≤ Lρ := by linarith [hnn 0, hnn 1, hnn 2, hnn 3]
  have hR_nn : 0 ≤ Rρ := by linarith [hnn 56, hnn 57, hnn 58, hnn 59]
  have hL : ∀ b : ℝ, ρ ≤ b → Lsum b ≤ Lρ := by
    intro b hb
    have hL_eq : Lsum b = (b ^ 64)⁻¹ * cleanCoeff 0 + (b ^ 62)⁻¹ * cleanCoeff 1 +
        (b ^ 60)⁻¹ * cleanCoeff 2 + (b ^ 58)⁻¹ * cleanCoeff 3 := by
      unfold Lsum
      rw [show (b ^ 8) ^ 8 = b ^ 64 by ring, show (b ^ 8) ^ 7 * b ^ 6 = b ^ 62 by ring,
        show (b ^ 8) ^ 7 * b ^ 4 = b ^ 60 by ring, show (b ^ 8) ^ 7 * b ^ 2 = b ^ 58 by ring]
    rw [hL_eq]
    have h0 := mul_le_mul_of_nonneg_right (wjDef_left_antitone hρ hb (j := 0) (by omega))
      (show 0 ≤ cleanCoeff 0 by unfold cleanCoeff; norm_num)
    have h1 := mul_le_mul_of_nonneg_right (wjDef_left_antitone hρ hb (j := 1) (by omega))
      (show 0 ≤ cleanCoeff 1 by unfold cleanCoeff; norm_num)
    have h2 := mul_le_mul_of_nonneg_right (wjDef_left_antitone hρ hb (j := 2) (by omega))
      (show 0 ≤ cleanCoeff 2 by unfold cleanCoeff; norm_num)
    have h3 := mul_le_mul_of_nonneg_right (wjDef_left_antitone hρ hb (j := 3) (by omega))
      (show 0 ≤ cleanCoeff 3 by unfold cleanCoeff; norm_num)
    dsimp only [Lρ]
    linarith
  have hR : ∀ a : ℝ, 0 < a → a ≤ ρ → Rsum a ≤ Rρ := by
    intro a ha hle
    have hR_eq : Rsum a = a ^ 48 * cleanCoeff 56 + a ^ 50 * cleanCoeff 57 +
        a ^ 52 * cleanCoeff 58 + a ^ 54 * cleanCoeff 59 := by
      unfold Rsum
      ring
    rw [hR_eq]
    have h56 : a ^ 48 * cleanCoeff 56 ≤ ρ ^ (2 * ((56 : ℕ) : ℝ) - 64) * cleanCoeff 56 := by
      have h := mul_le_mul_of_nonneg_right (wjDef_right_monotone ha hle (j := 56) (by omega))
        (show 0 ≤ cleanCoeff 56 by unfold cleanCoeff; norm_num)
      exact h
    have h57 : a ^ 50 * cleanCoeff 57 ≤ ρ ^ (2 * ((57 : ℕ) : ℝ) - 64) * cleanCoeff 57 := by
      have h := mul_le_mul_of_nonneg_right (wjDef_right_monotone ha hle (j := 57) (by omega))
        (show 0 ≤ cleanCoeff 57 by unfold cleanCoeff; norm_num)
      exact h
    have h58 : a ^ 52 * cleanCoeff 58 ≤ ρ ^ (2 * ((58 : ℕ) : ℝ) - 64) * cleanCoeff 58 := by
      have h := mul_le_mul_of_nonneg_right (wjDef_right_monotone ha hle (j := 58) (by omega))
        (show 0 ≤ cleanCoeff 58 by unfold cleanCoeff; norm_num)
      exact h
    have h59 : a ^ 54 * cleanCoeff 59 ≤ ρ ^ (2 * ((59 : ℕ) : ℝ) - 64) * cleanCoeff 59 := by
      have h := mul_le_mul_of_nonneg_right (wjDef_right_monotone ha hle (j := 59) (by omega))
        (show 0 ≤ cleanCoeff 59 by unfold cleanCoeff; norm_num)
      exact h
    dsimp only [Rρ]
    linarith
  by_cases h1 : ρ ≤ 300 / 100
  · exact lt_of_lt_of_le left_eval_gt (le_trans (hL (300 / 100) h1) (le_add_of_nonneg_right hR_nn))
  push Not at h1
  by_cases h2 : ρ ≤ 303 / 100
  · exact lt_of_lt_of_le mid_eval_gt_1
      (add_le_add (hL (303 / 100) h2) (hR (300 / 100) (by norm_num) h1.le))
  push Not at h2
  by_cases h3 : ρ ≤ 305 / 100
  · exact lt_of_lt_of_le mid_eval_gt_2
      (add_le_add (hL (305 / 100) h3) (hR (303 / 100) (by norm_num) h2.le))
  push Not at h3
  by_cases h4 : ρ ≤ 307 / 100
  · exact lt_of_lt_of_le mid_eval_gt_3
      (add_le_add (hL (307 / 100) h4) (hR (305 / 100) (by norm_num) h3.le))
  push Not at h4
  by_cases h5 : ρ ≤ 309 / 100
  · exact lt_of_lt_of_le mid_eval_gt_4
      (add_le_add (hL (309 / 100) h5) (hR (307 / 100) (by norm_num) h4.le))
  push Not at h5
  by_cases h6 : ρ ≤ 311 / 100
  · exact lt_of_lt_of_le mid_eval_gt_5
      (add_le_add (hL (311 / 100) h6) (hR (309 / 100) (by norm_num) h5.le))
  push Not at h6
  by_cases h7 : ρ ≤ 314 / 100
  · exact lt_of_lt_of_le mid_eval_gt_6
      (add_le_add (hL (314 / 100) h7) (hR (311 / 100) (by norm_num) h6.le))
  push Not at h7
  exact lt_of_lt_of_le right_eval_gt
    (le_trans (hR (314 / 100) (by norm_num) h7.le) (le_add_of_nonneg_left hL_nn))

end
end RefuteMatchingBudget
