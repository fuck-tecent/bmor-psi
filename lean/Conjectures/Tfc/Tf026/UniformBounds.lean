import Conjectures.Tfc.Tf026.UniformBoundsPart2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Module A (Final) for TF026: Uniform Riesz equicontinuity, compactness in `X_σ`, and limit passage

Exports the full Section 1-3 interface (re-exporting `UniformBoundsPart1` and `UniformBoundsPart2`):
- `riesz_uniform_equicontinuous` and `riesz_potential_continuous`;
- `riesz_weighted_compactness`: Arzela-Ascoli compactness in `X_σ` (`0 < σ < N - 2`) and global
  uniform norm for radial Riesz potentials with varying `α_j ∈ [α₀, 2]`;
- `riesz_potential_pass` (a.e. pointwise source convergence) and `riesz_potential_pass_L1`
  (`L^1` source convergence) as `α_j → 2`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TF026

open TfcTf000

/-! ### Section 3d: Uniform local equicontinuity, Arzela-Ascoli compactness, and limit passage -/

private lemma rpow_neg_lipschitz {m r t₁ t₂ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (ht₁ : r ≤ t₁) (ht₂ : r ≤ t₂) :
    |t₁ ^ (-m) - t₂ ^ (-m)| ≤ m * r ^ (-m - 1) * |t₁ - t₂| := by
  by_cases heq : t₁ = t₂
  · subst heq; simp
  · have hlt : min t₁ t₂ < max t₁ t₂ := by
      rcases lt_or_gt_of_ne heq with h | h
      · rwa [min_eq_left h.le, max_eq_right h.le]
      · rwa [min_eq_right h.le, max_eq_left h.le]
    have hmin_r : r ≤ min t₁ t₂ := le_min ht₁ ht₂
    have hc : ContinuousOn (fun t : ℝ => t ^ (-m)) (Set.Icc (min t₁ t₂) (max t₁ t₂)) := fun t ht =>
      (Real.continuousAt_rpow_const t (-m)
        (Or.inl (hr.trans_le (hmin_r.trans ht.1)).ne')).continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo (min t₁ t₂) (max t₁ t₂),
        HasDerivAt (fun s : ℝ => s ^ (-m)) ((-m) * t ^ (-m - 1)) t := fun t ht =>
      Real.hasDerivAt_rpow_const (p := -m) (Or.inl (hr.trans_le (hmin_r.trans ht.1.le)).ne')
    obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ (-m))
      (fun s : ℝ => (-m) * s ^ (-m - 1)) hlt hc hd
    have hξ_r : r ≤ ξ := hmin_r.trans hξ_mem.1.le
    have hdiff_mm : (max t₁ t₂) ^ (-m) - (min t₁ t₂) ^ (-m) =
        ((-m) * ξ ^ (-m - 1)) * (max t₁ t₂ - min t₁ t₂) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      linarith
    have habs_eq : |t₁ ^ (-m) - t₂ ^ (-m)| = |(max t₁ t₂) ^ (-m) - (min t₁ t₂) ^ (-m)| := by
      rcases le_total t₁ t₂ with h | h
      · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
      · rw [max_eq_left h, min_eq_right h]
    have habs_t : max t₁ t₂ - min t₁ t₂ = |t₁ - t₂| := by
      rcases le_total t₁ t₂ with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [habs_eq, hdiff_mm, habs_t, abs_mul, abs_mul, abs_neg, abs_of_pos hm,
      abs_of_pos (Real.rpow_pos_of_pos (hr.trans_le hξ_r) _), abs_abs]
    have hξ_le : ξ ^ (-m - 1) ≤ r ^ (-m - 1) :=
      Real.rpow_le_rpow_of_nonpos hr hξ_r (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hm.le) (abs_nonneg _)

private lemma equicont_near_part {N : ℕ} {α₀ α β C_f c_max r : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα1 : α₀ ≤ α) (hα2 : α ≤ 2) (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    (hc_le : rieszConstant N α ≤ c_max) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 3)
    {f : Space N → ℝ} (hf_bd : ∀ y : Space N, |f y| ≤ C_f * decay β y)
    {x₁ x₂ : Space N} (hdist_r : ‖x₁ - x₂‖ < r)
    (hsub_int : Integrable (fun y : Space N =>
      (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y) (lebesgue N)) :
    |∫ y in Metric.ball x₁ (2 * r),
        (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| ≤
      (c_max * sphereArea N / α₀) * C_f * ((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) * r ^ α₀ := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hsp : 0 < sphereArea N := sphereArea_pos hN1
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg N).trans hβ.le
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hc_pos : 0 < rieszConstant N α := rieszConstant_pos hα_pos hα_ltN
  have hc_max_nn : 0 ≤ c_max := hc_pos.le.trans hc_le
  let B : Set (Space N) := Metric.ball x₁ (2 * r)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_sub : B ⊆ Metric.ball x₂ (3 * r) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have htri : ‖y - x₂‖ ≤ ‖y - x₁‖ + ‖x₁ - x₂‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x₁) (x₁ - x₂)
    linarith
  have hshift1 := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN (by positivity : 0 < 2 * r) x₁
  have hshift2 := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN (by positivity : 0 < 3 * r) x₂
  have hfC : ∀ y : Space N, |f y| ≤ C_f := fun y => (hf_bd y).trans (by
    calc C_f * decay β y ≤ C_f * 1 := mul_le_mul_of_nonneg_left (decay_le_one hβ0 y) hCf
      _ = C_f := mul_one C_f)
  have hdom_int : IntegrableOn (fun y : Space N =>
      C_f * rieszKernel N α (x₁ - y) + C_f * rieszKernel N α (x₂ - y)) B (lebesgue N) :=
    (hshift1.1.const_mul C_f).add ((hshift2.1.mono_set hB_sub).const_mul C_f)
  have h1 : |∫ y in B, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| ≤
      C_f * (∫ y in Metric.ball x₁ (2 * r), rieszKernel N α (x₁ - y) ∂lebesgue N) +
      C_f * (∫ y in Metric.ball x₂ (3 * r), rieszKernel N α (x₂ - y) ∂lebesgue N) := by
    calc
      |∫ y in B, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N|
          ≤ ∫ y in B, |(rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y| ∂lebesgue N :=
            abs_integral_le_integral_abs
      _ ≤ ∫ y in B, (C_f * rieszKernel N α (x₁ - y) + C_f * rieszKernel N α (x₂ - y)) ∂lebesgue N := by
            refine setIntegral_mono_on hsub_int.norm.integrableOn hdom_int hB_meas fun y _ => ?_
            rw [abs_mul]
            have hk1 : 0 ≤ rieszKernel N α (x₁ - y) := rieszKernel_nonneg hα_pos hα_ltN _
            have hk2 : 0 ≤ rieszKernel N α (x₂ - y) := rieszKernel_nonneg hα_pos hα_ltN _
            have hsub_le : |rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)| ≤
                rieszKernel N α (x₁ - y) + rieszKernel N α (x₂ - y) := by
              calc
                |rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)|
                    ≤ |rieszKernel N α (x₁ - y)| + |rieszKernel N α (x₂ - y)| := abs_sub _ _
                _ = rieszKernel N α (x₁ - y) + rieszKernel N α (x₂ - y) := by
                      rw [abs_of_nonneg hk1, abs_of_nonneg hk2]
            calc
              |rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)| * |f y|
                  ≤ (rieszKernel N α (x₁ - y) + rieszKernel N α (x₂ - y)) * C_f :=
                    mul_le_mul hsub_le (hfC y) (abs_nonneg _) (by linarith)
              _ = C_f * rieszKernel N α (x₁ - y) + C_f * rieszKernel N α (x₂ - y) := by ring
      _ = C_f * (∫ y in B, rieszKernel N α (x₁ - y) ∂lebesgue N) +
            C_f * (∫ y in B, rieszKernel N α (x₂ - y) ∂lebesgue N) := by
            rw [integral_add (hshift1.1.const_mul C_f) ((hshift2.1.mono_set hB_sub).const_mul C_f),
              integral_const_mul, integral_const_mul]
      _ ≤ C_f * (∫ y in Metric.ball x₁ (2 * r), rieszKernel N α (x₁ - y) ∂lebesgue N) +
            C_f * (∫ y in Metric.ball x₂ (3 * r), rieszKernel N α (x₂ - y) ∂lebesgue N) := by
            have hmono2 := setIntegral_mono_set hshift2.1
              (Eventually.of_forall fun y => rieszKernel_nonneg hα_pos hα_ltN _)
              (Eventually.of_forall fun y hy => hB_sub hy)
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono2 hCf)
  rw [hshift1.2, hshift2.2] at h1
  have h2r_le : (2 * r) ^ α ≤ (2 : ℝ) ^ α₀ * r ^ α₀ := by
    calc
      (2 * r) ^ α ≤ (2 * r) ^ α₀ :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hα1
      _ = (2 : ℝ) ^ α₀ * r ^ α₀ := Real.mul_rpow (by norm_num) hr_pos.le
  have h3r_le : (3 * r) ^ α ≤ (3 : ℝ) ^ α₀ * r ^ α₀ := by
    calc
      (3 * r) ^ α ≤ (3 * r) ^ α₀ :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hα1
      _ = (3 : ℝ) ^ α₀ * r ^ α₀ := Real.mul_rpow (by norm_num) hr_pos.le
  have hcoeff_le : rieszConstant N α * sphereArea N / α ≤ c_max * sphereArea N / α₀ :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc_le hsp.le) hα₀ hα1
  have hsum_r : (2 * r) ^ α + (3 * r) ^ α ≤ ((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) * r ^ α₀ := by
    calc
      (2 * r) ^ α + (3 * r) ^ α ≤ (2 : ℝ) ^ α₀ * r ^ α₀ + (3 : ℝ) ^ α₀ * r ^ α₀ := by
        exact add_le_add h2r_le h3r_le
      _ = ((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) * r ^ α₀ := by ring
  calc
    |∫ y in B, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N|
        ≤ (rieszConstant N α * sphereArea N / α) * C_f * ((2 * r) ^ α + (3 * r) ^ α) :=
          h1.trans_eq (by ring)
    _ ≤ (c_max * sphereArea N / α₀) * C_f * (((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) * r ^ α₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_le hCf) hsum_r
            (by positivity) (by positivity)
    _ = (c_max * sphereArea N / α₀) * C_f * ((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) * r ^ α₀ := by ring

private lemma equicont_far_part {N : ℕ} {α₀ α β C_f c_max r : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα1 : α₀ ≤ α) (hα2 : α ≤ 2) (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    (hc_max : 0 < c_max) (hc_le : rieszConstant N α ≤ c_max) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 3)
    {f : Space N → ℝ} (hf_bd : ∀ y : Space N, |f y| ≤ C_f * decay β y)
    {x₁ x₂ : Space N} (hdist_r : ‖x₁ - x₂‖ < r)
    (hsub_int : Integrable (fun y : Space N =>
      (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y) (lebesgue N)) :
    |∫ y in (Metric.ball x₁ (2 * r))ᶜ,
        (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| ≤
      (c_max * (N : ℝ) * r ^ (-(N : ℝ) - 1) * (C_f * ∫ y : Space N, decay β y ∂lebesgue N)) *
        ‖x₁ - x₂‖ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hc_pos : 0 < rieszConstant N α := rieszConstant_pos hα_pos hα_ltN
  have hI_dec : Integrable (decay (N := N) β) (lebesgue N) := decay_integrable hβ
  let m : ℝ := (N : ℝ) - α
  have hm : 0 < m := sub_pos.mpr hα_ltN
  have hr_exp : r ^ (-m - 1) ≤ r ^ (-(N : ℝ) - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) (by dsimp only [m]; linarith)
  let c_lip : ℝ := c_max * (N : ℝ) * r ^ (-(N : ℝ) - 1) * ‖x₁ - x₂‖ * C_f
  have hclip_nn : 0 ≤ c_lip := by dsimp only [c_lip]; positivity
  calc
    |∫ y in (Metric.ball x₁ (2 * r))ᶜ,
        (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N|
        ≤ ∫ y in (Metric.ball x₁ (2 * r))ᶜ,
            |(rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y| ∂lebesgue N :=
          abs_integral_le_integral_abs
    _ ≤ ∫ y in (Metric.ball x₁ (2 * r))ᶜ, c_lip * decay β y ∂lebesgue N := by
          refine setIntegral_mono_on hsub_int.norm.integrableOn
            (hI_dec.const_mul c_lip).integrableOn Metric.isOpen_ball.measurableSet.compl fun y hy => ?_
          have h1_ge : 2 * r ≤ ‖x₁ - y‖ := by
            simpa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
          have h2_ge : r ≤ ‖x₂ - y‖ := by
            have htri : ‖x₁ - y‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x₁ - x₂) (x₂ - y)
            linarith
          have h1_ne : x₁ - y ≠ 0 := by intro h0; rw [h0, norm_zero] at h1_ge; linarith
          have h2_ne : x₂ - y ≠ 0 := by intro h0; rw [h0, norm_zero] at h2_ge; linarith
          rw [rieszKernel_eq_of_ne_zero N α h1_ne, rieszKernel_eq_of_ne_zero N α h2_ne,
            show α - (N : ℝ) = -m by dsimp only [m]; ring, ← mul_sub, abs_mul, abs_mul,
            abs_of_pos hc_pos]
          have hlip := rpow_neg_lipschitz (t₁ := ‖x₁ - y‖) (t₂ := ‖x₂ - y‖) hm hr_pos
            (by linarith : r ≤ ‖x₁ - y‖) h2_ge
          have hnorm_diff : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
            simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
          have hlip' : |‖x₁ - y‖ ^ (-m) - ‖x₂ - y‖ ^ (-m)| ≤
              (N : ℝ) * r ^ (-(N : ℝ) - 1) * ‖x₁ - x₂‖ := by
            have hmN : m ≤ (N : ℝ) := by dsimp only [m]; linarith
            calc
              |‖x₁ - y‖ ^ (-m) - ‖x₂ - y‖ ^ (-m)|
                  ≤ m * r ^ (-m - 1) * ‖x₁ - x₂‖ :=
                    hlip.trans (mul_le_mul_of_nonneg_left hnorm_diff (mul_nonneg hm.le (Real.rpow_nonneg hr_pos.le _)))
              _ ≤ (N : ℝ) * r ^ (-(N : ℝ) - 1) * ‖x₁ - x₂‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul hmN hr_exp (Real.rpow_nonneg hr_pos.le _) hNr.le) (norm_nonneg _)
          calc
            rieszConstant N α * |‖x₁ - y‖ ^ (-m) - ‖x₂ - y‖ ^ (-m)| * |f y|
                ≤ (c_max * ((N : ℝ) * r ^ (-(N : ℝ) - 1) * ‖x₁ - x₂‖)) * (C_f * decay β y) :=
                  mul_le_mul (mul_le_mul hc_le hlip' (abs_nonneg _) hc_max.le) (hf_bd y)
                    (abs_nonneg _)
                    (mul_nonneg hc_max.le
                      (mul_nonneg (mul_nonneg hNr.le (Real.rpow_nonneg hr_pos.le _)) (norm_nonneg _)))
            _ = c_lip * decay β y := by dsimp only [c_lip]; ring
    _ ≤ ∫ y : Space N, c_lip * decay β y ∂lebesgue N :=
          setIntegral_le_integral (hI_dec.const_mul c_lip)
            (Eventually.of_forall fun y => mul_nonneg hclip_nn (decay_nonneg β y))
    _ = (c_max * (N : ℝ) * r ^ (-(N : ℝ) - 1) * (C_f * ∫ y : Space N, decay β y ∂lebesgue N)) *
          ‖x₁ - x₂‖ := by
          rw [integral_const_mul]; dsimp only [c_lip]; ring

theorem riesz_uniform_equicontinuous {N : ℕ} {α₀ β C_f : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, α₀ ≤ α → α ≤ 2 →
        ∀ f : Space N → ℝ, AEStronglyMeasurable f (lebesgue N) →
          (∀ y : Space N, |f y| ≤ C_f * decay β y) →
          ∀ x₁ x₂ : Space N, ‖x₁ - x₂‖ < δ →
            |TfcTf000.SmallSetInteraction.densityPotential N α f x₁ -
              TfcTf000.SmallSetInteraction.densityPotential N α f x₂| < ε := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hsp : 0 < sphereArea N := sphereArea_pos hN1
  let I_dec : ℝ := ∫ y : Space N, decay β y ∂lebesgue N
  have hI_dec_nn : 0 ≤ I_dec := integral_nonneg fun y => decay_nonneg β y
  intro ε hε
  let K_near : ℝ := (c_max * sphereArea N / α₀) * C_f * ((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) + 1
  have hK_near_pos : 0 < K_near := by dsimp only [K_near]; positivity
  let r : ℝ := min (1 / 3) ((ε / (2 * K_near)) ^ (1 / α₀))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le : r ≤ 1 / 3 := min_le_left _ _
  have hr_pow : r ^ α₀ ≤ ε / (2 * K_near) := by
    have h1 : r ≤ (ε / (2 * K_near)) ^ (1 / α₀) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hr_pos.le h1 hα₀.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one] at h2
  let K_far : ℝ := c_max * (N : ℝ) * r ^ (-(N : ℝ) - 1) * (C_f * I_dec) + 1
  have hK_far_pos : 0 < K_far := by dsimp only [K_far]; positivity
  let δ : ℝ := min r (ε / (2 * K_far))
  have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
  refine ⟨δ, hδ_pos, fun α hα1 hα2 f hf_meas hf_bd x₁ x₂ hdist => ?_⟩
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hc_le : rieszConstant N α ≤ c_max := (hcb α ⟨hα1, hα2⟩).2
  have hdist_r : ‖x₁ - x₂‖ < r := hdist.trans_le (min_le_left _ _)
  have hdist_far : ‖x₁ - x₂‖ < ε / (2 * K_far) := hdist.trans_le (min_le_right _ _)
  have hint1 := rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ hCf hf_meas hf_bd x₁
  have hint2 := rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ hCf hf_meas hf_bd x₂
  have hsub_int : Integrable (fun y : Space N =>
      (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y) (lebesgue N) := by
    refine (hint1.sub hint2).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  unfold TfcTf000.SmallSetInteraction.densityPotential
  have hdiff_eq : (∫ y : Space N, rieszKernel N α (x₁ - y) * f y ∂lebesgue N) -
      (∫ y : Space N, rieszKernel N α (x₂ - y) * f y ∂lebesgue N) =
      ∫ y : Space N, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N := by
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  let B : Set (Space N) := Metric.ball x₁ (2 * r)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [hdiff_eq, ← integral_add_compl hB_meas hsub_int]
  have hnear_le := equicont_near_part hN hα₀ hα1 hα2 hβ hCf hc_le hr_pos hr_le hf_bd hdist_r hsub_int
  have hnear : |∫ y in B, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| <
      ε / 2 := by
    have hlt : (c_max * sphereArea N / α₀) * C_f * ((2 : ℝ) ^ α₀ + (3 : ℝ) ^ α₀) * r ^ α₀ <
        K_near * r ^ α₀ :=
      mul_lt_mul_of_pos_right (by dsimp only [K_near]; linarith) (Real.rpow_pos_of_pos hr_pos α₀)
    have hle_half : K_near * r ^ α₀ ≤ ε / 2 := by
      calc
        K_near * r ^ α₀ ≤ K_near * (ε / (2 * K_near)) :=
          mul_le_mul_of_nonneg_left hr_pow hK_near_pos.le
        _ = ε / 2 := by field_simp [hK_near_pos.ne']
    exact (hnear_le.trans_lt hlt).trans_le hle_half
  have hfar_le := equicont_far_part hN hα₀ hα1 hα2 hβ hCf hc_max hc_le hr_pos hr_le hf_bd hdist_r hsub_int
  have hfar : |∫ y in Bᶜ, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| <
      ε / 2 := by
    calc
      |∫ y in Bᶜ, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N|
          ≤ (c_max * (N : ℝ) * r ^ (-(N : ℝ) - 1) * (C_f * I_dec)) * ‖x₁ - x₂‖ := hfar_le
      _ ≤ K_far * ‖x₁ - x₂‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_far]; linarith) (norm_nonneg _)
      _ < K_far * (ε / (2 * K_far)) := mul_lt_mul_of_pos_left hdist_far hK_far_pos
      _ = ε / 2 := by field_simp [hK_far_pos.ne']
  calc
    |(∫ y in B, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N) +
        (∫ y in Bᶜ, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N)|
        ≤ |∫ y in B, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| +
            |∫ y in Bᶜ, (rieszKernel N α (x₁ - y) - rieszKernel N α (x₂ - y)) * f y ∂lebesgue N| :=
          abs_add_le _ _
    _ < ε / 2 + ε / 2 := by exact add_lt_add hnear hfar
    _ = ε := add_halves ε

theorem riesz_potential_continuous {N : ℕ} {α₀ α β C_f : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hα1 : α₀ ≤ α) (hα2 : α ≤ 2)
    (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    {f : Space N → ℝ} (hf_meas : AEStronglyMeasurable f (lebesgue N))
    (hf_bd : ∀ y : Space N, |f y| ≤ C_f * decay β y) :
    Continuous (TfcTf000.SmallSetInteraction.densityPotential N α f) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨δ, hδ, heq⟩ := riesz_uniform_equicontinuous hN hα₀ hα₀2 hβ hCf ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [Real.dist_eq]
  exact heq α hα1 hα2 f hf_meas hf_bd x x₀ (by simpa [dist_eq_norm] using hx)

theorem riesz_weighted_compactness {N : ℕ} {α₀ σ β C_f : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    (α_seq : ℕ → ℝ) (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (f_seq : ℕ → Space N → ℝ) (hf_meas : ∀ j, AEStronglyMeasurable (f_seq j) (lebesgue N))
    (hf_rad : ∀ j x y, ‖x‖ = ‖y‖ → f_seq j x = f_seq j y)
    (hf_bd : ∀ j y, |f_seq j y| ≤ C_f * decay β y) :
    let V_seq : ℕ → Space N → ℝ :=
      fun j => TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j)
    ∃ (C : ℝ) (φ : ℕ → ℕ) (V : Space N → ℝ),
      0 < C ∧
      StrictMono φ ∧
      Continuous V ∧
      (∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y) ∧
      (∀ j, Continuous (V_seq j)) ∧
      (∀ (j : ℕ) (x y : Space N), ‖x‖ = ‖y‖ → V_seq j x = V_seq j y) ∧
      (∀ (j : ℕ) (x : Space N), |V_seq j x| ≤ C * decay ((N : ℝ) - 2) x) ∧
      (∀ x : Space N, |V x| ≤ C * decay ((N : ℝ) - 2) x) ∧
      Tendsto (fun j => ⨆ x : Space N, (1 + ‖x‖) ^ σ * |V_seq (φ j) x - V x|) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
        (1 + ‖x‖) ^ σ * |V_seq (φ j) x - V x| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N, |V_seq (φ j) x - V x| < ε) ∧
      (∀ x : Space N, Tendsto (fun j => V_seq (φ j) x) atTop (𝓝 (V x))) := by
  dsimp only
  let V_seq : ℕ → Space N → ℝ :=
    fun j => TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j)
  obtain ⟨C_3, hC3_pos, h3reg⟩ := riesz_three_region_bound hN hα₀ hα₀2 hβ
  let C : ℝ := C_3 * C_f + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hV_cont : ∀ j, Continuous (V_seq j) := fun j =>
    riesz_potential_continuous hN hα₀ hα₀2 (hα_mem j).1 (hα_mem j).2 hβ hCf (hf_meas j) (hf_bd j)
  have hV_rad : ∀ (j : ℕ) (x y : Space N), ‖x‖ = ‖y‖ → V_seq j x = V_seq j y := fun j =>
    densityPotential_radial (f_seq j) (hf_rad j)
  have hV_bd : ∀ (j : ℕ) (x : Space N), |V_seq j x| ≤ C * decay ((N : ℝ) - 2) x := fun j x =>
    ((h3reg (α_seq j) (hα_mem j).1 (hα_mem j).2 C_f hCf (f_seq j) (hf_meas j) (hf_bd j) x).2).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (decay_nonneg _ x))
  have hV_sup : ∀ (j : ℕ) (x : Space N), |V_seq j x| ≤ C := fun j x =>
    (hV_bd j x).trans (by
      have hm0 : 0 ≤ (N : ℝ) - 2 := by linarith
      calc C * decay ((N : ℝ) - 2) x ≤ C * 1 := mul_le_mul_of_nonneg_left (decay_le_one hm0 x) hC_pos.le
        _ = C := mul_one C)
  let e₁ : Space N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  -- Compactify [0, ∞) onto I := [0, 1] via u = r / (1 + r), r = u / (1 - u)
  let I := Set.Icc (0 : ℝ) 1
  let G_val : ℕ → I → ℝ := fun j u =>
    if u.1 < 1 then
      (1 + u.1 / (1 - u.1)) ^ σ * V_seq j ((u.1 / (1 - u.1)) • e₁)
    else 0
  have hgap : 0 < (N : ℝ) - 2 - σ := sub_pos.mpr hσm
  have hG_tail : ∀ j : ℕ, ∀ u : I, u.1 < 1 →
      |G_val j u| ≤ C * (1 - u.1) ^ ((N : ℝ) - 2 - σ) := by
    intro j u hu_lt
    have h1u : 0 < 1 - u.1 := sub_pos.mpr hu_lt
    have hr_nn : 0 ≤ u.1 / (1 - u.1) := div_nonneg u.2.1 h1u.le
    have h1r : 1 + u.1 / (1 - u.1) = (1 - u.1)⁻¹ := by field_simp [h1u.ne']; ring
    have hnorm : ‖(u.1 / (1 - u.1)) • e₁‖ = u.1 / (1 - u.1) := by
      rw [norm_smul, Real.norm_of_nonneg hr_nn, he₁, mul_one]
    have hbd := hV_bd j ((u.1 / (1 - u.1)) • e₁)
    unfold decay at hbd
    rw [hnorm, h1r] at hbd
    dsimp only [G_val]
    simp only [hu_lt, ↓reduceIte, h1r, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr h1u) σ)]
    calc
      (1 - u.1)⁻¹ ^ σ * |V_seq j ((u.1 / (1 - u.1)) • e₁)|
          ≤ (1 - u.1)⁻¹ ^ σ * (C * (1 - u.1)⁻¹ ^ (-((N : ℝ) - 2))) :=
            mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (inv_pos.mpr h1u).le σ)
      _ = C * ((1 - u.1)⁻¹ ^ σ * (1 - u.1)⁻¹ ^ (-((N : ℝ) - 2))) := by ring
      _ = C * (1 - u.1)⁻¹ ^ (-((N : ℝ) - 2 - σ)) := by
            rw [← Real.rpow_add (inv_pos.mpr h1u)]; congr 2; ring
      _ = C * (1 - u.1) ^ ((N : ℝ) - 2 - σ) := by
            rw [Real.inv_rpow h1u.le, Real.rpow_neg h1u.le, inv_inv]
  have hG_bd : ∀ j : ℕ, ∀ u : I, G_val j u ∈ Set.Icc (-C) C := by
    intro j u
    rw [Set.mem_Icc, ← abs_le]
    rcases lt_or_eq_of_le u.2.2 with hu_lt | hu_eq
    · have h1u_le1 : 1 - u.1 ≤ 1 := by linarith [u.2.1]
      have h1u_nn : 0 ≤ 1 - u.1 := sub_nonneg.mpr u.2.2
      calc
        |G_val j u| ≤ C * (1 - u.1) ^ ((N : ℝ) - 2 - σ) := hG_tail j u hu_lt
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one h1u_nn h1u_le1 hgap.le) hC_pos.le
        _ = C := mul_one C
    · dsimp only [G_val]
      simp [hu_eq, hC_pos.le]
  have hG_equi : ∀ u₀ : I, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : I, dist u u₀ < δ → ∀ j : ℕ, |G_val j u - G_val j u₀| < ε := by
    intro u₀ ε hε
    rcases lt_or_eq_of_le u₀.2.2 with hu₀_lt | hu₀_eq
    · -- Interior point u₀ < 1
      let r₀ : ℝ := (1 - u₀.1) / 2
      have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
      let M_wt : ℝ := (1 / r₀) ^ σ
      have hM_wt_pos : 0 < M_wt := Real.rpow_pos_of_pos (by positivity) _
      obtain ⟨δ_v, hδ_v_pos, hδ_v⟩ :=
        riesz_uniform_equicontinuous hN hα₀ hα₀2 hβ hCf (ε / (2 * M_wt)) (by positivity)
      have ht_cont : ContinuousAt (fun t : ℝ => t / (1 - t)) u₀.1 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hu₀_lt.ne')
      have hwt_cont : ContinuousAt (fun t : ℝ => (1 + t / (1 - t)) ^ σ) u₀.1 :=
        (continuousAt_const.add ht_cont).rpow_const
          (Or.inl (show (0 : ℝ) < 1 + u₀.1 / (1 - u₀.1) by
            have : 0 ≤ u₀.1 / (1 - u₀.1) := div_nonneg u₀.2.1 (sub_pos.mpr hu₀_lt).le
            linarith).ne')
      obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := Metric.continuousAt_iff.mp ht_cont δ_v hδ_v_pos
      obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ :=
        Metric.continuousAt_iff.mp hwt_cont (ε / (2 * C)) (by positivity)
      refine ⟨min r₀ (min δ_t δ_w), lt_min hr₀_pos (lt_min hδ_t_pos hδ_w_pos), fun u hu j => ?_⟩
      have hu_r₀ : |u.1 - u₀.1| < r₀ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hu.trans_le (min_le_left _ _)
      have hu_lt : u.1 < 1 := by dsimp only [r₀] at hu_r₀; linarith [(abs_lt.mp hu_r₀).2]
      have hu_t : |u.1 / (1 - u.1) - u₀.1 / (1 - u₀.1)| < δ_v := by
        have h := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        simpa [Real.dist_eq] using hδ_t (by simpa [Subtype.dist_eq] using h)
      have hu_w : |(1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ| < ε / (2 * C) := by
        have h := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [Real.dist_eq] using hδ_w (by simpa [Subtype.dist_eq] using h)
      have h1u_ge : r₀ < 1 - u.1 := by dsimp only [r₀] at hu_r₀ ⊢; linarith [(abs_lt.mp hu_r₀).2]
      have hwt_le : (1 + u.1 / (1 - u.1)) ^ σ ≤ M_wt := by
        have h1u_pos : 0 < 1 - u.1 := hr₀_pos.trans h1u_ge
        have h1eq : 1 + u.1 / (1 - u.1) = 1 / (1 - u.1) := by field_simp [h1u_pos.ne']; ring
        rw [h1eq]
        exact Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hr₀_pos h1u_ge.le) hσ0.le
      let x := (u.1 / (1 - u.1)) • e₁
      let x₀ := (u₀.1 / (1 - u₀.1)) • e₁
      have hxx₀ : ‖x - x₀‖ < δ_v := by
        dsimp only [x, x₀]; rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₁, mul_one]; exact hu_t
      have hV_diff : |V_seq j x - V_seq j x₀| < ε / (2 * M_wt) :=
        hδ_v (α_seq j) (hα_mem j).1 (hα_mem j).2 (f_seq j) (hf_meas j) (hf_bd j) x x₀ hxx₀
      dsimp only [G_val]
      simp only [hu_lt, hu₀_lt, ↓reduceIte]
      have hsplit : (1 + u.1 / (1 - u.1)) ^ σ * V_seq j x - (1 + u₀.1 / (1 - u₀.1)) ^ σ * V_seq j x₀ =
          (1 + u.1 / (1 - u.1)) ^ σ * (V_seq j x - V_seq j x₀) +
          ((1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ) * V_seq j x₀ := by ring
      have hwt_pos : 0 < (1 + u.1 / (1 - u.1)) ^ σ :=
        Real.rpow_pos_of_pos (by have : 0 ≤ u.1 / (1 - u.1) := div_nonneg u.2.1 (sub_pos.mpr hu_lt).le; linarith) σ
      change |(1 + u.1 / (1 - u.1)) ^ σ * V_seq j x - (1 + u₀.1 / (1 - u₀.1)) ^ σ * V_seq j x₀| < ε
      rw [hsplit]
      have hterm1 : (1 + u.1 / (1 - u.1)) ^ σ * |V_seq j x - V_seq j x₀| < ε / 2 := by
        calc
          (1 + u.1 / (1 - u.1)) ^ σ * |V_seq j x - V_seq j x₀|
              ≤ M_wt * |V_seq j x - V_seq j x₀| := mul_le_mul_of_nonneg_right hwt_le (abs_nonneg _)
          _ < M_wt * (ε / (2 * M_wt)) := mul_lt_mul_of_pos_left hV_diff hM_wt_pos
          _ = ε / 2 := by field_simp [hM_wt_pos.ne']
      have hterm2 : |(1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ| * |V_seq j x₀| < ε / 2 := by
        calc
          |(1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ| * |V_seq j x₀|
              ≤ |(1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ| * C :=
                mul_le_mul_of_nonneg_left (hV_sup j x₀) (abs_nonneg _)
          _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right hu_w hC_pos
          _ = ε / 2 := by field_simp [hC_pos.ne']
      calc
        |(1 + u.1 / (1 - u.1)) ^ σ * (V_seq j x - V_seq j x₀) +
            ((1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ) * V_seq j x₀|
            ≤ |(1 + u.1 / (1 - u.1)) ^ σ * (V_seq j x - V_seq j x₀)| +
                |((1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ) * V_seq j x₀| := abs_add_le _ _
        _ = (1 + u.1 / (1 - u.1)) ^ σ * |V_seq j x - V_seq j x₀| +
              |(1 + u.1 / (1 - u.1)) ^ σ - (1 + u₀.1 / (1 - u₀.1)) ^ σ| * |V_seq j x₀| := by
              rw [abs_mul, abs_mul, abs_of_pos hwt_pos]
        _ < ε / 2 + ε / 2 := by exact add_lt_add hterm1 hterm2
        _ = ε := add_halves ε
    · -- Right endpoint u₀ = 1: direct uniform tail C * (1 - u)^(N - 2 - σ)
      let δ : ℝ := (ε / (2 * C)) ^ (1 / ((N : ℝ) - 2 - σ))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨δ, hδ_pos, fun u hu j => ?_⟩
      have hu₀_val : G_val j u₀ = 0 := by dsimp only [G_val]; simp [hu₀_eq]
      rw [hu₀_val, sub_zero]
      rcases lt_or_eq_of_le u.2.2 with hu_lt | hu_eq
      · have h1u_lt : 1 - u.1 < δ := by
          have : |u.1 - 1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq, hu₀_eq] using hu
          rw [abs_of_neg (by linarith)] at this; linarith
        have hpow : (1 - u.1) ^ ((N : ℝ) - 2 - σ) < ε / (2 * C) := by
          have h1 := Real.rpow_lt_rpow (sub_pos.mpr hu_lt).le h1u_lt hgap
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one] at h1
        calc
          |G_val j u| ≤ C * (1 - u.1) ^ ((N : ℝ) - 2 - σ) := hG_tail j u hu_lt
          _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hpow hC_pos
          _ = ε / 2 := by field_simp [hC_pos.ne']
          _ < ε := half_lt_self hε
      · dsimp only [G_val]; simp [hu_eq, hε]
  have hG_cont : ∀ j : ℕ, Continuous (G_val j) := fun j => by
    rw [Metric.continuous_iff]
    intro u₀ ε hε
    obtain ⟨δ, hδ, h⟩ := hG_equi u₀ ε hε
    exact ⟨δ, hδ, fun u hu => by rw [Real.dist_eq]; exact h u hu j⟩
  let G_bcf : ℕ → BoundedContinuousFunction I ℝ := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨G_val j, hG_cont j⟩
  have hA_compact : IsCompact (closure (Set.range G_bcf)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C) C) isCompact_Icc (Set.range G_bcf) ?_ ?_
    · rintro _ u ⟨j, rfl⟩
      exact hG_bd j u
    · intro u₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, heq⟩ := hG_equi u₀ ε hε
      refine ⟨δ, hδ, fun u hu f => ?_⟩
      rcases f.2 with ⟨j, hj⟩
      have hfj : f.1 = G_bcf j := hj.symm
      rw [hfj, Real.dist_eq, abs_sub_comm]
      exact heq u hu j
  obtain ⟨G_lim, _, φ, hφ_mono, hG_tend⟩ :=
    hA_compact.tendsto_subseq (fun j => subset_closure ⟨j, rfl⟩)
  -- Reconstruct V from G_lim
  let toI : Space N → I := fun x => ⟨‖x‖ / (1 + ‖x‖),
    div_nonneg (norm_nonneg x) (bracket_pos x).le,
    div_le_one_of_le₀ (by linarith) (bracket_pos x).le⟩
  have htoI_lt : ∀ x : Space N, (toI x).1 < 1 := fun x => by
    dsimp only [toI]; rw [div_lt_one (show (0 : ℝ) < 1 + ‖x‖ from bracket_pos x)]; linarith
  have htoI_inv : ∀ x : Space N, (toI x).1 / (1 - (toI x).1) = ‖x‖ := fun x => by
    dsimp only [toI]
    have hden : (1 : ℝ) + ‖x‖ ≠ 0 := (bracket_pos x).ne'
    field_simp [hden]; ring
  let V : Space N → ℝ := fun x => decay σ x * G_lim (toI x)
  have hV_lim_cont : Continuous V := by
    have htoI_cont : Continuous toI :=
      (continuous_norm.div (continuous_const.add continuous_norm)
        fun x => (bracket_pos x).ne').subtype_mk _
    exact (decay_continuous σ).mul (G_lim.continuous.comp htoI_cont)
  have hV_lim_rad : ∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y := by
    intro x y hxy
    dsimp only [V, decay, toI]
    simp only [hxy]
  have hG_diff_eq : ∀ n : ℕ, ∀ x : Space N,
      (1 + ‖x‖) ^ σ * |V_seq (φ n) x - V x| = |G_val (φ n) (toI x) - G_lim (toI x)| := by
    intro n x
    have h1x : (0 : ℝ) < 1 + ‖x‖ := bracket_pos x
    have hrad_eq : V_seq (φ n) x = V_seq (φ n) (‖x‖ • e₁) :=
      hV_rad (φ n) x (‖x‖ • e₁) (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₁, mul_one])
    have hG_eq : G_val (φ n) (toI x) = (1 + ‖x‖) ^ σ * V_seq (φ n) x := by
      dsimp only [G_val]
      simp only [htoI_lt x, ↓reduceIte]
      rw [htoI_inv x, ← hrad_eq]
    have hG_lim_eq : G_lim (toI x) = (1 + ‖x‖) ^ σ * V x := by
      dsimp only [V, decay]
      rw [← mul_assoc, ← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hG_eq, hG_lim_eq, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1x σ)]
  have hX_sup_tend : Tendsto (fun j => ⨆ x : Space N, (1 + ‖x‖) ^ σ * |V_seq (φ j) x - V x|)
      atTop (𝓝 0) := by
    have hdist_tend : Tendsto (fun j => dist (G_bcf (φ j)) G_lim) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hG_tend
    refine squeeze_zero (fun j => ?_) (fun j => ?_) hdist_tend
    · have hbdd : BddAbove (Set.range fun x : Space N => (1 + ‖x‖) ^ σ * |V_seq (φ j) x - V x|) := by
        refine ⟨dist (G_bcf (φ j)) G_lim, fun _ ⟨x, hx⟩ => ?_⟩
        rw [← hx]
        dsimp only
        rw [hG_diff_eq j x, ← Real.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist (toI x)
      exact le_ciSup_of_le hbdd 0 (mul_nonneg (Real.rpow_nonneg (bracket_pos (0 : Space N)).le σ) (abs_nonneg _))
    · refine ciSup_le fun x => ?_
      rw [hG_diff_eq j x, ← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (toI x)
  have hX_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N,
      (1 + ‖x‖) ^ σ * |V_seq (φ j) x - V x| < ε := by
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hG_tend) ε hε] with j hj x
    rw [hG_diff_eq j x, ← Real.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist (toI x)).trans_lt hj
  have hunif_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : Space N, |V_seq (φ j) x - V x| < ε := by
    intro ε hε
    filter_upwards [hX_ev ε hε] with j hj x
    have hge1 : 1 ≤ (1 + ‖x‖) ^ σ := Real.one_le_rpow (one_le_bracket x) hσ0.le
    calc
      |V_seq (φ j) x - V x| = 1 * |V_seq (φ j) x - V x| := (one_mul _).symm
      _ ≤ (1 + ‖x‖) ^ σ * |V_seq (φ j) x - V x| := mul_le_mul_of_nonneg_right hge1 (abs_nonneg _)
      _ < ε := hj x
  have hpt_tend : ∀ x : Space N, Tendsto (fun j => V_seq (φ j) x) atTop (𝓝 (V x)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif_ev ε hε] with j hj
    simpa [Real.dist_eq] using hj x
  have hV_lim_bd : ∀ x : Space N, |V x| ≤ C * decay ((N : ℝ) - 2) x := by
    intro x
    exact le_of_tendsto (hpt_tend x).abs (Eventually.of_forall fun j => hV_bd (φ j) x)
  exact ⟨C, φ, V, hC_pos, hφ_mono, hV_lim_cont, hV_lim_rad, hV_cont, hV_rad, hV_bd, hV_lim_bd,
    hX_sup_tend, hX_ev, hunif_ev, hpt_tend⟩

theorem riesz_potential_pass {N : ℕ} {α₀ β C_f : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    {α_seq : ℕ → ℝ} (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    {f_seq : ℕ → Space N → ℝ} (hf_meas : ∀ j, AEStronglyMeasurable (f_seq j) (lebesgue N))
    (hf_bd : ∀ j y, |f_seq j y| ≤ C_f * decay β y)
    {f : Space N → ℝ}
    (hf_ae : ∀ᵐ y : Space N ∂lebesgue N, Tendsto (fun j => f_seq j y) atTop (𝓝 (f y)))
    (x : Space N) :
    Tendsto (fun j => TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x)
      atTop (𝓝 (TfcTf000.SmallSetInteraction.densityPotential N 2 f x)) := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hα₀N : α₀ < (N : ℝ) := hα₀2.trans hN2
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg N).trans hβ.le
  let B : Set (Space N) := Metric.ball x 1
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  -- Uniform integrable dominating function on Space N
  let bound : Space N → ℝ := fun y =>
    B.indicator (fun y => c_max * C_f * ‖x - y‖ ^ (α₀ - (N : ℝ))) y +
      c_max * C_f * decay β y
  have hbound_int : Integrable bound (lebesgue N) := by
    have hball_int : IntegrableOn (fun z : Space N => ‖z‖ ^ (α₀ - (N : ℝ)))
        (Metric.ball (0 : Space N) 1) (lebesgue N) := by
      have h1 := (integral_ball_rpow_norm hN1 (s := (N : ℝ) - α₀) (R := 1) (by linarith) zero_lt_one).1
      unfold lebesgue
      simpa only [neg_sub] using h1
    have hsub : MeasurePreserving (fun y : Space N => x - y) (lebesgue N) (lebesgue N) := by
      unfold lebesgue; exact Measure.measurePreserving_sub_left volume x
    have himg : (fun y : Space N => x - y) ⁻¹' Metric.ball (0 : Space N) 1 = B := by
      ext y; simp [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have hshift : IntegrableOn (fun y : Space N => ‖x - y‖ ^ (α₀ - (N : ℝ))) B (lebesgue N) := by
      rw [← himg]
      exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hball_int
    have h1 : Integrable (B.indicator fun y : Space N => c_max * C_f * ‖x - y‖ ^ (α₀ - (N : ℝ)))
        (lebesgue N) :=
      IntegrableOn.integrable_indicator (hshift.const_mul (c_max * C_f)) hB_meas
    exact h1.add ((decay_integrable hβ).const_mul (c_max * C_f))
  have hF_meas : ∀ j, AEStronglyMeasurable (fun y : Space N =>
      rieszKernel N (α_seq j) (x - y) * f_seq j y) (lebesgue N) := fun j =>
    ((rieszKernel_measurable N (α_seq j)).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (hf_meas j)
  have hF_dom : ∀ j, ∀ᵐ y : Space N ∂lebesgue N,
      ‖rieszKernel N (α_seq j) (x - y) * f_seq j y‖ ≤ bound y := by
    intro j
    have hα_pos : 0 < α_seq j := hα₀.trans_le (hα_mem j).1
    have hα_ltN : α_seq j < (N : ℝ) := (hα_mem j).2.trans_lt hN2
    have hc_le : rieszConstant N (α_seq j) ≤ c_max := (hcb (α_seq j) (hα_mem j)).2
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _)]
    by_cases hy : y ∈ B
    · have hxy_lt1 : ‖x - y‖ < 1 := by simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      have hfC : |f_seq j y| ≤ C_f := (hf_bd j y).trans (by
        calc C_f * decay β y ≤ C_f * 1 := mul_le_mul_of_nonneg_left (decay_le_one hβ0 y) hCf
          _ = C_f := mul_one C_f)
      have hker : rieszKernel N (α_seq j) (x - y) ≤ c_max * ‖x - y‖ ^ (α₀ - (N : ℝ)) := by
        by_cases h0 : x - y = 0
        · rw [h0, rieszKernel_zero]; positivity
        · rw [rieszKernel_eq_of_ne_zero N (α_seq j) h0]
          have hpow : ‖x - y‖ ^ (α_seq j - (N : ℝ)) ≤ ‖x - y‖ ^ (α₀ - (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr h0) hxy_lt1.le (by linarith [(hα_mem j).1])
          exact mul_le_mul hc_le hpow (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le
      have h1 : rieszKernel N (α_seq j) (x - y) * |f_seq j y| ≤
          c_max * C_f * ‖x - y‖ ^ (α₀ - (N : ℝ)) := by
        calc
          rieszKernel N (α_seq j) (x - y) * |f_seq j y|
              ≤ (c_max * ‖x - y‖ ^ (α₀ - (N : ℝ))) * C_f :=
                mul_le_mul hker hfC (abs_nonneg _) (by positivity)
          _ = c_max * C_f * ‖x - y‖ ^ (α₀ - (N : ℝ)) := by ring
      dsimp only [bound]
      rw [indicator_of_mem hy]
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (decay_nonneg β y)))
    · have hxy_ge1 : 1 ≤ ‖x - y‖ := by
        simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      have h0 : x - y ≠ 0 := by intro h; rw [h, norm_zero] at hxy_ge1; linarith
      rw [rieszKernel_eq_of_ne_zero N (α_seq j) h0]
      have hpow : ‖x - y‖ ^ (α_seq j - (N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hxy_ge1 (by linarith)
      have h1 : rieszConstant N (α_seq j) * ‖x - y‖ ^ (α_seq j - (N : ℝ)) * |f_seq j y| ≤
          c_max * C_f * decay β y := by
        calc
          rieszConstant N (α_seq j) * ‖x - y‖ ^ (α_seq j - (N : ℝ)) * |f_seq j y|
              ≤ (c_max * 1) * (C_f * decay β y) :=
                mul_le_mul (mul_le_mul hc_le hpow (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le)
                  (hf_bd j y) (abs_nonneg _) (by positivity)
          _ = c_max * C_f * decay β y := by ring
      dsimp only [bound]
      rw [indicator_of_notMem hy, zero_add]
      exact h1
  have hconst_tend : Tendsto (fun j => rieszConstant N (α_seq j)) atTop (𝓝 (rieszConstant N 2)) := by
    have hc_on := rieszConstant_continuousOn hN hα₀
    have hc_at : ContinuousWithinAt (rieszConstant N) (Set.Icc α₀ 2) 2 := hc_on 2 ⟨hα₀2.le, le_rfl⟩
    exact hc_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim
      (Eventually.of_forall fun j => hα_mem j))
  have hne : ∀ᵐ y : Space N ∂lebesgue N, y ≠ x := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    unfold lebesgue
    exact (volume : Measure (Space N)).ae_ne x
  have hpt_ae : ∀ᵐ y : Space N ∂lebesgue N,
      Tendsto (fun j => rieszKernel N (α_seq j) (x - y) * f_seq j y) atTop
        (𝓝 (rieszKernel N 2 (x - y) * f y)) := by
    filter_upwards [hf_ae, hne] with y hyf hyne
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyne.symm
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
    have hpow_tend : Tendsto (fun j => ‖x - y‖ ^ (α_seq j - (N : ℝ))) atTop
        (𝓝 (‖x - y‖ ^ ((2 : ℝ) - (N : ℝ)))) :=
      (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl hnorm_pos.ne')).tendsto.comp
        hα_lim
    have hker_tend : Tendsto (fun j => rieszKernel N (α_seq j) (x - y)) atTop
        (𝓝 (rieszKernel N 2 (x - y))) := by
      simp_rw [rieszKernel_eq_of_ne_zero N _ hxy]
      exact hconst_tend.mul hpow_tend
    exact hker_tend.mul hyf
  unfold TfcTf000.SmallSetInteraction.densityPotential
  exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hpt_ae

theorem riesz_potential_pass_L1 {N : ℕ} {α₀ β C_f : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    {α_seq : ℕ → ℝ} (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    {f_seq : ℕ → Space N → ℝ} (hf_meas : ∀ j, AEStronglyMeasurable (f_seq j) (lebesgue N))
    (hf_bd : ∀ j y, |f_seq j y| ≤ C_f * decay β y)
    {f : Space N → ℝ} (hfl_meas : AEStronglyMeasurable f (lebesgue N))
    (hfl_bd : ∀ y, |f y| ≤ C_f * decay β y)
    (hf_L1 : Tendsto (fun j => ∫ y : Space N, |f_seq j y - f y| ∂lebesgue N) atTop (𝓝 0))
    (x : Space N) :
    Tendsto (fun j => TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x)
      atTop (𝓝 (TfcTf000.SmallSetInteraction.densityPotential N 2 f x)) := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hsp : 0 < sphereArea N := sphereArea_pos hN1
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg N).trans hβ.le
  have hconst_pass := riesz_potential_pass hN hα₀ hα₀2 hβ hCf hα_mem hα_lim
    (f_seq := fun _ => f) (fun _ => hfl_meas) (fun _ => hfl_bd)
    (Eventually.of_forall fun _ => tendsto_const_nhds) x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K_in : ℝ := (c_max * sphereArea N / α₀) * (2 * C_f) + 1
  have hK_in_pos : 0 < K_in := by dsimp only [K_in]; positivity
  let r : ℝ := min 1 ((ε / (4 * K_in)) ^ (1 / α₀))
  have hr_pos : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_pow : r ^ α₀ ≤ ε / (4 * K_in) := by
    have h1 : r ≤ (ε / (4 * K_in)) ^ (1 / α₀) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hr_pos.le h1 hα₀.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one] at h2
  let M_out : ℝ := c_max * r ^ (-(N : ℝ)) + 1
  have hM_out_pos : 0 < M_out := by dsimp only [M_out]; positivity
  filter_upwards [(Metric.tendsto_nhds.mp hconst_pass) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hf_L1) (ε / (4 * M_out)) (by positivity)] with j hj_const hj_L1
  have hα_pos : 0 < α_seq j := hα₀.trans_le (hα_mem j).1
  have hα_ltN : α_seq j < (N : ℝ) := (hα_mem j).2.trans_lt hN2
  have hc_le : rieszConstant N (α_seq j) ≤ c_max := (hcb (α_seq j) (hα_mem j)).2
  have hL1_lt : (∫ y : Space N, |f_seq j y - f y| ∂lebesgue N) < ε / (4 * M_out) := by
    have hnn : 0 ≤ ∫ y : Space N, |f_seq j y - f y| ∂lebesgue N :=
      integral_nonneg fun y => abs_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hj_L1
  have hconst_lt : |TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) f x -
      TfcTf000.SmallSetInteraction.densityPotential N 2 f x| < ε / 2 := by
    simpa [Real.dist_eq] using hj_const
  have hint_fj := rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ hCf (hf_meas j) (hf_bd j) x
  have hint_f := rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ hCf hfl_meas hfl_bd x
  have hdiff_int : Integrable (fun y : Space N =>
      rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)) (lebesgue N) := by
    refine (hint_fj.sub hint_f).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have hL1_int : Integrable (fun y : Space N => |f_seq j y - f y|) (lebesgue N) := by
    refine ((decay_integrable hβ).const_mul (2 * C_f)).mono' ((hf_meas j).sub hfl_meas).norm
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc
      |f_seq j y - f y| ≤ |f_seq j y| + |f y| := abs_sub _ _
      _ ≤ C_f * decay β y + C_f * decay β y := by exact add_le_add (hf_bd j y) (hfl_bd y)
      _ = 2 * C_f * decay β y := by ring
  let B : Set (Space N) := Metric.ball x r
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hshift := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN hr_pos x
  have hIn : (∫ y in B, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N) < ε / 4 := by
    have h1 : (∫ y in B, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N) ≤
        (2 * C_f) * (rieszConstant N (α_seq j) * sphereArea N * r ^ (α_seq j) / (α_seq j)) := by
      calc
        (∫ y in B, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N)
            ≤ ∫ y in B, (2 * C_f) * rieszKernel N (α_seq j) (x - y) ∂lebesgue N := by
              refine setIntegral_mono_on hdiff_int.norm.integrableOn (hshift.1.const_mul (2 * C_f))
                hB_meas fun y _ => ?_
              rw [abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _)]
              have hdiff_le : |f_seq j y - f y| ≤ 2 * C_f := by
                have h1' : |f_seq j y| ≤ C_f := (hf_bd j y).trans (by
                  calc C_f * decay β y ≤ C_f * 1 := mul_le_mul_of_nonneg_left (decay_le_one hβ0 y) hCf
                    _ = C_f := mul_one C_f)
                have h2' : |f y| ≤ C_f := (hfl_bd y).trans (by
                  calc C_f * decay β y ≤ C_f * 1 := mul_le_mul_of_nonneg_left (decay_le_one hβ0 y) hCf
                    _ = C_f := mul_one C_f)
                calc |f_seq j y - f y| ≤ |f_seq j y| + |f y| := abs_sub _ _
                  _ ≤ C_f + C_f := by exact add_le_add h1' h2'
                  _ = 2 * C_f := by ring
              calc
                rieszKernel N (α_seq j) (x - y) * |f_seq j y - f y|
                    ≤ rieszKernel N (α_seq j) (x - y) * (2 * C_f) :=
                      mul_le_mul_of_nonneg_left hdiff_le (rieszKernel_nonneg hα_pos hα_ltN _)
                _ = (2 * C_f) * rieszKernel N (α_seq j) (x - y) := mul_comm _ _
        _ = (2 * C_f) * (rieszConstant N (α_seq j) * sphereArea N * r ^ (α_seq j) / (α_seq j)) := by
              rw [integral_const_mul, hshift.2]
    have hrα : r ^ (α_seq j) ≤ r ^ α₀ := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (hα_mem j).1
    have hcoeff : rieszConstant N (α_seq j) * sphereArea N / (α_seq j) ≤ c_max * sphereArea N / α₀ :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc_le hsp.le) hα₀ (hα_mem j).1
    calc
      (∫ y in B, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N)
          ≤ (rieszConstant N (α_seq j) * sphereArea N / (α_seq j)) * (2 * C_f) * r ^ (α_seq j) :=
            h1.trans_eq (by ring)
      _ ≤ (c_max * sphereArea N / α₀) * (2 * C_f) * r ^ α₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hrα (by positivity) (by positivity)
      _ < K_in * r ^ α₀ :=
            mul_lt_mul_of_pos_right (by dsimp only [K_in]; linarith) (Real.rpow_pos_of_pos hr_pos α₀)
      _ ≤ K_in * (ε / (4 * K_in)) := mul_le_mul_of_nonneg_left hr_pow hK_in_pos.le
      _ = ε / 4 := by field_simp [hK_in_pos.ne']
  have hOut : (∫ y in Bᶜ, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N) < ε / 4 := by
    have h1 : (∫ y in Bᶜ, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N) ≤
        M_out * (∫ y : Space N, |f_seq j y - f y| ∂lebesgue N) := by
      calc
        (∫ y in Bᶜ, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N)
            ≤ ∫ y in Bᶜ, M_out * |f_seq j y - f y| ∂lebesgue N := by
              refine setIntegral_mono_on hdiff_int.norm.integrableOn (hL1_int.const_mul M_out).integrableOn
                hB_meas.compl fun y hy => ?_
              have hge : r ≤ ‖x - y‖ := by
                simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
              have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
              rw [abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _),
                rieszKernel_eq_of_ne_zero N (α_seq j) hne]
              have hpow1 : ‖x - y‖ ^ (α_seq j - (N : ℝ)) ≤ r ^ (α_seq j - (N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hr_pos hge (by linarith)
              have hpow2 : r ^ (α_seq j - (N : ℝ)) ≤ r ^ (-(N : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
              have hker : rieszConstant N (α_seq j) * ‖x - y‖ ^ (α_seq j - (N : ℝ)) ≤ M_out := by
                calc
                  rieszConstant N (α_seq j) * ‖x - y‖ ^ (α_seq j - (N : ℝ))
                      ≤ c_max * r ^ (-(N : ℝ)) :=
                        mul_le_mul hc_le (hpow1.trans hpow2) (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le
                  _ ≤ M_out := by dsimp only [M_out]; linarith
              exact mul_le_mul_of_nonneg_right hker (abs_nonneg _)
        _ ≤ ∫ y : Space N, M_out * |f_seq j y - f y| ∂lebesgue N :=
              setIntegral_le_integral (hL1_int.const_mul M_out)
                (Eventually.of_forall fun y => mul_nonneg hM_out_pos.le (abs_nonneg _))
        _ = M_out * (∫ y : Space N, |f_seq j y - f y| ∂lebesgue N) := integral_const_mul _ _
    calc
      (∫ y in Bᶜ, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N)
          ≤ M_out * (∫ y : Space N, |f_seq j y - f y| ∂lebesgue N) := h1
      _ < M_out * (ε / (4 * M_out)) := mul_lt_mul_of_pos_left hL1_lt hM_out_pos
      _ = ε / 4 := by field_simp [hM_out_pos.ne']
  have hdiff_lt : |TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x -
      TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) f x| < ε / 2 := by
    unfold TfcTf000.SmallSetInteraction.densityPotential
    have heq : (∫ y : Space N, rieszKernel N (α_seq j) (x - y) * f_seq j y ∂lebesgue N) -
        (∫ y : Space N, rieszKernel N (α_seq j) (x - y) * f y ∂lebesgue N) =
        ∫ y : Space N, rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y) ∂lebesgue N := by
      rw [← integral_sub hint_fj hint_f]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [heq]
    calc
      |∫ y : Space N, rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y) ∂lebesgue N|
          ≤ ∫ y : Space N, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N :=
            abs_integral_le_integral_abs
      _ = (∫ y in B, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N) +
            (∫ y in Bᶜ, |rieszKernel N (α_seq j) (x - y) * (f_seq j y - f y)| ∂lebesgue N) :=
            (integral_add_compl hB_meas hdiff_int.norm).symm
      _ < ε / 4 + ε / 4 := by exact add_lt_add hIn hOut
      _ = ε / 2 := by ring
  rw [Real.dist_eq]
  have htri : TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x -
      TfcTf000.SmallSetInteraction.densityPotential N 2 f x =
      (TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x -
        TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) f x) +
      (TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) f x -
        TfcTf000.SmallSetInteraction.densityPotential N 2 f x) := by ring
  rw [htri]
  calc
    _ ≤ |TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (f_seq j) x -
          TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) f x| +
        |TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) f x -
          TfcTf000.SmallSetInteraction.densityPotential N 2 f x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by exact add_lt_add hdiff_lt hconst_lt
    _ = ε := add_halves ε

end TF026
