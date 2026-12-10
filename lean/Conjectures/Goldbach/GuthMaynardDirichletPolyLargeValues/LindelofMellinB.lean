import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.LindelofMellinA

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform


-- Part 4: Contour shift Re = 2 -> Re = c and lindelof_mellin_bound

lemma lm_vertical_inv_integral_tendsto (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun R : ℝ => ∫ y in (-R)..R, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (if 0 < a then (Real.pi : ℂ) else -(Real.pi : ℂ))) := by
  have heval : ∀ R : ℝ,
      (∫ y in (-R)..R, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I)) =
        ((2 * Real.arctan (R / a) : ℝ) : ℂ) := by
    intro R
    have hsplit : ∀ y : ℝ,
        (1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I) =
          ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) - Complex.I * ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      intro y
      have hden_pos : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg y)
      have hden_ne : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; exact ha this
      push_cast
      field_simp [hne, hden_ne]
      ring_nf
      simp [Complex.I_sq]
    simp_rw [hsplit]
    have hden_ne_r : ∀ y : ℝ, a ^ 2 + y ^ 2 ≠ 0 :=
      fun y => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg y)).ne'
    have hc1 : Continuous (fun y : ℝ => ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.div (continuous_const.add (continuous_id.pow 2)) hden_ne_r)
    have hc2 : Continuous (fun y : ℝ => Complex.I * ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (continuous_const.add (continuous_id.pow 2)) hden_ne_r))
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    have hodd : (∫ y in (-R)..R, y / (a ^ 2 + y ^ 2)) = 0 := by
      have h := intervalIntegral.integral_comp_neg (f := fun y : ℝ => y / (a ^ 2 + y ^ 2))
        (a := -R) (b := R)
      simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at h
      linarith
    have hre_int : (∫ y in (-R)..R, a / (a ^ 2 + y ^ 2)) = 2 * Real.arctan (R / a) := by
      have hd : ∀ y ∈ Set.uIcc (-R) R,
          HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (a / (a ^ 2 + y ^ 2)) y := by
        intro y _
        have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) y := (hasDerivAt_id y).div_const a
        have h2 := h1.arctan
        convert h2 using 1
        have hpos : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg y)
        field_simp [ha, hpos.ne']
      have hcont : Continuous (fun y : ℝ => a / (a ^ 2 + y ^ 2)) :=
        continuous_const.div (continuous_const.add (continuous_id.pow 2)) hden_ne_r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _), neg_div,
        Real.arctan_neg]
      ring
    rw [hodd, hre_int]
    simp
  simp_rw [heval]
  have hreal : Tendsto (fun R : ℝ => 2 * Real.arctan (R / a)) atTop
      (𝓝 (if 0 < a then Real.pi else -Real.pi)) := by
    split_ifs with hpos
    · have hdiv : Tendsto (fun R : ℝ => R / a) atTop atTop :=
        tendsto_id.atTop_div_const hpos
      have hat := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      have hmul := hat.const_mul (2 : ℝ)
      have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
      simpa [Function.comp_def, h2pi] using hmul
    · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
      have hdiv : Tendsto (fun R : ℝ => R / a) atTop atBot :=
        tendsto_id.atTop_div_const_of_neg hneg
      have hat := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
      have hmul := hat.const_mul (2 : ℝ)
      have h2pi : (2 : ℝ) * -(Real.pi / 2) = -Real.pi := by ring
      simpa [Function.comp_def, h2pi] using hmul
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa [Function.comp_def, apply_ite] using hc

def lm_F (N : ℕ) (τ : ℝ) (s : ℂ) : ℂ :=
  lm_M (s + (τ : ℂ) * Complex.I) * Complex.exp ((s + (τ : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ))

def lm_Psi (N : ℕ) (τ : ℝ) (s : ℂ) : ℂ :=
  dslope (lm_F N τ) 1 s + lm_F N τ s * (1 - s * ZetaZeroDensityFoundation.zetaFractIntegral s)

set_option maxHeartbeats 1200000 in
lemma lm_contour_shift {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc1 : (1 : ℝ) / 2 < c) (hc2 : c < 1)
    (τ : ℝ) :
    gmSmoothW N τ -
      ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) * gmHhat τ 0 =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ u : ℝ, lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
          riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set F : ℂ → ℂ := lm_F N τ
  have hF_diff : Differentiable ℂ F :=
    (lm_M_differentiable.comp (differentiable_id.add (differentiable_const _))).mul
      (((differentiable_id.add (differentiable_const _)).mul (differentiable_const _)).cexp)
  have hF1 : F 1 = ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) * gmHhat τ 0 := by
    dsimp [F, lm_F]
    rw [lm_M_one_add_I_eq_gmHhat]
    have hexp : Complex.exp ((1 + (τ : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) =
        (N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) := by
      have h1 : Complex.exp (Real.log (N : ℝ) : ℂ) = (N : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hN_pos, Complex.ofReal_natCast]
      rw [add_mul, one_mul, Complex.exp_add, h1]
    rw [hexp]
    ring
  set Ψ : ℂ → ℂ := lm_Psi N τ
  have hΨ_diff : DifferentiableOn ℂ Ψ {s : ℂ | 0 < s.re} := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : DifferentiableOn ℂ (dslope F 1) {s : ℂ | 0 < s.re} :=
      (differentiableOn_dslope (hopen.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr
        hF_diff.differentiableOn
    have h2 : DifferentiableOn ℂ (fun s => 1 - s * ZetaZeroDensityFoundation.zetaFractIntegral s)
        {s : ℂ | 0 < s.re} :=
      (differentiableOn_const 1).sub
        (differentiableOn_id.mul ZetaZeroDensityFoundation.differentiableOn_zetaFractIntegral)
    exact h1.add (hF_diff.differentiableOn.mul h2)
  have hΨ_eq : ∀ s : ℂ, 0 < s.re → s ≠ 1 → Ψ s = F s * riemannZeta s - F 1 / (s - 1) := by
    intro s hs hs1
    dsimp [Ψ, lm_Psi, F]
    rw [dslope_of_ne _ hs1, slope_def_field,
      ZetaZeroDensityFoundation.riemannZeta_eq_euler_maclaurin_of_re_pos hs hs1]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]
    ring
  obtain ⟨C_M, hCM, hdecay⟩ := lm_M_decay
  have hF_bd : ∀ σ ∈ Set.Icc (0 : ℝ) 3, ∀ y : ℝ,
      ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (N : ℝ) ^ (3 : ℝ) * (C_M / (1 + |y + τ|) ^ 3) := by
    intro σ hσ y
    dsimp [F, lm_F]
    rw [norm_mul, Complex.norm_exp]
    have harg : (σ : ℂ) + (y : ℂ) * Complex.I + (τ : ℂ) * Complex.I =
        (σ : ℂ) + ((y + τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    have hre : (((σ : ℂ) + ((y + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)).re =
        σ * Real.log (N : ℝ) := lm_re_add_mul_I_mul_ofReal σ (y + τ) (Real.log (N : ℝ))
    rw [hre]
    have hexp_le : Real.exp (σ * Real.log (N : ℝ)) ≤ (N : ℝ) ^ (3 : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) 3]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
    have hM := hdecay σ hσ (y + τ)
    calc ‖lm_M ((σ : ℂ) + ((y + τ : ℝ) : ℂ) * Complex.I)‖ * Real.exp (σ * Real.log (N : ℝ))
        ≤ (C_M / (1 + |y + τ|) ^ 3) * (N : ℝ) ^ (3 : ℝ) :=
          mul_le_mul hM hexp_le (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  -- Integrability of F (σ + y I) * ζ (σ + y I) on ℝ for σ = 2 and σ = c
  have hint_vert : ∀ σ : ℝ, (1 : ℝ) / 2 < σ → σ ≤ 2 → σ ≠ 1 →
      Integrable (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * Complex.I) *
        riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hσ1 hσ2 hσ_ne1
    have hcont : Continuous (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * Complex.I) *
        riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      have h1 : Continuous (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
        hF_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have h2 : Continuous (fun y : ℝ => riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hne : (σ : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp at this; exact hσ_ne1 this
        have harg : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) y :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact (differentiableAt_riemannZeta hne).continuousAt.comp
          (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) harg
      exact h1.mul h2
    set Kz : ℝ := 1 + 1 / |σ - 1| + 2 * (2 + 1)
    have hdom : Integrable (fun y : ℝ =>
        ((N : ℝ) ^ (3 : ℝ) * C_M * Kz * (1 + |τ|)) * (1 / (1 + |y + τ|) ^ 2)) := by
      have hshift := lm_integrable_inv_one_add_abs_sq.comp_add_right τ
      exact hshift.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    have hF1' := hF_bd σ ⟨by linarith, by linarith⟩ y
    have hne : (σ : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hσ_ne1 this
    have hz1 := ZetaZeroDensityFoundation.riemannZeta_norm_le_of_re_pos (s := (σ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; linarith) hne
    have hsub : |σ - 1| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I - 1‖ := by
      simpa using Complex.abs_re_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I - 1)
    have hinv1 : 1 / ‖(σ : ℂ) + (y : ℂ) * Complex.I - 1‖ ≤ 1 / |σ - 1| :=
      one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr hσ_ne1)) hsub
    have hnorm_s : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 + |y| := by
      calc ‖(σ : ℂ) + (y : ℂ) * Complex.I‖
          ≤ ‖(σ : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + |y| := by simp [Complex.norm_real]
        _ ≤ 2 + |y| := by rw [abs_of_pos (by linarith)]; linarith
    have hz_le : ‖riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Kz * (1 + |y|) := by
      have hre_eq : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by simp
      rw [hre_eq] at hz1
      have hdiv : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ / σ ≤ 2 * (2 + |y|) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hσ1, hnorm_s, abs_nonneg y]
      dsimp [Kz]
      have h1 : 1 / |σ - 1| ≥ 0 := by positivity
      nlinarith [abs_nonneg y]
    have hy_le : 1 + |y| ≤ (1 + |y + τ|) * (1 + |τ|) := by
      have htri : |y| ≤ |y + τ| + |τ| := by
        simpa [add_sub_cancel_right] using abs_sub_le y (-τ) 0
      nlinarith [abs_nonneg (y + τ), abs_nonneg τ]
    rw [norm_mul]
    calc ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ * ‖riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ((N : ℝ) ^ (3 : ℝ) * (C_M / (1 + |y + τ|) ^ 3)) * (Kz * ((1 + |y + τ|) * (1 + |τ|))) :=
          mul_le_mul hF1' (hz_le.trans (mul_le_mul_of_nonneg_left hy_le (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = ((N : ℝ) ^ (3 : ℝ) * C_M * Kz * (1 + |τ|)) * (1 / (1 + |y + τ|) ^ 2) := by
          have hpos : (0 : ℝ) < 1 + |y + τ| := by positivity
          field_simp [hpos.ne']
  have hint_2 : Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I) *
      riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    simpa [Complex.ofReal_ofNat] using hint_vert 2 (by norm_num) (le_refl 2) (by norm_num)
  have hint_c := hint_vert c hc1 (by linarith) (ne_of_lt hc2)
  have hcont_inv1 : Continuous (fun y : ℝ => (1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I)) :=
    continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y h => by have := congrArg Complex.re h; simp at this)
  have hcont_invc : Continuous (fun y : ℝ => (1 : ℂ) / (((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
    continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y h => by have := congrArg Complex.re h; simp at this; linarith)
  -- For every R > 0, apply Cauchy's rectangle theorem to Ψ on [c, 2] x [-R, R]
  have hrect : ∀ R : ℝ, 0 < R →
      ((∫ y in (-R)..R, F ((2 : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) -
       (∫ y in (-R)..R, F ((c : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (y : ℂ) * Complex.I))) =
      F 1 * ((∫ y in (-R)..R, (1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I)) -
             (∫ y in (-R)..R, (1 : ℂ) / (((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
      Complex.I * ((∫ x in c..2, Ψ ((x : ℂ) + (-R : ℝ) * Complex.I)) -
                   (∫ x in c..2, Ψ ((x : ℂ) + (R : ℝ) * Complex.I))) := by
    intro R hR
    set z : ℂ := (c : ℂ) + (-R : ℝ) * Complex.I
    set w : ℂ := (2 : ℂ) + (R : ℝ) * Complex.I
    have hsub_rect : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ {s : ℂ | 0 < s.re} := by
      intro s hs
      have hre := hs.1
      have hzre : z.re = c := by simp [z]
      have hwre : w.re = 2 := by simp [w]
      rw [hzre, hwre, Set.uIcc_of_le (by linarith : c ≤ 2)] at hre
      have hcs : c ≤ s.re := hre.1
      change 0 < s.re
      linarith
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Ψ z w
      (hΨ_diff.mono hsub_rect)
    have hzre : z.re = c := by simp [z]
    have hwre : w.re = 2 := by simp [w]
    have hzim : z.im = -R := by simp [z]
    have hwim : w.im = R := by simp [w]
    rw [hzre, hwre, hzim, hwim] at hcauchy
    have hV2 : (∫ y in (-R)..R, Ψ ((2 : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (-R)..R, F ((2 : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        F 1 * (∫ y in (-R)..R, (1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
      have hcongr : ∀ y : ℝ, Ψ ((2 : ℂ) + (y : ℂ) * Complex.I) =
          F ((2 : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) -
          F 1 * ((1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I)) := fun y => by
        rw [hΨ_eq _ (by simp) (by intro h; have := congrArg Complex.re h; simp at this)]
        have : (2 : ℂ) + (y : ℂ) * Complex.I - 1 = (1 : ℂ) + (y : ℂ) * Complex.I := by ring
        rw [this, mul_one_div]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_sub (hint_2.intervalIntegrable)
        ((hcont_inv1.const_mul (F 1)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    have hVc : (∫ y in (-R)..R, Ψ ((c : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (-R)..R, F ((c : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (y : ℂ) * Complex.I)) -
        F 1 * (∫ y in (-R)..R, (1 : ℂ) / (((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      have hcongr : ∀ y : ℝ, Ψ ((c : ℂ) + (y : ℂ) * Complex.I) =
          F ((c : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (y : ℂ) * Complex.I) -
          F 1 * ((1 : ℂ) / (((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := fun y => by
        rw [hΨ_eq _ (by simp; linarith) (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
        have : (c : ℂ) + (y : ℂ) * Complex.I - 1 = ((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, mul_one_div]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_sub (hint_c.intervalIntegrable)
        ((hcont_invc.const_mul (F 1)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] at hcauchy ⊢
    rw [hV2, hVc] at hcauchy
    have hmulI := congrArg (fun x : ℂ => -Complex.I * x) hcauchy
    simp only [mul_zero, mul_add, mul_sub, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_neg,
      one_mul] at hmulI
    linear_combination hmulI
  -- Horizontal segments tend to 0 as R → ∞
  have hhoriz_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ x in c..2, Ψ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set Kh : ℝ := 2 * ((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 + ‖F 1‖)
    have ht0 : Tendsto (fun R : ℝ => Kh / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_ge_atTop (2 * |τ| + 2)] with R hR
    have hR_ge2 : 2 ≤ R := by linarith [abs_nonneg τ]
    have hR_pos : 0 < R := by linarith
    have hbd : ∀ x ∈ Set.uIcc c 2,
        ‖Ψ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
          ((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 + ‖F 1‖) / R := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : c ≤ 2)] at hx
      set s : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
      have hs_re : s.re = x := by simp [s]
      have hs_im : |s.im| = R := by
        simp [s, abs_mul, hsgn, abs_of_pos hR_pos]
      have hs_ne1 : s ≠ 1 := by
        intro h; rw [h, Complex.one_im, abs_zero] at hs_im; linarith
      rw [hΨ_eq s (by linarith [hx.1]) hs_ne1]
      have hF_le : ‖F s‖ ≤ (N : ℝ) ^ (3 : ℝ) * C_M * 8 / R ^ 3 := by
        have h1 := hF_bd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (sgn * R)
        have harg : R / 2 ≤ 1 + |sgn * R + τ| := by
          have htri : |sgn * R| - |τ| ≤ |sgn * R + τ| := by
            have := abs_sub_abs_le_abs_sub (sgn * R) (-τ)
            simpa [sub_neg_eq_add, abs_neg] using this
          rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos] at htri
          linarith
        have hpow : (R / 2) ^ 3 ≤ (1 + |sgn * R + τ|) ^ 3 :=
          pow_le_pow_left₀ (by positivity) harg 3
        have h2 : C_M / (1 + |sgn * R + τ|) ^ 3 ≤ C_M / (R / 2) ^ 3 :=
          div_le_div_of_nonneg_left hCM.le (by positivity) hpow
        have h3 : (N : ℝ) ^ (3 : ℝ) * (C_M / (R / 2) ^ 3) = (N : ℝ) ^ (3 : ℝ) * C_M * 8 / R ^ 3 := by
          ring
        exact h1.trans (by linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (N : ℝ) ^ (3 : ℝ))])
      have hsub1 : R ≤ ‖s - 1‖ := by
        have him : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
        linarith
      have hzeta_le : ‖riemannZeta s‖ ≤ 8 * R := by
        have hz1 := ZetaZeroDensityFoundation.riemannZeta_norm_le_of_re_pos (by linarith [hx.1]) hs_ne1
        have hinv1 : 1 / ‖s - 1‖ ≤ 1 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ ‖s - 1‖)
          linarith
        have hs_norm : ‖s‖ ≤ 2 + R := by
          calc ‖s‖ ≤ ‖(x : ℂ)‖ + ‖((sgn * R : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x| + R := by simp [Complex.norm_real, hsgn, abs_of_pos hR_pos]
            _ ≤ 2 + R := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
        have hdiv : ‖s‖ / s.re ≤ 2 * (2 + R) := by
          rw [div_le_iff₀ (by linarith [hx.1])]; nlinarith [hx.1]
        linarith
      have h1 : ‖F s * riemannZeta s‖ ≤ (N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 / R := by
        rw [norm_mul]
        calc ‖F s‖ * ‖riemannZeta s‖
            ≤ ((N : ℝ) ^ (3 : ℝ) * C_M * 8 / R ^ 3) * (8 * R) :=
              mul_le_mul hF_le hzeta_le (norm_nonneg _) (by positivity)
          _ = ((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 / R) * (1 / R) := by field_simp [hR_pos.ne']
          _ ≤ ((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 / R) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hR_pos).mpr (by linarith)) (by positivity)
          _ = _ := mul_one _
      have h2 : ‖F 1 / (s - 1)‖ ≤ ‖F 1‖ / R := by
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hR_pos hsub1
      calc ‖F s * riemannZeta s - F 1 / (s - 1)‖
          ≤ ‖F s * riemannZeta s‖ + ‖F 1 / (s - 1)‖ := norm_sub_le _ _
        _ ≤ (N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 / R + ‖F 1‖ / R := by linarith
        _ = ((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 + ‖F 1‖) / R := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := 2)
      (C := ((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 + ‖F 1‖) / R)
      (fun x hx => hbd x (Set.uIoc_subset_uIcc hx))
    have hlen : |(2 : ℝ) - c| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖∫ x in c..2, Ψ ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖
        ≤ (((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 + ‖F 1‖) / R) * |(2 : ℝ) - c| := hle
      _ ≤ (((N : ℝ) ^ (3 : ℝ) * C_M * 8 * 8 + ‖F 1‖) / R) * 2 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = Kh / R := by dsimp [Kh]; ring
  -- Take R → ∞ on both sides of hrect
  have hLHS_tend : Tendsto (fun R : ℝ =>
      (∫ y in (-R)..R, F ((2 : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in (-R)..R, F ((c : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) -
                (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (y : ℂ) * Complex.I)))) :=
    (intervalIntegral_tendsto_integral hint_2 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot tendsto_id)
  have hRHS_tend : Tendsto (fun R : ℝ =>
      F 1 * ((∫ y in (-R)..R, (1 : ℂ) / ((1 : ℂ) + (y : ℂ) * Complex.I)) -
             (∫ y in (-R)..R, (1 : ℂ) / (((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) +
      Complex.I * ((∫ x in c..2, Ψ ((x : ℂ) + (-R : ℝ) * Complex.I)) -
                   (∫ x in c..2, Ψ ((x : ℂ) + (R : ℝ) * Complex.I))))
      atTop (𝓝 (F 1 * (2 * Real.pi : ℂ))) := by
    have h1 := lm_vertical_inv_integral_tendsto 1 one_ne_zero
    simp only [zero_lt_one, ↓reduceIte, Complex.ofReal_one] at h1
    have h2 := lm_vertical_inv_integral_tendsto (c - 1) (sub_ne_zero.mpr (ne_of_lt hc2))
    have hnot : ¬ (0 < c - 1) := by linarith
    simp only [hnot, ↓reduceIte] at h2
    have h3 : Tendsto (fun R : ℝ => ∫ x in c..2, Ψ ((x : ℂ) + (-R : ℝ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhoriz_zero (-1) (by norm_num)
    have h4 : Tendsto (fun R : ℝ => ∫ x in c..2, Ψ ((x : ℂ) + (R : ℝ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hhoriz_zero 1 (by norm_num)
    have hcomb := ((h1.sub h2).const_mul (F 1)).add ((h3.sub h4).const_mul Complex.I)
    convert hcomb using 2
    ring
  have hlim_eq :
      (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (y : ℂ) * Complex.I)) =
      F 1 * (2 * Real.pi : ℂ) := by
    refine tendsto_nhds_unique (hLHS_tend.congr' ?_) hRHS_tend
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hrect R hR
  rw [lm_mellin_inversion hN τ, ← hF1]
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hF_eq2 : (fun u : ℝ => lm_M ((2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
      riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I)) =
      (fun u : ℝ => F ((2 : ℂ) + (u : ℂ) * Complex.I) * riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I)) := by
    ext u
    dsimp only [F, lm_F]
    have harg : (2 : ℂ) + (u : ℂ) * Complex.I + (τ : ℂ) * Complex.I =
        (2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
  have hF_eqc : (fun u : ℝ => lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
      riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)) =
      (fun u : ℝ => F ((c : ℂ) + (u : ℂ) * Complex.I) * riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)) := by
    ext u
    dsimp only [F, lm_F]
    have harg : (c : ℂ) + (u : ℂ) * Complex.I + (τ : ℂ) * Complex.I =
        (c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
  rw [hF_eq2, hF_eqc]
  have hmul := congrArg (fun x : ℂ => (1 / (2 * Real.pi : ℂ)) * x) hlim_eq
  have hsimp : (1 / (2 * Real.pi : ℂ)) * (F 1 * (2 * Real.pi : ℂ)) = F 1 := by
    field_simp [hpi_ne]
  rw [hsimp] at hmul
  linear_combination hmul

theorem lindelof_mellin_bound :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (τ : ℝ), 2 ≤ N →
      ‖gmSmoothW N τ -
        ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) * gmHhat τ 0‖ ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) * (1 + |τ|) ^ ε := by
  intro δ ε hδ hε
  set δ' : ℝ := min δ (1 / 4)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨C_L, hCL, hLind⟩ := lm_lindelof_strip hδ'0 hδ'1 hε'0
  obtain ⟨C_M, hCM, hdecay⟩ := lm_M_decay
  set c : ℝ := 1 / 2 + δ'
  refine ⟨C_M * C_L, by positivity, fun N τ hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hc_gt : (1 : ℝ) / 2 < c := by dsimp [c]; linarith
  have hc_lt : c < 1 := by dsimp [c]; linarith
  rw [lm_contour_shift hN hc_gt hc_lt τ]
  rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hdom : Integrable (fun u : ℝ =>
      ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * (1 / (1 + |u + τ|) ^ 2)) :=
    (lm_integrable_inv_one_add_abs_sq.comp_add_right τ).const_mul _
  have hbd_pt : ∀ u : ℝ,
      ‖lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
        riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * (1 / (1 + |u + τ|) ^ 2) := by
    intro u
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)).re =
        c * Real.log (N : ℝ) := lm_re_add_mul_I_mul_ofReal c (u + τ) (Real.log (N : ℝ))
    rw [hre]
    have hexp_N : Real.exp (c * Real.log (N : ℝ)) = (N : ℝ) ^ c := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hexp_N]
    have hM := hdecay c ⟨by linarith, by linarith⟩ (u + τ)
    have hL := hLind u
    have htri : 1 + |u| ≤ (1 + |u + τ|) * (1 + |τ|) := by
      have : |u| ≤ |u + τ| + |τ| := by
        simpa [add_sub_cancel_right] using abs_sub_le u (-τ) 0
      nlinarith [abs_nonneg (u + τ), abs_nonneg τ]
    have hpow_u : (1 + |u|) ^ ε' ≤ (1 + |u + τ|) * (1 + |τ|) ^ ε' := by
      have h1 : (1 + |u|) ^ ε' ≤ ((1 + |u + τ|) * (1 + |τ|)) ^ ε' :=
        Real.rpow_le_rpow (by positivity) htri hε'0.le
      rw [Real.mul_rpow (by positivity) (by positivity)] at h1
      have h2 : (1 + |u + τ|) ^ ε' ≤ (1 + |u + τ|) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (u + τ)]) hε'1
      rw [Real.rpow_one] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc ‖lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I)‖ * (N : ℝ) ^ c *
            ‖riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ (C_M / (1 + |u + τ|) ^ 3) * (N : ℝ) ^ c * (C_L * ((1 + |u + τ|) * (1 + |τ|) ^ ε')) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hM (by positivity))
            (hL.trans (mul_le_mul_of_nonneg_left hpow_u hCL.le))
            (norm_nonneg _) (by positivity)
      _ = ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * (1 / (1 + |u + τ|) ^ 2) := by
          have hpos : (0 : ℝ) < 1 + |u + τ| := by positivity
          field_simp [hpos.ne']
  have hint_le : ‖∫ u : ℝ, lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
        riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * Real.pi := by
    calc ‖∫ u : ℝ, lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
            riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ ∫ u : ℝ, ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * (1 / (1 + |u + τ|) ^ 2) :=
          norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hbd_pt)
      _ = ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * ∫ u : ℝ, 1 / (1 + |u + τ|) ^ 2 :=
          integral_const_mul _ _
      _ = ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * ∫ v : ℝ, 1 / (1 + |v|) ^ 2 := by
          rw [integral_add_right_eq_self (fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2) τ]
      _ ≤ ((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * Real.pi :=
          mul_le_mul_of_nonneg_left lm_integral_inv_one_add_abs_sq_le (by positivity)
  have hpi_le : (1 : ℝ) / (2 * Real.pi) * Real.pi ≤ 1 := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [one_div_mul_eq_div, div_le_one hpos]
    linarith [Real.pi_pos]
  have hNc_le : (N : ℝ) ^ c ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [c]; linarith)
  have hτ_le : (1 + |τ|) ^ ε' ≤ (1 + |τ|) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg τ]) hε'_le
  calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ, lm_M ((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
          riemannZeta ((c : ℂ) + (u : ℂ) * Complex.I)‖
      ≤ (1 / (2 * Real.pi)) * (((N : ℝ) ^ c * C_M * C_L * (1 + |τ|) ^ ε') * Real.pi) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((1 / (2 * Real.pi)) * Real.pi) * (C_M * C_L * (N : ℝ) ^ c * (1 + |τ|) ^ ε') := by ring
    _ ≤ 1 * (C_M * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) * (1 + |τ|) ^ ε) := by
        refine mul_le_mul hpi_le ?_ (by positivity) zero_le_one
        have ha : C_M * C_L * (N : ℝ) ^ c ≤ C_M * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
          mul_le_mul_of_nonneg_left hNc_le (by positivity)
        exact mul_le_mul ha hτ_le (by positivity) (by positivity)
    _ = C_M * C_L * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) * (1 + |τ|) ^ ε := one_mul _

-- Part 5: lindelof_heath_brown

lemma lm_sep_inv_sq_sum_le {R : ℕ} {t : Fin R → ℝ} (hS : IsSep 1 t) (i : Fin R) :
    Finset.sum Finset.univ (fun j : Fin R => (1 : ℝ) / (1 + |t i - t j|) ^ 2) ≤ 4 := by
  classical
  -- Map each j into Fin 2 × ℕ by sign of (t j - t i) and floor of |t i - t j|
  let f : Fin R → Bool × ℕ := fun j => (decide (t i ≤ t j), Nat.floor |t i - t j|)
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    have hsep := hS j₁ j₂ hne
    have h1 : decide (t i ≤ t j₁) = decide (t i ≤ t j₂) := congrArg Prod.fst heq
    have h2 : Nat.floor |t i - t j₁| = Nat.floor |t i - t j₂| := congrArg Prod.snd heq
    have hfl1 : (Nat.floor |t i - t j₁| : ℝ) ≤ |t i - t j₁| := Nat.floor_le (abs_nonneg _)
    have hlt1 : |t i - t j₁| < (Nat.floor |t i - t j₁| : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl2 : (Nat.floor |t i - t j₂| : ℝ) ≤ |t i - t j₂| := Nat.floor_le (abs_nonneg _)
    have hlt2 : |t i - t j₂| < (Nat.floor |t i - t j₂| : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfeq : (Nat.floor |t i - t j₁| : ℝ) = (Nat.floor |t i - t j₂| : ℝ) := by exact_mod_cast h2
    have hdiff_abs : |(|t i - t j₁|) - (|t i - t j₂|)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    by_cases hs1 : t i ≤ t j₁
    · have hs2 : t i ≤ t j₂ := by
        simpa [hs1] using h1
      rw [abs_of_nonpos (by linarith : t i - t j₁ ≤ 0),
        abs_of_nonpos (by linarith : t i - t j₂ ≤ 0)] at hdiff_abs
      have heq_sub : -(t i - t j₁) - -(t i - t j₂) = t j₁ - t j₂ := by ring
      rw [heq_sub] at hdiff_abs
      linarith
    · have hs2 : ¬ (t i ≤ t j₂) := by
        simpa [hs1] using h1
      rw [abs_of_pos (by linarith : 0 < t i - t j₁),
        abs_of_pos (by linarith : 0 < t i - t j₂)] at hdiff_abs
      have heq_sub : (t i - t j₁) - (t i - t j₂) = -(t j₁ - t j₂) := by ring
      rw [heq_sub, abs_neg] at hdiff_abs
      linarith
  have hterm_le : ∀ j : Fin R,
      (1 : ℝ) / (1 + |t i - t j|) ^ 2 ≤ (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2 := by
    intro j
    have hfl : ((f j).2 : ℝ) ≤ |t i - t j| := Nat.floor_le (abs_nonneg _)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hsum_nat : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 1)
    exact h.congr fun k => by simp [Function.comp, one_div]
  have htsum_le : (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) ≤ 2 := by
    rw [hsum_nat.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
    rw [h0]
    have hshift : (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
        ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) ^ 2) := by
      congr 1; ext k; push_cast; ring_nf
    rw [hshift]
    linarith [lm_tsum_inv_sq_shift_le]
  let S_true := Finset.univ.filter (fun j : Fin R => (f j).1 = true)
  let S_false := Finset.univ.filter (fun j : Fin R => (f j).1 = false)
  have hsplit : Finset.sum Finset.univ (fun j : Fin R => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) =
      Finset.sum S_true (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) +
      Finset.sum S_false (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin R))
      (fun j => (f j).1 = true) (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2)).symm
    rw [h]
    congr 1
  have hpart : ∀ b : Bool,
      Finset.sum (Finset.univ.filter (fun j : Fin R => (f j).1 = b))
        (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) ≤ 2 := by
    intro b
    let S := Finset.univ.filter (fun j : Fin R => (f j).1 = b)
    have hinj_on : Set.InjOn (fun j : Fin R => (f j).2) (S : Set (Fin R)) := by
      intro j₁ hj₁ j₂ hj₂ h2
      have h1 : (f j₁).1 = (f j₂).1 := by
        rw [(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      exact hinj (Prod.ext h1 h2)
    have himg : Finset.sum S (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) =
        Finset.sum (S.image (fun j => (f j).2)) (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) :=
      (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) hinj_on).symm
    rw [himg]
    exact le_trans (hsum_nat.sum_le_tsum _ (fun k _ => by positivity)) htsum_le
  calc Finset.sum Finset.univ (fun j : Fin R => (1 : ℝ) / (1 + |t i - t j|) ^ 2)
      ≤ Finset.sum Finset.univ (fun j : Fin R => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun j _ => hterm_le j)
    _ = Finset.sum S_true (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) +
        Finset.sum S_false (fun j => (1 : ℝ) / ((f j).2 + 1 : ℝ) ^ 2) := hsplit
    _ ≤ 2 + 2 := by linarith [hpart true, hpart false]
    _ = 4 := by norm_num

theorem lindelof_heath_brown :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (M R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
        1 ≤ M → 2 ≤ T →
        (∀ n ∈ Finset.Icc (M + 1) (2 * M), ‖a n‖ ≤ 1) →
        InIcc T t → IsSep 1 t →
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            ‖Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
              a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) ≤
          C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ) + (R : ℝ) * (M : ℝ) ^ 2) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hLM⟩ := lindelof_mellin_bound (ε / 2) (ε / 2) (by positivity) (by positivity)
  obtain ⟨C_M, hCM, hdecay⟩ := lm_M_decay
  set C : ℝ := max (max (2 * C₁ ^ 2 * (2 : ℝ) ^ ε) (8 * C_M ^ 2)) 1
  refine ⟨C, by positivity, fun M R T a t hM hT ha hI hS => ?_⟩
  have hMT1 : (1 : ℝ) ≤ (M : ℝ) * T := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hMTeps : (1 : ℝ) ≤ ((M : ℝ) * T) ^ ε := Real.one_le_rpow hMT1 hε.le
  -- Case M = 1
  by_cases hM1 : M = 1
  · subst hM1
    have hIcc : Finset.Icc (1 + 1) (2 * 1) = {2} := by decide
    simp_rw [hIcc, Finset.sum_singleton]
    have hterm : ∀ i j : Fin R,
        ‖a 2 * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (2 : ℝ) : ℂ))‖ ^ 2 ≤ 1 := by
      intro i j
      rw [norm_mul, Complex.norm_exp]
      have hre : (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (2 : ℝ) : ℂ)).re = 0 :=
        lm_re_mul_I_ofReal (t i - t j) (Real.log (2 : ℝ))
      rw [hre, Real.exp_zero, mul_one]
      have h2 : ‖a 2‖ ≤ 1 := ha 2 (by decide)
      nlinarith [norm_nonneg (a 2)]
    have hsum : Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          ‖a 2 * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log ((2 : ℕ) : ℝ) : ℂ))‖ ^ 2)) ≤
        (R : ℝ) ^ 2 := by
      calc _ ≤ Finset.sum Finset.univ (fun _ : Fin R => Finset.sum Finset.univ (fun _ : Fin R => (1 : ℝ))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by simpa using hterm i j
        _ = (R : ℝ) ^ 2 := by simp [sq]
    have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
    have hbase : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 * (1 : ℝ) + (R : ℝ) * (1 : ℝ) ^ 2 := by
      nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ))]
    calc _ ≤ (R : ℝ) ^ 2 := hsum
      _ ≤ (1 * 1) * ((R : ℝ) ^ 2 * ((1 : ℕ) : ℝ) + (R : ℝ) * ((1 : ℕ) : ℝ) ^ 2) := by
          simp only [Nat.cast_one]; linarith
      _ ≤ (C * (((1 : ℕ) : ℝ) * T) ^ ε) *
            ((R : ℝ) ^ 2 * ((1 : ℕ) : ℝ) + (R : ℝ) * ((1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC1 hMTeps zero_le_one (by positivity)) (by positivity)
  -- Case M ≥ 2
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Step 1: Expand square, swap sums, drop |a_n| ≤ 1, majorize by gmBump^2, swap back
  let S_n : ℕ → ℕ → ℝ := fun n₁ n₂ =>
    ‖Finset.sum Finset.univ (fun i : Fin R =>
      Complex.exp ((t i : ℂ) * Complex.I * ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)))‖ ^ 2
  have hnorm_sq_expand : ∀ (S : Finset ℕ) (w : ℕ → ℂ),
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          ‖Finset.sum S (fun n =>
            w n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) =
      (Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
        w n₁ * star (w n₂) * ((S_n n₁ n₂ : ℝ) : ℂ)))).re := by
    intro S w
    have h1 : ∀ i j : Fin R,
        ‖Finset.sum S (fun n =>
          w n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2 =
        (Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
          w n₁ * star (w n₂) *
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
              ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ))))).re := by
      intro i j
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_mul, ← Complex.exp_conj, Complex.star_def]
      have hconj : starRingEnd ℂ (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ)) =
          -(((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ)) :=
        lm_conj_mul_I_ofReal (t i - t j) (Real.log (n₂ : ℝ))
      rw [hconj]
      calc w n₁ * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n₁ : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (w n₂) *
              Complex.exp (-(((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ))))
          = w n₁ * (starRingEnd ℂ) (w n₂) *
              (Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n₁ : ℝ) : ℂ)) *
              Complex.exp (-(((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ)))) := by ring
        _ = w n₁ * (starRingEnd ℂ) (w n₂) *
              Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [h1, ← Complex.re_sum]
    congr 1
    have hS_eq : ∀ n₁ n₂ : ℕ,
        ((S_n n₁ n₂ : ℝ) : ℂ) = Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
              ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)))) := by
      intro n₁ n₂
      dsimp [S_n]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((t j : ℂ) * Complex.I *
          ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)) =
          -((t j : ℂ) * Complex.I * ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)) :=
        lm_conj_mul_I_ofReal (t j) (Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ))
      rw [hconj, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hS_eq, Finset.mul_sum]
    calc Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
              w n₁ * star (w n₂) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ))))))
        = Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum S (fun n₁ => Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum S (fun n₂ =>
                w n₁ * star (w n₂) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                  ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)))))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = Finset.sum S (fun n₁ => Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum S (fun n₂ =>
                w n₁ * star (w n₂) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                  ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)))))) :=
          Finset.sum_comm
      _ = Finset.sum S (fun n₁ => Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum S (fun n₂ => Finset.sum Finset.univ (fun j : Fin R =>
              w n₁ * star (w n₂) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)))))) :=
          Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
              w n₁ * star (w n₂) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                ((Real.log (n₁ : ℝ) - Real.log (n₂ : ℝ) : ℝ) : ℂ)))))) :=
          Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
  have hstep1 :
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          ‖Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
            a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) ≤
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R => ‖gmSmoothW M (t i - t j)‖ ^ 2)) := by
    rw [hnorm_sq_expand (Finset.Icc (M + 1) (2 * M)) a]
    have hsmooth :
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R => ‖gmSmoothW M (t i - t j)‖ ^ 2)) =
        Finset.sum (Finset.Icc 1 (3 * M)) (fun n₁ =>
          Finset.sum (Finset.Icc 1 (3 * M)) (fun n₂ =>
            gmBump ((n₁ : ℝ) / (M : ℝ)) ^ 2 * gmBump ((n₂ : ℝ) / (M : ℝ)) ^ 2 * S_n n₁ n₂)) := by
      have h := hnorm_sq_expand (Finset.Icc 1 (3 * M)) (fun n => ((gmBump ((n : ℝ) / (M : ℝ)) ^ 2 : ℝ) : ℂ))
      have hlhs : Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            ‖Finset.sum (Finset.Icc 1 (3 * M)) (fun n =>
              ((gmBump ((n : ℝ) / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
                Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) =
          Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R => ‖gmSmoothW M (t i - t j)‖ ^ 2)) := by
        rfl
      rw [← hlhs, h]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsmooth]
    have hdrop : (Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₁ =>
        Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₂ =>
          a n₁ * star (a n₂) * ((S_n n₁ n₂ : ℝ) : ℂ)))).re ≤
        Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₁ =>
          Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₂ => S_n n₁ n₂)) := by
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun n₁ hn₁ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun n₂ hn₂ => ?_
      have h1 : (a n₁ * star (a n₂) * ((S_n n₁ n₂ : ℝ) : ℂ)).re ≤
          ‖a n₁ * star (a n₂) * ((S_n n₁ n₂ : ℝ) : ℂ)‖ := Complex.re_le_norm _
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
      have ha1 := ha n₁ hn₁
      have ha2 := ha n₂ hn₂
      have hprod : ‖a n₁‖ * ‖a n₂‖ ≤ 1 := by
        calc ‖a n₁‖ * ‖a n₂‖ ≤ 1 * 1 := mul_le_mul ha1 ha2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc (a n₁ * star (a n₂) * ((S_n n₁ n₂ : ℝ) : ℂ)).re
          ≤ (‖a n₁‖ * ‖a n₂‖) * S_n n₁ n₂ := h1
        _ ≤ 1 * S_n n₁ n₂ := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = S_n n₁ n₂ := one_mul _
    refine hdrop.trans ?_
    have hsub : Finset.Icc (M + 1) (2 * M) ⊆ Finset.Icc 1 (3 * M) := fun n hn => by
      rw [Finset.mem_Icc] at hn ⊢; omega
    have heq_on : Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₁ =>
        Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₂ => S_n n₁ n₂)) =
        Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₁ =>
          Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n₂ =>
            gmBump ((n₁ : ℝ) / (M : ℝ)) ^ 2 * gmBump ((n₂ : ℝ) / (M : ℝ)) ^ 2 * S_n n₁ n₂)) := by
      refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ => ?_
      have h1 : ((n₁ : ℝ) / (M : ℝ)) ∈ Set.Icc (1 : ℝ) 2 := by
        rw [Finset.mem_Icc] at hn₁
        exact ⟨(one_le_div hM_pos).mpr (by exact_mod_cast (by omega : M ≤ n₁)),
          (div_le_iff₀ hM_pos).mpr (by exact_mod_cast (by omega : n₁ ≤ 2 * M))⟩
      have h2 : ((n₂ : ℝ) / (M : ℝ)) ∈ Set.Icc (1 : ℝ) 2 := by
        rw [Finset.mem_Icc] at hn₂
        exact ⟨(one_le_div hM_pos).mpr (by exact_mod_cast (by omega : M ≤ n₂)),
          (div_le_iff₀ hM_pos).mpr (by exact_mod_cast (by omega : n₂ ≤ 2 * M))⟩
      rw [gmBump_one_of_mem_Icc h1, gmBump_one_of_mem_Icc h2]
      ring
    rw [heq_on]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity) |>
      le_trans (Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity))
  -- Step 2: Bound each ‖gmSmoothW M (t i - t j)‖^2 via lindelof_mellin_bound + decay of gmHhat
  have hsplit_term : ∀ i j : Fin R,
      ‖gmSmoothW M (t i - t j)‖ ^ 2 ≤
        2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * (M : ℝ) +
        2 * C_M ^ 2 * (M : ℝ) ^ 2 * (1 / (1 + |t i - t j|) ^ 2) := by
    intro i j
    set τ : ℝ := t i - t j
    set main : ℂ := ((M : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) * gmHhat τ 0
    have htri : ‖gmSmoothW M τ‖ ≤ ‖gmSmoothW M τ - main‖ + ‖main‖ := by
      simpa [sub_add_cancel] using norm_add_le (gmSmoothW M τ - main) main
    have hsq : ‖gmSmoothW M τ‖ ^ 2 ≤ 2 * ‖gmSmoothW M τ - main‖ ^ 2 + 2 * ‖main‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gmSmoothW M τ - main‖ - ‖main‖), norm_nonneg (gmSmoothW M τ)]
    have hτ_le : |τ| ≤ T := by
      have hi := hI i
      have hj := hI j
      exact abs_le.mpr ⟨by dsimp [τ]; linarith [hi.1, hj.2], by dsimp [τ]; linarith [hi.2, hj.1]⟩
    have h1τ : 1 + |τ| ≤ 2 * T := by linarith
    have herr : ‖gmSmoothW M τ - main‖ ^ 2 ≤
        C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * (M : ℝ) := by
      have h1 := hLM M τ hM2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hMpow : ((M : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) ^ 2 = (M : ℝ) ^ ε * (M : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le,
          show ((1 : ℝ) / 2 + ε / 2) * 2 = ε + 1 by ring, Real.rpow_add hM_pos, Real.rpow_one]
      have hτpow : ((1 + |τ|) ^ (ε / 2)) ^ 2 ≤ (2 : ℝ) ^ ε * T ^ ε := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show (ε / 2) * 2 = ε by ring, ← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) h1τ hε.le
      calc ‖gmSmoothW M τ - main‖ ^ 2
          ≤ (C₁ * (M : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) * (1 + |τ|) ^ (ε / 2)) ^ 2 := h2
        _ = C₁ ^ 2 * ((M : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) ^ 2 * ((1 + |τ|) ^ (ε / 2)) ^ 2 := by ring
        _ ≤ C₁ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ)) * ((2 : ℝ) ^ ε * T ^ ε) := by
            rw [hMpow]
            exact mul_le_mul_of_nonneg_left hτpow (by positivity)
        _ = C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) ^ ε * T ^ ε) * (M : ℝ) := by ring
        _ = C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * (M : ℝ) := by
            rw [Real.mul_rpow hM_pos.le (by linarith)]
    have hmain_bd : ‖main‖ ^ 2 ≤ C_M ^ 2 * (M : ℝ) ^ 2 * (1 / (1 + |τ|) ^ 2) := by
      dsimp [main]
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
      have hre : ((τ : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ)).re = 0 :=
        lm_re_mul_I_ofReal τ (Real.log (M : ℝ))
      rw [hre, Real.exp_zero, mul_one, ← lm_M_one_add_I_eq_gmHhat]
      have hdec := hdecay 1 (by norm_num) τ
      have h1 : 1 + |τ| ≤ (1 + |τ|) ^ 3 := by
        nlinarith [show 1 ≤ 1 + |τ| by linarith [abs_nonneg τ], sq_nonneg (1 + |τ|)]
      have hMle : ‖lm_M (1 + (τ : ℂ) * Complex.I)‖ ≤ C_M / (1 + |τ|) :=
        le_trans (by simpa using hdec) (div_le_div_of_nonneg_left hCM.le (by positivity) h1)
      have hsq' := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hMle hM_pos.le) 2
      calc ((M : ℝ) * ‖lm_M (1 + (τ : ℂ) * Complex.I)‖) ^ 2
          ≤ ((M : ℝ) * (C_M / (1 + |τ|))) ^ 2 := hsq'
        _ = C_M ^ 2 * (M : ℝ) ^ 2 * (1 / (1 + |τ|) ^ 2) := by
            rw [mul_pow, div_pow]; ring
    linarith
  have hsum_bd :
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R => ‖gmSmoothW M (t i - t j)‖ ^ 2)) ≤
      2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ)) +
      8 * C_M ^ 2 * ((R : ℝ) * (M : ℝ) ^ 2) := by
    calc Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R => ‖gmSmoothW M (t i - t j)‖ ^ 2))
        ≤ Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              (2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * (M : ℝ) +
               2 * C_M ^ 2 * (M : ℝ) ^ 2 * (1 / (1 + |t i - t j|) ^ 2)))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsplit_term i j
      _ = (Finset.sum Finset.univ (fun _ : Fin R =>
            Finset.sum Finset.univ (fun _ : Fin R =>
              2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * (M : ℝ)))) +
          (Finset.sum Finset.univ (fun i : Fin R =>
            (2 * C_M ^ 2 * (M : ℝ) ^ 2) *
              Finset.sum Finset.univ (fun j : Fin R => (1 : ℝ) / (1 + |t i - t j|) ^ 2))) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ)) +
          Finset.sum Finset.univ (fun _ : Fin R => (2 * C_M ^ 2 * (M : ℝ) ^ 2) * 4) := by
          have h1 : Finset.sum Finset.univ (fun _ : Fin R =>
              Finset.sum Finset.univ (fun _ : Fin R =>
                2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * (M : ℝ))) =
              2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ)) := by
            simp [nsmul_eq_mul]; ring
          have h2 : Finset.sum Finset.univ (fun i : Fin R =>
              (2 * C_M ^ 2 * (M : ℝ) ^ 2) *
                Finset.sum Finset.univ (fun j : Fin R => (1 : ℝ) / (1 + |t i - t j|) ^ 2)) ≤
              Finset.sum Finset.univ (fun _ : Fin R => (2 * C_M ^ 2 * (M : ℝ) ^ 2) * 4) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (lm_sep_inv_sq_sum_le hS i) (by positivity)
          linarith
      _ = 2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ)) +
          8 * C_M ^ 2 * ((R : ℝ) * (M : ℝ) ^ 2) := by
          simp [nsmul_eq_mul]; ring
  have hCa : 2 * C₁ ^ 2 * (2 : ℝ) ^ ε ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCb : 8 * C_M ^ 2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  refine hstep1.trans (hsum_bd.trans ?_)
  have hA : 2 * C₁ ^ 2 * (2 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ)) ≤
      C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hCa (by positivity)
  have hB : 8 * C_M ^ 2 * ((R : ℝ) * (M : ℝ) ^ 2) ≤
      C * ((M : ℝ) * T) ^ ε * ((R : ℝ) * (M : ℝ) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc 8 * C_M ^ 2 = 8 * C_M ^ 2 * 1 := (mul_one _).symm
      _ ≤ C * ((M : ℝ) * T) ^ ε := mul_le_mul hCb hMTeps zero_le_one (by positivity)
  linarith


end
end GMProof
