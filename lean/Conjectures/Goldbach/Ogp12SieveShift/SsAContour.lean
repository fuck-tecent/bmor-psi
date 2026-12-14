import Conjectures.Goldbach.Ogp12SieveShift.SsAMean

-- Portions adapted from Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron.
namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped BigOperators Classical Topology
open Complex MeasureTheory Metric Set
noncomputable section


theorem perronMean_left {D : ℂ → ℂ} {X0 T σ1 C : ℝ} (hX0_pos : 0 < X0)
    (hT_pos : 0 < T) (hσ : 1 / 2 < σ1) (hC : 0 < C)
    (hD : ∀ s : ℂ, σ1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖D s‖ ≤ C)
    (hσ' : σ1 ≤ 2) :
    let g := fun s : ℂ => D s * ((X0 : ℂ) ^ s) / s
    ‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C * X0 ^ σ1) * (6 * Real.log (1 + T)) := by
  intro g
  have hbd : ∀ t ∈ Set.Ioc (-T) T,
      ‖g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (C * X0 ^ σ1) * (3 / (1 + |t|)) := by
    intro t ht
    have ht_le : |t| ≤ T := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    dsimp [g]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0_pos]
    have hre : ((σ1 : ℂ) + (t : ℂ) * Complex.I).re = σ1 := by simp
    have him : ((σ1 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [hre]
    have hD' := hD ((σ1 : ℂ) + (t : ℂ) * Complex.I)
      (by rw [hre]) (by rw [hre]; exact hσ') (by rw [him]; exact ht_le)
    have hden : (1 + |t|) / 3 ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
      have h1 : σ1 ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((σ1 : ℂ) + (t : ℂ) * Complex.I)
        rw [hre, abs_of_pos (by linarith)] at this
        exact this
      have h2 : |t| ≤ ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((σ1 : ℂ) + (t : ℂ) * Complex.I)
        simpa using this
      have h3 : 1 + |t| ≤ 3 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
        calc 1 + |t| ≤ 2 * σ1 + |t| := by linarith
          _ ≤ 2 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ + ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by
              exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          _ = 3 * ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ := by ring
      linarith [h3]
    have hnum : ‖D ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 ≤
        C * X0 ^ σ1 :=
      mul_le_mul hD' le_rfl (Real.rpow_nonneg hX0_pos.le _) hC.le
    have hdiv : ‖D ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 / ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖ ≤
        (C * X0 ^ σ1) / ((1 + |t|) / 3) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    calc ‖D ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ * X0 ^ σ1 / ‖(σ1 : ℂ) + (t : ℂ) * Complex.I‖
        ≤ (C * X0 ^ σ1) / ((1 + |t|) / 3) := hdiv
      _ = (C * X0 ^ σ1) * (3 / (1 + |t|)) := by
          rw [div_div_eq_mul_div, mul_div_assoc]
  have hint_inv : IntervalIntegrable (fun t : ℝ => (C *
      X0 ^ σ1) * (3 / (1 + |t|))) volume (-T) T :=
    (continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs)
      fun t => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)))).intervalIntegrable _ _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T) (ae_of_all _ hbd) hint_inv
  rw [intervalIntegral.integral_const_mul] at h1
  -- Compute ∫_{-T}^T 3 / (1 + |t|) dt = 6 * log (1 + T) ≤ 15 * log (2 * q * X)
  have hint_2 : (∫ t in (-T)..T, 3 / (1 + |t|)) = 6 * Real.log (1 + T) := by
    have hcont : Continuous (fun t : ℝ => 3 / (1 + |t|)) :=
      continuous_const.div (continuous_const.add continuous_abs)
        fun t => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
    have hpos_int : (∫ t in (0 : ℝ)..T, 3 / (1 + |t|)) = 3 * Real.log (1 + T) := by
      have heq : Set.EqOn (fun t : ℝ => 3 / (1 + |t|)) (fun t : ℝ => 3 / (1 + t)) (Set.uIcc 0 T) := by
        intro t ht; rw [Set.uIcc_of_le hT_pos.le] at ht; simp [abs_of_nonneg ht.1]
      rw [intervalIntegral.integral_congr heq]
      have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun u : ℝ => 3 * Real.log (1 + u)) (3 / (1 + t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hT_pos.le] at ht
        have h := (((hasDerivAt_id t).const_add 1).log (by linarith [ht.1] : 1 + t ≠ 0)).const_mul 3
        simpa [div_eq_mul_inv] using h
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
          fun t ht => by
            rw [Set.uIcc_of_le hT_pos.le] at ht
            change (1 : ℝ) + t ≠ 0
            linarith [ht.1]).intervalIntegrable)
      rw [hftc]; simp
    have hneg_int : (∫ t in (-T)..0, 3 / (1 + |t|)) = 3 * Real.log (1 + T) := by
      have hsym := intervalIntegral.integral_comp_neg (f := fun t : ℝ => 3 / (1 + |t|)) (a := -T) (b := 0)
      simp only [neg_neg, neg_zero, abs_neg] at hsym
      rw [hsym, hpos_int]
    rw [hneg_int, hpos_int]; ring
  rw [hint_2] at h1
  exact h1

theorem perronMean_horizontal {D : ℂ → ℂ} {X0 T σ1 C : ℝ} (hX0 : 1 ≤ X0)
    (hT_pos : 0 < T) (hσ : 1 / 2 < σ1) (hC : 0 < C)
    (hD : ∀ s : ℂ, σ1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖D s‖ ≤ C)
    (hσ' : σ1 ≤ 2) (hT : X0^2 ≤ T) (sgn : ℝ) (hsgn : |sgn| = T) :
    let g := fun s : ℂ => D s * ((X0 : ℂ) ^ s) / s
    ‖∫ x in σ1..2, g ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤ C * 2 := by
  intro g
  let σ0 : ℝ := 2
  have hX0_pos : 0 < X0 := by linarith
  have hbd : ∀ x ∈ Set.uIoc σ1 σ0,
      ‖g ((x : ℂ) + (sgn : ℂ) * Complex.I)‖ ≤
        C := by
    intro x hx
    rw [Set.uIoc_of_le (by exact hσ')] at hx
    dsimp [g]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0_pos]
    have hre : ((x : ℂ) + (sgn : ℂ) * Complex.I).re = x := by simp
    have him : ((x : ℂ) + (sgn : ℂ) * Complex.I).im = sgn := by simp
    rw [hre]
    have hD' := hD ((x : ℂ) + (sgn : ℂ) * Complex.I)
      (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2) (by rw [him]; exact hsgn.le)
    have hX0x : X0 ^ x ≤ T := by
      calc X0 ^ x ≤ X0 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX0 hx.2
        _ = X0 ^ 2 := Real.rpow_two X0
        _ ≤ T := hT
    have hden : T ≤ ‖(x : ℂ) + (sgn : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * Complex.I)
      simpa [hsgn] using this
    calc
      _ ≤ C * T / T :=
        div_le_div₀ (by positivity) (mul_le_mul hD' hX0x (Real.rpow_nonneg hX0_pos.le _) hC.le) hT_pos hden
      _ = C := mul_div_cancel_right₀ C hT_pos.ne'
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |σ0 - σ1| ≤ 2 := by dsimp [σ0]; rw [abs_le]; constructor <;> linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hlen hC.le)

theorem perronMean_bound {D : ℂ → ℂ} {X0 T σ1 C : ℝ} (hX0 : 1 ≤ X0)
    (hT : X0^2 ≤ T) (hσ : 1 / 2 < σ1) (hC : 0 < C)
    (hD : ∀ s : ℂ, σ1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖D s‖ ≤ C)
    (hd : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ D s)
    (hσ' : σ1 ≤ 2) (hL : 1 ≤ Real.log (1 + T)) :
    ‖perronMean D X0 T‖ ≤ 10 * C * (X0 ^ σ1) * Real.log (1 + T) := by
  let σ0 : ℝ := 2
  have hX0_pos : 0 < X0 := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL_pos : 0 < Real.log (1 + T) := by linarith
  let g : ℂ → ℂ := fun s => D s * ((X0 : ℂ) ^ s) / s
  have hg_diff : DifferentiableOn ℂ g (Set.uIcc σ1 σ0 ×ℂ Set.uIcc (-T) T) := by
    intro s hs
    have hs_re : σ1 ≤ s.re := by
      have := hs.1; rw [Set.uIcc_of_le (by exact hσ')] at this; exact this.1
    have hs_gt : (1 / 2 : ℝ) < s.re := by linarith
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_gt; simp at hs_gt; linarith
    have h1 : DifferentiableAt ℂ D s := hd s hs_gt
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (X0 : ℂ) ^ w) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX0_pos.ne'))).differentiableAt
    exact ((h1.mul h2).div differentiableAt_id hs_ne0).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) ((σ0 : ℂ) + (T : ℂ) * Complex.I) (by
      have hz : ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).re = σ1 := by simp
      have hw : ((σ0 : ℂ) + (T : ℂ) * Complex.I).re = σ0 := by simp
      have hzi : ((σ1 : ℂ) + ((-T : ℝ) : ℂ) * Complex.I).im = -T := by simp
      have hwi : ((σ0 : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
      rw [hz, hw, hzi, hwi]; exact hg_diff)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at hrect
  have hI_eq : Complex.I * (∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
      (∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    linear_combination hrect
  have hleft := perronMean_left hX0_pos hT_pos hσ hC hD hσ'
  have htop := perronMean_horizontal hX0 hT_pos hσ hC hD hσ' hT T (abs_of_pos hT_pos)
  have hbot := perronMean_horizontal hX0 hT_pos hσ hC hD hσ' hT (-T)
    (by rw [abs_neg,abs_of_pos hT_pos])
  have hOne : C ≤ C * X0 ^ σ1 * Real.log (1 + T) :=
    le_trans (le_mul_of_one_le_right hC.le (Real.one_le_rpow hX0 (by linarith)))
      (le_mul_of_one_le_right (by positivity) hL)
  have hnorm_I : ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      10 * C * (X0 ^ σ1) * Real.log (1 + T) := by
    have h1 : ‖Complex.I * (∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I))‖ =
        ‖∫ t in (-T)..T, g ((σ0 : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [norm_mul, norm_I, one_mul]
    rw [← h1, hI_eq]
    calc ‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
            (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
            (∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))‖
        ≤ ‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)) +
            (∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
          ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.I * (∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I))‖ +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
          ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
            exact add_le_add (norm_add_le _ _) le_rfl
      _ = (‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ +
            ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
          ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_I, one_mul]
      _ ≤ _ := by
        change ‖∫ t in (-T)..T, g ((σ1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ _ at hleft
        change ‖∫ x in σ1..σ0, g ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤ _ at htop
        change ‖∫ x in σ1..σ0, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ _ at hbot
        linarith only [hleft, htop, hbot, hOne]
  unfold perronMean
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h2pi_ge)) ?_
  simpa [σ0, g] using hnorm_I

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
