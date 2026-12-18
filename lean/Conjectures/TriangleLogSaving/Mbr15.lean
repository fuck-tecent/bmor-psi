import Conjectures.TriangleLogSaving.Mbr15.Analytic

namespace Conjectures.TriangleLogSaving.Mbr15Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Helper inequalities for Mbr15 -/

lemma nat_le_fifteen_pow (r : ℕ) : (r : ℝ) ≤ (15 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (15 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]; push_cast; linarith only [ih, h1]

lemma norm_pow_sub_pow_le' {u v : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (r : ℕ) :
    ‖u ^ r - v ^ r‖ ≤ (r : ℝ) * M ^ (r - 1) * ‖u - v‖ := by
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  induction r with
  | zero => simp
  | succ k ih =>
    have hrew : u ^ (k + 1) - v ^ (k + 1) = u ^ k * (u - v) + (u ^ k - v ^ k) * v := by ring
    rw [hrew]
    have htri := norm_add_le (u ^ k * (u - v)) ((u ^ k - v ^ k) * v)
    rw [norm_mul, norm_mul, norm_pow] at htri
    have h1 : ‖u‖ ^ k * ‖u - v‖ ≤ M ^ k * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu k) (norm_nonneg _)
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, sub_self, norm_zero, zero_mul, add_zero, Nat.sub_self] at htri ⊢
      push_cast; linarith only [htri]
    | succ m =>
      have h2 : ‖u ^ (m + 1) - v ^ (m + 1)‖ * ‖v‖ ≤ (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) * M :=
        mul_le_mul ih hv (norm_nonneg _) (by positivity)
      have hpow : M ^ m * M = M ^ (m + 1) := by rw [pow_succ]
      simp only [Nat.add_sub_cancel]
      have hcast : (((m + 1 + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hrew2 : (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) * M =
          ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖u - v‖ := by rw [← hpow]; ring
      linarith only [htri, h1, h2, hrew2]

lemma abel_sum_zero_boundary_complex (f : ℕ → ℂ) (z : ℂ) (N : ℕ)
    (h0 : f 0 = 0) (hN : f N = 0) :
    (1 - z) * (∑ j ∈ Finset.range N, f j * z ^ j) =
      ∑ j ∈ Finset.range N, (f (j + 1) - f j) * z ^ (j + 1) := by
  have h1 : (∑ j ∈ Finset.range N, f j * z ^ j) =
      ∑ j ∈ Finset.range N, f (j + 1) * z ^ (j + 1) := by
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [h0, zero_mul, add_zero, hN]
  rw [sub_mul, one_mul, Finset.mul_sum]
  conv_lhs =>
    arg 1
    rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma abs_log_one_add_two_t_Icc {t : ℝ} (ht1 : -(3 / 8 : ℝ) ≤ t) (ht2 : t ≤ 3 / 8) :
    -(7 / 5 : ℝ) ≤ Real.log (1 + 2 * t) ∧ Real.log (1 + 2 * t) ≤ 3 / 5 := by
  have hpos : 0 < 1 + 2 * t := by linarith only [ht1]
  constructor
  · have h1 : (1 / 4 : ℝ) ≤ 1 + 2 * t := by linarith only [ht1]
    have h2 : Real.log (1 / 4) ≤ Real.log (1 + 2 * t) := Real.log_le_log (by norm_num) h1
    have h3 : -(7 / 5 : ℝ) ≤ Real.log (1 / 4) := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
      have hpos_e : 0 < Real.exp (7 / 5) := Real.exp_pos _
      rw [Real.exp_neg, inv_le_comm₀ hpos_e (by norm_num)]
      have h5 : (4 : ℝ) ^ 5 ≤ (Real.exp (7 / 5)) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hpow : (2.7 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
        have hnum : (4 : ℝ) ^ 5 ≤ (2.7 : ℝ) ^ 7 := by norm_num
        have harg : (5 : ℕ) * (7 / 5 : ℝ) = 7 := by norm_num
        rw [harg, h7]; linarith only [hnum, hpow]
      have hlt : (4 : ℝ) ≤ Real.exp (7 / 5) := by
        by_contra hcon; push Not at hcon
        have := pow_lt_pow_left₀ hcon (Real.exp_pos _).le (by norm_num : 5 ≠ 0)
        linarith only [this, h5]
      linarith only [hlt]
    linarith only [h2, h3]
  · have h1 : 1 + 2 * t ≤ 7 / 4 := by linarith only [ht2]
    have h2 : Real.log (1 + 2 * t) ≤ Real.log (7 / 4) := Real.log_le_log hpos h1
    have h3 : Real.log (7 / 4) ≤ 3 / 5 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 7 / 4)]
      have h5 : (7 / 4 : ℝ) ^ 5 ≤ (Real.exp (3 / 5)) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have h3e : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hpow : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
        have hnum : (7 / 4 : ℝ) ^ 5 ≤ (2.7 : ℝ) ^ 3 := by norm_num
        have harg : (5 : ℕ) * (3 / 5 : ℝ) = 3 := by norm_num
        rw [harg, h3e]; linarith only [hnum, hpow]
      by_contra hcon; push Not at hcon
      have := pow_lt_pow_left₀ hcon (Real.exp_pos _).le (by norm_num : 5 ≠ 0)
      linarith only [this, h5]
    linarith only [h2, h3]

/-! ### Anti-resonant bound: entire w_pos contribution is O_ψ(1 / T) -/

lemma antiresonant_mid_bound (i : ℕ) {M1 : ℝ} (hM1_nn : 0 ≤ M1)
    (hM1_bd : ∀ x : ℝ, |iteratedDeriv 1 ψ x| ≤ M1) :
    let T : ℕ := Tseq i
    let ω : ℝ := 3 * Real.log (T : ℝ) - Real.log 2
    let w_pos : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (ω * (j : ℝ))
    ‖∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_pos j * w_pos k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)‖ ≤
      4 * (M1 + 15000) ^ 2 / (T : ℝ) := by
  intro T ω w_pos
  have hT_big : (10 : ℝ) ^ 20 ≤ (T : ℝ) := Tseq_ge i
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  have hT100 : 100 ≤ T := by
    have : (100 : ℝ) ≤ (T : ℝ) := by linarith only [hT_big, (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 20)]
    exact_mod_cast this
  have hw_bd : ∀ j < T, ‖w_pos j‖ ≤ 1 := fun j _ => by
    dsimp only [w_pos]
    rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]
    exact ψ_le_one _
  -- Pointwise 1-step Abel bound on S_rW T r w_pos (1/2 + t)
  have hSr_pt : ∀ (r : ℕ) (t : ℝ), t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) →
      ‖S_rW T r w_pos (1 / 2 + t)‖ ≤ (M1 + 15000) * (1 / 1000 : ℝ) ^ r := by
    intro r t ht
    have hlog : 3 * Real.log (T : ℝ) + Real.log (1 / 2 + t) = ω + Real.log (1 + 2 * t) := by
      have hpos : 0 < 1 + 2 * t := by linarith only [ht.1]
      rw [show (1 / 2 : ℝ) + t = (1 + 2 * t) / 2 by ring, Real.log_div hpos.ne' (by norm_num)]; dsimp only [ω]; ring
    set z : ℂ := E (2 * ω + Real.log (1 + 2 * t))
    set f : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r
    have hfac : S_rW T r w_pos (1 / 2 + t) =
        E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * ∑ j ∈ Finset.range T, f j * z ^ j := by
      unfold S_rW
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w_pos, f, z]
      rw [hlog]
      have hpow : (E (2 * ω + Real.log (1 + 2 * t))) ^ j = E ((j : ℝ) * (2 * ω + Real.log (1 + 2 * t))) := by
        unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow]
      have hE : E (ω * (j : ℝ)) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * t))) =
          E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * E ((j : ℝ) * (2 * ω + Real.log (1 + 2 * t))) := by
        rw [← E_add, ← E_add]; congr 1; ring
      calc
        ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E (ω * (j : ℝ)) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
            E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * t)))
          = ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
              (E (ω * (j : ℝ)) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * t)))) := by ring
        _ = ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
              (E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * E ((j : ℝ) * (2 * ω + Real.log (1 + 2 * t)))) := by rw [hE]
        _ = E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) *
              (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
                E ((j : ℝ) * (2 * ω + Real.log (1 + 2 * t)))) := by ring
    rw [hfac, norm_mul, norm_E, one_mul]
    have hlog_bds := abs_log_one_add_two_t_Icc (by linarith only [ht.1]) ht.2
    have h1mz : 1 ≤ ‖(1 : ℂ) - z‖ := norm_one_sub_E_two_omega_ge i hlog_bds.1 hlog_bds.2
    have hf0 : f 0 = 0 := by
      dsimp only [f]; rw [Nat.cast_zero, zero_div, ψ_eq_zero_of_le (by norm_num), Complex.ofReal_zero, zero_mul]
    have hfT : f T = 0 := by
      dsimp only [f]; rw [div_self hTpos.ne', ψ_eq_zero_of_ge (by norm_num), Complex.ofReal_zero, zero_mul]
    have hstep := abel_sum_zero_boundary_complex f z T hf0 hfT
    have hnorm_le : ‖∑ j ∈ Finset.range T, f j * z ^ j‖ ≤
        ∑ j ∈ Finset.range T, ‖f (j + 1) - f j‖ := by
      have h1 : ‖∑ j ∈ Finset.range T, f j * z ^ j‖ ≤
          ‖(1 : ℂ) - z‖ * ‖∑ j ∈ Finset.range T, f j * z ^ j‖ := by
        have := mul_le_mul_of_nonneg_right h1mz (norm_nonneg (∑ j ∈ Finset.range T, f j * z ^ j))
        linarith only [this]
      rw [← norm_mul, hstep] at h1
      refine h1.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_pow]; dsimp only [z]; rw [norm_E, one_pow, mul_one]
    refine hnorm_le.trans ?_
    have hdiff_pt : ∀ j ∈ Finset.range T, ‖f (j + 1) - f j‖ ≤ (M1 + 15000) * (1 / 1000 : ℝ) ^ r / (T : ℝ) := by
      intro j _
      by_cases hboth : ψ ((j : ℝ) / (T : ℝ)) = 0 ∧ ψ (((j + 1 : ℕ) : ℝ) / (T : ℝ)) = 0
      · dsimp only [f]; rw [hboth.1, hboth.2, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, norm_zero]
        positivity
      · -- At least one of j/T, (j+1)/T is inside (1/2 - 1/10000, 1/2 + 1/10000), so both have |x - 1/2| <= 2/10000
        have hrad_both : |(T : ℝ) + (j : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 10000 : ℝ) * (T : ℝ) ∧
            |(T : ℝ) + ((j + 1 : ℕ) : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 10000 : ℝ) * (T : ℝ) := by
          have h1T : (1 : ℝ) ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
            linarith only [hT_big, (by norm_num : (1 : ℝ) ≤ (1 / 10000 : ℝ) * (10 : ℝ) ^ 20)]
          have hnear : ∀ u : ℝ, ψ (u / (T : ℝ)) ≠ 0 → |(T : ℝ) + u - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
            intro u hu
            have habs : |u / (T : ℝ) - 1 / 2| < 1 / 10000 := by
              by_contra hge; push Not at hge; exact hu (ψ_eq_zero_of_abs hge)
            have hrew : (T : ℝ) + u - (3 / 2 : ℝ) * (T : ℝ) = (u / (T : ℝ) - 1 / 2) * (T : ℝ) := by
              field_simp [hTpos.ne']; ring
            rw [hrew, abs_mul, abs_of_pos hTpos]
            exact mul_le_mul_of_nonneg_right habs.le hTpos.le
          rw [not_and_or] at hboth
          rcases hboth with hne1 | hne2
          · have ha := hnear (j : ℝ) hne1
            have hb : |(T : ℝ) + ((j + 1 : ℕ) : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 10000 : ℝ) * (T : ℝ) := by
              push_cast; rw [abs_le] at ha ⊢; constructor <;> linarith only [ha.1, ha.2, h1T]
            exact ⟨ha.trans (by linarith only [hTpos]), hb⟩
          · have hb := hnear ((j + 1 : ℕ) : ℝ) hne2
            have ha : |(T : ℝ) + (j : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 10000 : ℝ) * (T : ℝ) := by
              push_cast at hb; rw [abs_le] at hb ⊢; constructor <;> linarith only [hb.1, hb.2, h1T]
            exact ⟨ha, hb.trans (by linarith only [hTpos])⟩
        have hw1 : ‖wFn T ((T : ℝ) + (j : ℝ))‖ ≤ 1 / 15000 := by
          have h := norm_wFn_le hT100 hrad_both.1
          linarith only [h, show (2 / 10000 : ℝ) / 3 = 1 / 15000 by norm_num]
        have hw2 : ‖wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ))‖ ≤ 1 / 15000 := by
          have h := norm_wFn_le hT100 hrad_both.2
          linarith only [h, show (2 / 10000 : ℝ) / 3 = 1 / 15000 by norm_num]
        have hψ_diff : |ψ (((j + 1 : ℕ) : ℝ) / (T : ℝ)) - ψ ((j : ℝ) / (T : ℝ))| ≤ M1 / (T : ℝ) := by
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := ψ)
            (fun y _ => (ψ_contDiff.differentiable (by simp)).differentiableAt)
            (fun y _ => by rw [Real.norm_eq_abs, ← iteratedDeriv_one]; exact hM1_bd y)
            convex_univ (Set.mem_univ ((j : ℝ) / (T : ℝ))) (Set.mem_univ (((j + 1 : ℕ) : ℝ) / (T : ℝ)))
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          have hstep1 : (((j + 1 : ℕ) : ℝ) / (T : ℝ)) - ((j : ℝ) / (T : ℝ)) = 1 / (T : ℝ) := by
            push_cast; field_simp [hTpos.ne']; ring
          rw [hstep1, abs_of_pos (one_div_pos.mpr hTpos)] at hmv
          linarith only [hmv, show M1 * (1 / (T : ℝ)) = M1 / (T : ℝ) by ring]
        have hw_diff : ‖wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ)) - wFn T ((T : ℝ) + (j : ℝ))‖ ≤ 1 / (3 * (T : ℝ)) := by
          unfold wFn
          have hrew : (-Complex.I * (((T : ℝ) + ((j + 1 : ℕ) : ℝ) - 3 / 2 * (T : ℝ) : ℝ) : ℂ) /
              (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) -
              (-Complex.I * (((T : ℝ) + (j : ℝ) - 3 / 2 * (T : ℝ) : ℝ) : ℂ) /
              (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) =
              (-Complex.I) / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [← sub_div]; congr 1; push_cast; ring
          rw [hrew, norm_div, norm_neg, Complex.norm_I]
          have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
            have h := norm_one_add_mul_I_ge (3 * (T : ℝ)); rwa [abs_of_pos (by positivity)] at h
          exact one_div_le_one_div_of_le (by positivity) hden
        have hpow_diff : ‖(wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ))) ^ r - (wFn T ((T : ℝ) + (j : ℝ))) ^ r‖ ≤
            15000 * (1 / 1000 : ℝ) ^ r / (T : ℝ) := by
          have h1 := norm_pow_sub_pow_le' hw2 hw1 r
          cases r with
          | zero => simp; positivity
          | succ m =>
            simp only [Nat.add_sub_cancel] at h1
            have hm := mul_le_mul_of_nonneg_left hw_diff (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) * (1 / 15000 : ℝ) ^ m)
            have htot := h1.trans hm
            have hr15 : ((m + 1 : ℕ) : ℝ) ≤ (15 : ℝ) ^ (m + 1) := nat_le_fifteen_pow (m + 1)
            have hcalc : ((m + 1 : ℕ) : ℝ) * (1 / 15000 : ℝ) ^ m * (1 / (3 * (T : ℝ))) ≤
                15000 * (1 / 1000 : ℝ) ^ (m + 1) / (T : ℝ) := by
              have hA : ((m + 1 : ℕ) : ℝ) * (1 / 15000 : ℝ) ^ (m + 1) ≤ (1 / 1000 : ℝ) ^ (m + 1) := by
                have h2 := mul_le_mul_of_nonneg_right hr15 (by positivity : 0 ≤ (1 / 15000 : ℝ) ^ (m + 1))
                have h3 : (15 : ℝ) ^ (m + 1) * (1 / 15000 : ℝ) ^ (m + 1) = (1 / 1000 : ℝ) ^ (m + 1) := by
                  rw [← mul_pow]; congr 1; norm_num
                linarith only [h2, h3]
              have hrew : ((m + 1 : ℕ) : ℝ) * (1 / 15000 : ℝ) ^ m * (1 / (3 * (T : ℝ))) =
                  5000 * (((m + 1 : ℕ) : ℝ) * (1 / 15000 : ℝ) ^ (m + 1)) / (T : ℝ) := by
                rw [pow_succ]; field_simp [hTpos.ne']; ring
              rw [hrew]
              have h5 := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 5000)
              have h5d := div_le_div_of_nonneg_right h5 hTpos.le
              have h15 : 5000 * (1 / 1000 : ℝ) ^ (m + 1) / (T : ℝ) ≤ 15000 * (1 / 1000 : ℝ) ^ (m + 1) / (T : ℝ) :=
                div_le_div_of_nonneg_right (by linarith only [(by positivity : (0 : ℝ) ≤ (1 / 1000 : ℝ) ^ (m + 1))]) hTpos.le
              exact h5d.trans h15
            exact htot.trans hcalc
        -- Combine via triangle inequality f(j+1) - f(j) = (ψ(j+1) - ψ(j)) * w(j+1)^r + ψ(j) * (w(j+1)^r - w(j)^r)
        dsimp only [f]
        rw [show ((ψ (((j + 1 : ℕ) : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ))) ^ r -
              ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r =
            (((ψ (((j + 1 : ℕ) : ℝ) / (T : ℝ)) - ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ)) * (wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ))) ^ r +
            ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * ((wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ))) ^ r - (wFn T ((T : ℝ) + (j : ℝ))) ^ r) by
          push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (ψ_nonneg _)]
        have hw2_pow : ‖wFn T ((T : ℝ) + ((j + 1 : ℕ) : ℝ))‖ ^ r ≤ (1 / 1000 : ℝ) ^ r :=
          pow_le_pow_left₀ (norm_nonneg _) (hw2.trans (by norm_num)) r
        have hpart1 := mul_le_mul hψ_diff hw2_pow (by positivity) (by positivity)
        have hpart2 := mul_le_mul (ψ_le_one ((j : ℝ) / (T : ℝ))) hpow_diff (norm_nonneg _) (by norm_num)
        rw [one_mul] at hpart2
        linarith only [hpart1, hpart2,
          show M1 / (T : ℝ) * (1 / 1000 : ℝ) ^ r + 15000 * (1 / 1000 : ℝ) ^ r / (T : ℝ) =
            (M1 + 15000) * (1 / 1000 : ℝ) ^ r / (T : ℝ) by ring]
    refine (Finset.sum_le_sum hdiff_pt).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
  -- Bound midTermW T m w_pos and sum over all m >= 0
  have hmid_bd : ∀ m : ℕ, ‖midTermW T m w_pos‖ ≤ (4 / 3 : ℝ) * (M1 + 15000) ^ 2 / (T : ℝ) * (1 / 500 : ℝ) ^ m := by
    intro m
    unfold midTermW
    rw [norm_mul, norm_div, norm_one]
    have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
      have h := norm_one_add_mul_I_ge (3 * (T : ℝ)); rwa [abs_of_pos (by positivity)] at h
    have hinv : 1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / (3 * (T : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have hsum_le :
        ‖∑ r ∈ Finset.range (m + 1), ((Nat.choose m r : ℕ) : ℂ) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w_pos u * S_rW T (m - r) w_pos (1 - u)‖ ≤
          4 * (M1 + 15000) ^ 2 * (1 / 500 : ℝ) ^ m := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range (m + 1),
          ‖((Nat.choose m r : ℕ) : ℂ) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w_pos u * S_rW T (m - r) w_pos (1 - u)‖ ≤
            (Nat.choose m r : ℝ) * (4 * (M1 + 15000) ^ 2 * (1 / 1000 : ℝ) ^ m) := by
        intro r hr
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * (M1 + 15000) ^ 2 * (1 / 1000 : ℝ) ^ m)
          (fun u hu => by
            rw [Set.uIoc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at hu
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hpos : 0 < Real.sqrt (u * (1 - u)) :=
              Real.sqrt_pos.mpr (mul_pos (by linarith only [hu.1]) (by linarith only [hu.2]))
            have hge : 1 / 4 ≤ Real.sqrt (u * (1 - u)) := by
              rw [Real.le_sqrt (by norm_num) (by nlinarith only [hu.1, hu.2])]; nlinarith only [hu.1, hu.2]
            have hwt : |χ u / Real.sqrt (u * (1 - u))| ≤ 4 := by
              rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds u).1, div_le_iff₀ hpos]
              linarith only [(χ_bounds u).2, hge]
            have ht1 : u - 1 / 2 ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
            have ht2 : 1 / 2 - u ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
            have hs1 : ‖S_rW T r w_pos u‖ ≤ (M1 + 15000) * (1 / 1000 : ℝ) ^ r := by
              have h := hSr_pt r (u - 1 / 2) ht1; rwa [show 1 / 2 + (u - 1 / 2) = u by ring] at h
            have hs2 : ‖S_rW T (m - r) w_pos (1 - u)‖ ≤ (M1 + 15000) * (1 / 1000 : ℝ) ^ (m - r) := by
              have h := hSr_pt (m - r) (1 / 2 - u) ht2; rwa [show 1 / 2 + (1 / 2 - u) = 1 - u by ring] at h
            have hprod := mul_le_mul hs1 hs2 (norm_nonneg _) (by positivity)
            have hpow : (1 / 1000 : ℝ) ^ r * (1 / 1000 : ℝ) ^ (m - r) = (1 / 1000 : ℝ) ^ m := by
              rw [← pow_add, Nat.add_sub_of_le hr_le]
            have hm1 := mul_le_mul hwt hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
            have hrew : 4 * ((M1 + 15000) * (1 / 1000 : ℝ) ^ r * ((M1 + 15000) * (1 / 1000 : ℝ) ^ (m - r))) =
                4 * (M1 + 15000) ^ 2 * (1 / 1000 : ℝ) ^ m := by
              calc
                4 * ((M1 + 15000) * (1 / 1000 : ℝ) ^ r * ((M1 + 15000) * (1 / 1000 : ℝ) ^ (m - r)))
                  = 4 * (M1 + 15000) ^ 2 * ((1 / 1000 : ℝ) ^ r * (1 / 1000 : ℝ) ^ (m - r)) := by ring
                _ = 4 * (M1 + 15000) ^ 2 * (1 / 1000 : ℝ) ^ m := by rw [hpow]
            linarith only [hm1, hrew, show |χ u / Real.sqrt (u * (1 - u))| * (‖S_rW T r w_pos u‖ * ‖S_rW T (m - r) w_pos (1 - u)‖) =
              |χ u / Real.sqrt (u * (1 - u))| * ‖S_rW T r w_pos u‖ * ‖S_rW T (m - r) w_pos (1 - u)‖ by ring])).trans ?_
        have hlen : |(7 / 8 : ℝ) - 1 / 8| ≤ 1 := by norm_num
        have hnn : 0 ≤ 4 * (M1 + 15000) ^ 2 * (1 / 1000 : ℝ) ^ m := by positivity
        nlinarith only [hlen, hnn]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hbin : (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ)) = 2 ^ m := by exact_mod_cast Nat.sum_range_choose m
      rw [hbin]
      have hpow2 : (2 : ℝ) ^ m * (1 / 1000 : ℝ) ^ m = (1 / 500 : ℝ) ^ m := by rw [← mul_pow]; congr 1; norm_num
      exact le_of_eq (by rw [← hpow2]; ring)
    have hm := mul_le_mul hinv hsum_le (norm_nonneg _) (by positivity)
    linarith only [hm, show 1 / (3 * (T : ℝ)) * (4 * (M1 + 15000) ^ 2 * (1 / 500 : ℝ) ^ m) =
      (4 / 3 : ℝ) * (M1 + 15000) ^ 2 / (T : ℝ) * (1 / 500 : ℝ) ^ m by ring]
  have htend := (sum_K_mid_weighted_tendsto hT100 w_pos hw_bd).norm
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun M => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hmid_bd m).trans ?_)
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 500 : ℝ) ≠ 1)]
  have h1 : ((1 / 500 : ℝ) ^ M - 1) / (1 / 500 - 1) ≤ 2 := by
    have hpow_nn : (0 : ℝ) ≤ (1 / 500 : ℝ) ^ M := by positivity
    rw [show ((1 / 500 : ℝ) ^ M - 1) / (1 / 500 - 1) = (1 - (1 / 500 : ℝ) ^ M) / (499 / 500) by ring]
    rw [div_le_iff₀ (by norm_num)]; linarith only [hpow_nn]
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4 / 3 : ℝ) * (M1 + 15000) ^ 2 / (T : ℝ))
  have hnn : 0 ≤ (M1 + 15000) ^ 2 / (T : ℝ) := by positivity
  linarith only [hm, hnn,
    show (4 / 3 : ℝ) * (M1 + 15000) ^ 2 / (T : ℝ) * 2 = (8 / 3 : ℝ) * ((M1 + 15000) ^ 2 / (T : ℝ)) by ring,
    show 4 * (M1 + 15000) ^ 2 / (T : ℝ) = 4 * ((M1 + 15000) ^ 2 / (T : ℝ)) by ring]

/-! ### Resonant m = 0 helpers and lower bound: ‖midTermW T 0 w_neg‖ >= 7 / 10^6 -/

lemma resonant_m0_P_tail {T : ℕ} (hT_big : (10 : ℝ) ^ 20 ≤ (T : ℝ))
    {M1 : ℝ} (_hM1_nn : 0 ≤ M1) (hM1_bd : ∀ x : ℝ, |iteratedDeriv 1 ψ x| ≤ M1)
    {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ 3 / 8) :
    ‖∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t))‖ ≤ 2 * M1 / |t| := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  set φ : ℝ := Real.log (1 + 2 * t)
  set z : ℂ := E φ
  have hφ_abs : |t| ≤ |φ| ∧ |φ| ≤ 2 := by
    have hpos : 0 < 1 + 2 * t := by linarith only [(abs_le.mp ht).1]
    have h1 := abs_log_one_add_two_t_Icc (abs_le.mp ht).1 (abs_le.mp ht).2
    have hup : |φ| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
    have hlo : |t| ≤ |φ| := by
      by_cases h0 : 0 ≤ t
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.log_nonneg (by linarith only [h0]))]
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at hinv
        have hdiv : t ≤ 1 - (1 + 2 * t)⁻¹ := by
          rw [inv_eq_one_div, le_sub_iff_add_le, show t + 1 / (1 + 2 * t) = (t * (1 + 2 * t) + 1) / (1 + 2 * t) by field_simp [hpos.ne'],
              div_le_one hpos]
          nlinarith only [h0, (abs_le.mp ht).2]
        linarith only [hinv, hdiv]
      · push Not at h0
        rw [abs_of_neg h0, abs_of_nonpos (Real.log_nonpos hpos.le (by linarith only [h0]))]
        have := Real.log_le_sub_one_of_pos hpos
        linarith only [this, h0]
    exact ⟨hlo, hup⟩
  have h1mz : (1 / 2 : ℝ) * |t| ≤ ‖(1 : ℂ) - z‖ := by
    have hsin : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (φ / 2)| := by
      rw [norm_sub_rev]; dsimp only [z]; unfold E
      have hsq : ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
        have hr : (Complex.exp (Complex.I * (φ : ℂ)) - 1).re = Real.cos φ - 1 := by
          rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
        have hi : (Complex.exp (Complex.I * (φ : ℂ)) - 1).im = Real.sin φ := by
          rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm, Complex.exp_ofReal_mul_I_im]
        rw [hr, hi]
        conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
        nlinarith only [Real.sin_sq_add_cos_sq (φ / 2)]
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
    rw [hsin]
    have hhalf : |φ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hφ_abs.2, Real.pi_gt_three]
    have hms := Real.mul_le_sin (abs_nonneg (φ / 2)) hhalf
    have hsin_abs : Real.sin |φ / 2| = |Real.sin (φ / 2)| := by
      rcases le_total 0 (φ / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith only [hhalf, abs_of_nonneg h, Real.pi_pos]))]
      · rw [abs_of_nonpos h, Real.sin_neg]
        have hs : 0 ≤ Real.sin (-(φ / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [h])
            (by linarith only [hhalf, abs_of_nonpos h, Real.pi_pos])
        rw [Real.sin_neg] at hs
        rw [abs_of_nonpos (by linarith only [hs])]
    rw [hsin_abs] at hms
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_lt_four]
    have h1 : (1 / 2 : ℝ) * |φ / 2| ≤ |Real.sin (φ / 2)| :=
      (mul_le_mul_of_nonneg_right h2pi (abs_nonneg _)).trans hms
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith only [h1, hφ_abs.1]
  have hP_eq : (∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t))) =
      ∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * z ^ j := by
    dsimp only [z, φ]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hP_eq]
  have hstep := abel_sum_zero_boundary_complex (fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ)) z T
    (by rw [Nat.cast_zero, zero_div, ψ_eq_zero_of_le (by norm_num), Complex.ofReal_zero])
    (by rw [div_self hTpos.ne', ψ_eq_zero_of_ge (by norm_num), Complex.ofReal_zero])
  have hnorm_sum : ‖(1 : ℂ) - z‖ * ‖∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * z ^ j‖ ≤ M1 := by
    rw [← norm_mul, hstep]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ j ∈ Finset.range T,
        ‖(((ψ (((j + 1 : ℕ) : ℝ) / (T : ℝ)) : ℝ) : ℂ) - ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ)) * z ^ (j + 1)‖ ≤
          M1 / (T : ℝ) := by
      intro j _
      rw [norm_mul, norm_pow]; dsimp only [z]; rw [norm_E, one_pow, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := ψ)
        (fun y _ => (ψ_contDiff.differentiable (by simp)).differentiableAt)
        (fun y _ => by rw [Real.norm_eq_abs, ← iteratedDeriv_one]; exact hM1_bd y)
        convex_univ (Set.mem_univ ((j : ℝ) / (T : ℝ))) (Set.mem_univ (((j + 1 : ℕ) : ℝ) / (T : ℝ)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hst : (((j + 1 : ℕ) : ℝ) / (T : ℝ)) - ((j : ℝ) / (T : ℝ)) = 1 / (T : ℝ) := by
        push_cast; field_simp [hTpos.ne']; ring
      rw [hst, abs_of_pos (one_div_pos.mpr hTpos)] at hmv
      linarith only [hmv, show M1 * (1 / (T : ℝ)) = M1 / (T : ℝ) by ring]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
  have hmul := mul_le_mul_of_nonneg_right h1mz (norm_nonneg (∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * z ^ j))
  have hcomb := hmul.trans hnorm_sum
  have htpos : 0 < |t| := abs_pos.mpr ht0
  rw [le_div_iff₀ htpos]; linarith only [hcomb]

lemma resonant_m0_inner_lower {T : ℕ} (hT_big : (10 : ℝ) ^ 20 ≤ (T : ℝ))
    {K0 : ℝ} (hK0_lo : 1000 ≤ K0) (hR₀_le : K0 / (T : ℝ) ≤ 1 / 100) :
    let R₀ : ℝ := K0 / (T : ℝ)
    let P : ℝ → ℂ := fun t => ∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t))
    (26 / 10 ^ 6 : ℝ) * (T : ℝ) ≤ ∫ t in (-R₀)..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2 := by
  intro R₀ P
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  have hK0_pos : 0 < K0 := by linarith only [hK0_lo]
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  set r₀ : ℝ := 1000 / (T : ℝ)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le : r₀ ≤ R₀ := div_le_div_of_nonneg_right hK0_lo hTpos.le
  have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hPp : ContinuousOn P (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range T) fun j _ => continuousOn_const.mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp))))
  have hIcc_sub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-3 / 8 : ℝ) (3 / 8) := fun t ht =>
    ⟨by linarith only [ht.1, hR₀_le], by linarith only [ht.2, hR₀_le]⟩
  have hm_int : IntervalIntegrable (fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2) volume (-R₀) R₀ :=
    ((continuousOn_const.div
      (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul (continuous_const.sub continuous_id))).continuousOn
      fun t ht => (Real.sqrt_pos.mpr (by
        change 0 < (1 / 2 + t) * (1 / 2 - t)
        exact mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))).ne').mul
      (((hPp.mono hIcc_sub).norm).pow 2)).intervalIntegrable_of_Icc (by linarith only [hR₀_pos])
  have hm1 : IntervalIntegrable (fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2) volume (-R₀) (-r₀) :=
    hm_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le]))
  have hm2 : IntervalIntegrable (fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2) volume (-r₀) r₀ :=
    hm_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le])
      (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le]))
  have hm3 : IntervalIntegrable (fun t => (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2) volume r₀ R₀ :=
    hm_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by linarith only [hR₀_pos])]; constructor <;> linarith only [hr₀_pos, hr₀_le])
      Set.right_mem_uIcc)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hm1 hm2
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hm1.trans hm2) hm3
  have hnn1 : 0 ≤ ∫ t in (-R₀)..(-r₀), (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith only [hr₀_le]) fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
  have hnn3 : 0 ≤ ∫ t in r₀..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith only [hr₀_le]) fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
  have hsum_ψ : (9 / 100000 : ℝ) * (T : ℝ) ≤ ∑ j ∈ Finset.range T, ψ ((j : ℝ) / (T : ℝ)) := by
    set lo : ℕ := ⌈(1 / 2 - 1 / 20000 : ℝ) * (T : ℝ)⌉₊
    set hi : ℕ := ⌊(1 / 2 + 1 / 20000 : ℝ) * (T : ℝ)⌋₊
    have hsub_rng : Finset.Icc lo hi ⊆ Finset.range T := by
      intro j hj
      rw [Finset.mem_range]
      have hjhi : (j : ℝ) ≤ (1 / 2 + 1 / 20000 : ℝ) * (T : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
      have hlt : (j : ℝ) < (T : ℝ) := by linarith only [hjhi, hTpos]
      exact_mod_cast hlt
    have h1 : (∑ j ∈ Finset.Icc lo hi, ψ ((j : ℝ) / (T : ℝ))) ≤ ∑ j ∈ Finset.range T, ψ ((j : ℝ) / (T : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => ψ_nonneg _
    have heq1 : (∑ j ∈ Finset.Icc lo hi, ψ ((j : ℝ) / (T : ℝ))) = ((Finset.Icc lo hi).card : ℝ) := by
      have hpt : ∀ j ∈ Finset.Icc lo hi, ψ ((j : ℝ) / (T : ℝ)) = 1 := by
        intro j hj
        have hlo : (1 / 2 - 1 / 20000 : ℝ) * (T : ℝ) ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
        have hhi : (j : ℝ) ≤ (1 / 2 + 1 / 20000 : ℝ) * (T : ℝ) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
        exact ψ_eq_one (by rw [le_div_iff₀ hTpos]; exact hlo) (by rw [div_le_iff₀ hTpos]; exact hhi)
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [heq1, Nat.card_Icc] at h1
    have hlo_hi : (lo : ℝ) < (1 / 2 - 1 / 20000 : ℝ) * (T : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_lo : (1 / 2 + 1 / 20000 : ℝ) * (T : ℝ) - 1 < (hi : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (3 : ℝ) ≤ (1 / 100000 : ℝ) * (T : ℝ) := by
      linarith only [hT_big, (by norm_num : (3 : ℝ) ≤ (1 / 100000 : ℝ) * (10 : ℝ) ^ 20)]
    have hle_nat : lo ≤ hi + 1 := by
      have : (lo : ℝ) ≤ (hi : ℝ) + 1 := by linarith only [hlo_hi, hhi_lo, h3]
      exact_mod_cast this
    have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by rw [Nat.cast_sub hle_nat]; push_cast; ring
    rw [hcast] at h1
    linarith only [h1, hlo_hi, hhi_lo, h3]
  have hpt_lo : ∀ t ∈ Set.Icc (-r₀) r₀, 2 * ((81 / 1000000 : ℝ) * (T : ℝ)) ^ 2 ≤
      (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2 := by
    intro t ht
    have htabs : |t| ≤ r₀ := abs_le.mpr ht
    have ht_small : |t| ≤ 1 / 100 := htabs.trans (hr₀_le.trans hR₀_le)
    have hlog_bd : |Real.log (1 + 2 * t)| ≤ 3 * r₀ := by
      have hpos : 0 < 1 + 2 * t := by linarith only [(abs_le.mp ht_small).1]
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h2
      have h3 : -(3 * r₀) ≤ Real.log (1 + 2 * t) := by
        have hinv : (1 + 2 * t)⁻¹ - 1 ≤ 3 * r₀ := by
          rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
          nlinarith only [(abs_le.mp htabs).1, (abs_le.mp ht_small).1, hr₀_pos]
        linarith only [h2, hinv]
      rw [abs_le]
      exact ⟨h3, h1.trans (by linarith only [(abs_le.mp htabs).2, hr₀_pos])⟩
    have hP_ge : (81 / 1000000 : ℝ) * (T : ℝ) ≤ ‖P t‖ := by
      have hrot : ‖P t‖ = ‖E (-((T : ℝ) / 2 * Real.log (1 + 2 * t))) * P t‖ := by
        rw [norm_mul, norm_E, one_mul]
      rw [hrot]
      refine le_trans ?_ (Complex.re_le_norm _)
      dsimp only [P]; rw [Finset.mul_sum, Complex.re_sum]
      have hterm : ∀ j ∈ Finset.range T, (9 / 10 : ℝ) * ψ ((j : ℝ) / (T : ℝ)) ≤
          (E (-((T : ℝ) / 2 * Real.log (1 + 2 * t))) *
            (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t)))).re := by
        intro j _
        have hE : E (-((T : ℝ) / 2 * Real.log (1 + 2 * t))) *
            (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t))) =
            ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) := by
          rw [show E (-((T : ℝ) / 2 * Real.log (1 + 2 * t))) *
                (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t))) =
              ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) *
                (E (-((T : ℝ) / 2 * Real.log (1 + 2 * t))) * E ((j : ℝ) * Real.log (1 + 2 * t))) by ring,
              ← E_add]
          congr 2; ring
        rw [hE, Complex.re_ofReal_mul]
        have hEre : (E (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t))).re =
            Real.cos (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) := by
          unfold E; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
        rw [hEre]
        by_cases hψ0 : ψ ((j : ℝ) / (T : ℝ)) = 0
        · rw [hψ0, mul_zero, zero_mul]
        · have habs : |(j : ℝ) / (T : ℝ) - 1 / 2| < 1 / 10000 := by
            by_contra hge; push Not at hge; exact hψ0 (ψ_eq_zero_of_abs hge)
          have hj_rad : |(j : ℝ) - (T : ℝ) / 2| ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
            have hrew : (j : ℝ) - (T : ℝ) / 2 = ((j : ℝ) / (T : ℝ) - 1 / 2) * (T : ℝ) := by
              field_simp [hTpos.ne']
            rw [hrew, abs_mul, abs_of_pos hTpos]
            exact mul_le_mul_of_nonneg_right habs.le hTpos.le
          have hang : |((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)| ≤ 3 / 10 := by
            rw [abs_mul]
            have hm := mul_le_mul hj_rad hlog_bd (abs_nonneg _) (by positivity)
            have heq : (1 / 10000 : ℝ) * (T : ℝ) * (3 * r₀) = 3 / 10 := by
              dsimp only [r₀]; field_simp [hTpos.ne']; ring
            linarith only [hm, heq]
          have hcos : (9 / 10 : ℝ) ≤ Real.cos (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) := by
            have h1 := norm_E_sub_one_le (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t))
            have hsq : ‖E (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) - 1‖ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 :=
              (pow_le_pow_left₀ (norm_nonneg _) (h1.trans hang) 2)
            have heq : ‖E (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) - 1‖ ^ 2 =
                2 * (1 - Real.cos (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t))) := by
              unfold E; rw [Complex.sq_norm, Complex.normSq_apply]
              have hr : (Complex.exp (Complex.I * (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t) : ℝ)) - 1).re =
                  Real.cos (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) - 1 := by
                rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
              have hi : (Complex.exp (Complex.I * (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t) : ℝ)) - 1).im =
                  Real.sin (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t)) := by
                rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm, Complex.exp_ofReal_mul_I_im]
              rw [hr, hi]
              nlinarith only [Real.sin_sq_add_cos_sq (((j : ℝ) - (T : ℝ) / 2) * Real.log (1 + 2 * t))]
            linarith only [hsq, heq]
          have hm := mul_le_mul_of_nonneg_left hcos (ψ_nonneg ((j : ℝ) / (T : ℝ)))
          linarith only [hm]
      have hsum := (Finset.sum_le_sum hterm)
      rw [← Finset.mul_sum] at hsum
      have hm := mul_le_mul_of_nonneg_left hsum_ψ (by norm_num : (0 : ℝ) ≤ 9 / 10)
      linarith only [hsum, hm, show (9 / 10 : ℝ) * ((9 / 100000 : ℝ) * (T : ℝ)) = (81 / 1000000 : ℝ) * (T : ℝ) by ring]
    have hwt_ge : (2 : ℝ) ≤ 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hr₀_le, hR₀_le]) (by linarith only [ht.2, hr₀_le, hR₀_le]))
      rw [le_div_iff₀ hpos]
      have hle : Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [sq_nonneg t]
      linarith only [hle]
    exact mul_le_mul hwt_ge (pow_le_pow_left₀ (by positivity) hP_ge 2) (by positivity) (by norm_num)
  have hmid := intervalIntegral.integral_mono_on (by linarith only [hr₀_pos]) intervalIntegrable_const hm2 hpt_lo
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  have hcalc : (r₀ - -r₀) * (2 * ((81 / 1000000 : ℝ) * (T : ℝ)) ^ 2) = (26244 / 10 ^ 9 : ℝ) * (T : ℝ) := by
    dsimp only [r₀]; field_simp [hTpos.ne']; ring
  linarith only [hmid, hcalc, hsp1, hsp2, hnn1, hnn3, hTpos]

lemma resonant_m0_lower {T : ℕ} (hT_big : (10 : ℝ) ^ 20 ≤ (T : ℝ))
    {M1 K0 : ℝ} (hM1_nn : 0 ≤ M1) (hM1_bd : ∀ x : ℝ, |iteratedDeriv 1 ψ x| ≤ M1)
    (hK0_lo : 1000 ≤ K0) (hK0_M1 : 10 ^ 8 * (M1 + 1) ^ 2 ≤ K0)
    (hT_K0 : 10 ^ 10 * K0 ^ 3 ≤ (T : ℝ)) :
    let ω : ℝ := 3 * Real.log (T : ℝ) - Real.log 2
    let w_neg : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (-(ω * (j : ℝ)))
    7 / 10 ^ 6 ≤ ‖midTermW T 0 w_neg‖ := by
  intro ω w_neg
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  have hK0_pos : 0 < K0 := by linarith only [hK0_lo]
  set R₀ : ℝ := K0 / (T : ℝ)
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀_le : R₀ ≤ 1 / 100 := by
    dsimp only [R₀]; rw [div_le_iff₀ hTpos]
    have hK0_3 : K0 ≤ K0 ^ 3 := by
      have h1 : (1 : ℝ) ≤ K0 := by linarith only [hK0_lo]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 2
      nlinarith only [h2, hK0_pos]
    linarith only [hT_K0, hK0_3]
  set P : ℝ → ℂ := fun t => ∑ j ∈ Finset.range T, (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t))
  set D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
  set g : ℝ → ℂ := fun t =>
    ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
      E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) * P t * P (-t)
  set M_int : ℝ := ∫ t in (-R₀)..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖P t‖ ^ 2
  -- Rewrite midTermW T 0 w_neg = (1 / D0) * E (2 * T * ω) * ∫_{-3/8}^{3/8} g t
  have hm0_eq : midTermW T 0 w_neg = (1 / D0) * E (2 * (T : ℝ) * ω) * ∫ t in (-3 / 8 : ℝ)..(3 / 8), g t := by
    unfold midTermW
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [mul_assoc]; congr 1
    have hsub := intervalIntegral.integral_comp_add_left
      (fun u => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T 0 w_neg u * S_rW T 0 w_neg (1 - u))
      (1 / 2 : ℝ) (a := -3 / 8) (b := 3 / 8)
    rw [show (1 / 2 : ℝ) + -3 / 8 = 1 / 8 by norm_num,
        show (1 / 2 : ℝ) + 3 / 8 = 7 / 8 by norm_num] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)] at ht
    have h1m : 1 - (1 / 2 + t) = 1 / 2 - t := by ring
    rw [h1m]
    have hSr_eq : ∀ s : ℝ, -(3 / 8 : ℝ) ≤ s → s ≤ 3 / 8 →
        S_rW T 0 w_neg (1 / 2 + s) = E ((T : ℝ) * (ω + Real.log (1 + 2 * s))) * P s := by
      intro s hs1 _
      have hlog : 3 * Real.log (T : ℝ) + Real.log (1 / 2 + s) = ω + Real.log (1 + 2 * s) := by
        have hpos : 0 < 1 + 2 * s := by linarith only [hs1]
        rw [show (1 / 2 : ℝ) + s = (1 + 2 * s) / 2 by ring, Real.log_div hpos.ne' (by norm_num)]; dsimp only [ω]; ring
      unfold S_rW; simp only [pow_zero, mul_one]; dsimp only [P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w_neg]; rw [hlog]
      have hE : E (-(ω * (j : ℝ))) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * s))) =
          E ((T : ℝ) * (ω + Real.log (1 + 2 * s))) * E ((j : ℝ) * Real.log (1 + 2 * s)) := by
        rw [← E_add, ← E_add]; congr 1; ring
      calc
        ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E (-(ω * (j : ℝ))) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * s)))
          = ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (E (-(ω * (j : ℝ))) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * s)))) := by ring
        _ = ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (E ((T : ℝ) * (ω + Real.log (1 + 2 * s))) * E ((j : ℝ) * Real.log (1 + 2 * s))) := by rw [hE]
        _ = E ((T : ℝ) * (ω + Real.log (1 + 2 * s))) * (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * s))) := by ring
    have h1 := hSr_eq t (by linarith only [ht.1]) ht.2
    have h2 : S_rW T 0 w_neg (1 / 2 - t) = E ((T : ℝ) * (ω + Real.log (1 + 2 * (-t)))) * P (-t) := by
      have h := hSr_eq (-t) (by linarith only [ht.2]) (by linarith only [ht.1])
      rwa [show (1 / 2 : ℝ) + -t = 1 / 2 - t by ring] at h
    have hET : E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * E ((T : ℝ) * (ω + Real.log (1 + 2 * (-t)))) =
        E (2 * (T : ℝ) * ω) * E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) := by
      rw [← E_add, ← E_add]; congr 1
      have hp1 : 0 < 1 + 2 * t := by linarith only [ht.1]
      have hp2 : 0 < 1 + 2 * (-t) := by linarith only [ht.2]
      have hml : Real.log (1 + 2 * t) + Real.log (1 + 2 * (-t)) = Real.log (1 - 4 * t ^ 2) := by
        rw [← Real.log_mul hp1.ne' hp2.ne']; congr 1; ring
      linear_combination (T : ℝ) * hml
    rw [h1, h2]; dsimp only [g]
    linear_combination
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * (P t * P (-t)) * hET
  -- Continuity of P, g, and integrand of M_int
  have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * (-t))) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_neg)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.2])
  have hlogsq : ContinuousOn (fun t : ℝ => Real.log (1 - 4 * t ^ 2)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
      fun t ht => ne_of_gt (by nlinarith only [ht.1, ht.2])
  have hPp : ContinuousOn P (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range T) fun j _ => continuousOn_const.mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogp))))
  have hPm : ContinuousOn (fun t => P (-t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' (Finset.range T) fun j _ => continuousOn_const.mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogm))))
  have hwt_c : ContinuousOn (fun t : ℝ => ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ))
      (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuous_χ.comp (continuous_const.add continuous_id)).continuousOn.div
      (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul (continuous_const.sub continuous_id))).continuousOn
      fun t ht => (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))).ne')
  have hEsq_c : ContinuousOn (fun t : ℝ => E ((T : ℝ) * Real.log (1 - 4 * t ^ 2))) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlogsq)))
  have hg_int : IntervalIntegrable g volume (-3 / 8) (3 / 8) :=
    (((hwt_c.mul hEsq_c).mul hPp).mul hPm).intervalIntegrable_of_Icc (by norm_num)
  have hsub1 : IntervalIntegrable g volume (-3 / 8) (-R₀) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
  have hsub2 : IntervalIntegrable g volume (-R₀) R₀ :=
    hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le]))
  have hsub3 : IntervalIntegrable g volume R₀ (3 / 8) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)]; constructor <;> linarith only [hR₀_pos, hR₀_le])
      Set.right_mem_uIcc)
  have hM_lo : (26 / 10 ^ 6 : ℝ) * (T : ℝ) ≤ M_int := resonant_m0_inner_lower hT_big hK0_lo hR₀_le
  have hP_tail : ∀ t : ℝ, t ≠ 0 → |t| ≤ 3 / 8 → ‖P t‖ ≤ 2 * M1 / |t| :=
    fun t ht0 ht => resonant_m0_P_tail hT_big hM1_nn hM1_bd ht0 ht
  have houter_bd : ‖∫ t in (-3 / 8 : ℝ)..(-R₀), g t‖ ≤ (1 / 10 ^ 6 : ℝ) * (T : ℝ) ∧
      ‖∫ t in R₀..(3 / 8), g t‖ ≤ (1 / 10 ^ 6 : ℝ) * (T : ℝ) := by
    have hpt_out : ∀ t : ℝ, R₀ ≤ |t| → |t| ≤ 3 / 8 → ‖g t‖ ≤ (16 * M1 ^ 2) * t ^ (-(2 : ℝ)) := by
      intro t hlo hhi
      have ht0 : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; linarith only [hlo, hR₀_pos]
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith only [(abs_le.mp hhi).1]) (by linarith only [(abs_le.mp hhi).2]))
      have hge : 1 / 4 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith only [(abs_le.mp hhi).1, (abs_le.mp hhi).2])]
        nlinarith only [(abs_le.mp hhi).1, (abs_le.mp hhi).2]
      have hwt : |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| ≤ 4 := by
        rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds _).1, div_le_iff₀ hpos]
        linarith only [(χ_bounds (1 / 2 + t)).2, hge]
      have hp1 := hP_tail t ht0 hhi
      have hp2 : ‖P (-t)‖ ≤ 2 * M1 / |t| := by
        have h := hP_tail (-t) (neg_ne_zero.mpr ht0) (by rwa [abs_neg])
        rwa [abs_neg] at h
      have hpp := mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
      have hm := mul_le_mul hwt hpp (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      have hrew : 4 * (2 * M1 / |t| * (2 * M1 / |t|)) = (16 * M1 ^ 2) * |t| ^ (-(2 : ℝ)) := by
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
        field_simp [(abs_pos.mpr ht0).ne']; ring
      have habs_sq : |t| ^ (-(2 : ℝ)) = t ^ (-(2 : ℝ)) := by
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
            zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq, sq_abs]
      rw [mul_assoc]
      exact hm.trans_eq (hrew.trans (by rw [habs_sq]))
    have hint_dom : IntervalIntegrable (fun t : ℝ => (16 * M1 ^ 2) * t ^ (-(2 : ℝ))) volume R₀ (3 / 8) :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h => by
        rw [Set.uIcc_of_le (by linarith only [hR₀_le] : R₀ ≤ 3 / 8)] at h; linarith only [h.1, hR₀_pos])).const_mul _
    have heval : (∫ t in R₀..(3 / 8), (16 * M1 ^ 2) * t ^ (-(2 : ℝ))) ≤ (1 / 10 ^ 6 : ℝ) * (T : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h => by
        rw [Set.uIcc_of_le (by linarith only [hR₀_le] : R₀ ≤ 3 / 8)] at h; linarith only [h.1, hR₀_pos]⟩)]
      rw [show (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
      have hpos38 : (0 : ℝ) ≤ (3 / 8 : ℝ)⁻¹ := by norm_num
      have hle1 : ((3 / 8 : ℝ)⁻¹ - R₀⁻¹) / (-1 : ℝ) ≤ R₀⁻¹ := by linarith only [hpos38]
      have hm := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 16 * M1 ^ 2)
      have hcalc : (16 * M1 ^ 2) * R₀⁻¹ = (16 * M1 ^ 2 / K0) * (T : ℝ) := by
        dsimp only [R₀]; field_simp [hK0_pos.ne', hTpos.ne']
      have hcoeff : 16 * M1 ^ 2 / K0 ≤ 1 / 10 ^ 6 := by
        rw [div_le_iff₀ hK0_pos]
        have h1 : M1 ^ 2 ≤ (M1 + 1) ^ 2 := by nlinarith only [hM1_nn]
        have hnn : 0 ≤ M1 ^ 2 := sq_nonneg M1
        linarith only [h1, hK0_M1, hnn]
      have hm2 := mul_le_mul_of_nonneg_right hcoeff hTpos.le
      linarith only [hm, hcalc, hm2]
    have hpos_bd : ‖∫ t in R₀..(3 / 8), g t‖ ≤ (1 / 10 ^ 6 : ℝ) * (T : ℝ) :=
      (intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hR₀_le])
        (Filter.Eventually.of_forall fun t ht => by
          have htp : 0 < t := lt_trans hR₀_pos ht.1
          exact hpt_out t (by rw [abs_of_pos htp]; exact ht.1.le) (by rw [abs_of_pos htp]; exact ht.2))
        hint_dom).trans heval
    have hneg_bd : ‖∫ t in (-3 / 8 : ℝ)..(-R₀), g t‖ ≤ (1 / 10 ^ 6 : ℝ) * (T : ℝ) := by
      have hsub := intervalIntegral.integral_comp_neg g (a := R₀) (b := 3 / 8)
      rw [show (-3 / 8 : ℝ) = -(3 / 8) by norm_num, ← hsub]
      refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hR₀_le])
        (Filter.Eventually.of_forall fun t ht => by
          have htp : 0 < t := lt_trans hR₀_pos ht.1
          have h := hpt_out (-t) (by rw [abs_neg, abs_of_pos htp]; exact ht.1.le)
            (by rw [abs_neg, abs_of_pos htp]; exact ht.2)
          have hsq : (-t) ^ (-(2 : ℝ)) = t ^ (-(2 : ℝ)) := by
            rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
                zpow_neg, zpow_neg, zpow_two, zpow_two, neg_mul_neg]
          rwa [hsq] at h) hint_dom).trans heval
    exact ⟨hneg_bd, hpos_bd⟩
  -- 3. Inner error on [-R₀, R₀]: ‖(∫_{-R₀}^{R₀} g) - M_int‖ <= (1 / 10^6) * T
  have hinner_bd : ‖(∫ t in (-R₀)..R₀, g t) - (M_int : ℂ)‖ ≤ (1 / 10 ^ 6 : ℝ) * (T : ℝ) := by
    have hIcc_sub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-3 / 8 : ℝ) (3 / 8) := fun t ht =>
      ⟨by linarith only [ht.1, hR₀_le], by linarith only [ht.2, hR₀_le]⟩
    have hm_cont : ContinuousOn (fun t => ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) * ‖P t‖ ^ 2 : ℝ) : ℂ))
        (Set.Icc (-R₀) R₀) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.div
        (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul (continuous_const.sub continuous_id))).continuousOn
        fun t ht => (Real.sqrt_pos.mpr (by
          change 0 < (1 / 2 + t) * (1 / 2 - t)
          exact mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))).ne').mul
        (((hPp.mono hIcc_sub).norm).pow 2))
    have hM_c : (M_int : ℂ) = ∫ t in (-R₀)..R₀, ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) * ‖P t‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [M_int]; rw [intervalIntegral.integral_ofReal]
    rw [hM_c, ← intervalIntegral.integral_sub hsub2 (hm_cont.intervalIntegrable_of_Icc (by linarith only [hR₀_pos]))]
    have hpt_in : ∀ t ∈ Set.Icc (-R₀) R₀,
        ‖g t - ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) * ‖P t‖ ^ 2 : ℝ) : ℂ)‖ ≤ 48 * K0 ^ 2 * (T : ℝ) := by
      intro t ht
      have htabs : |t| ≤ R₀ := abs_le.mpr ht
      have hχ1 : χ (1 / 2 + t) = 1 := χ_eq_one_of_Icc (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le])
      have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1, hR₀_le]) (by linarith only [ht.2, hR₀_le]))
      have hwt : 1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) ≤ 3 := by
        rw [div_le_iff₀ hpos]
        have hge : 1 / 3 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
          rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2, hR₀_le])]
          nlinarith only [ht.1, ht.2, hR₀_le]
        linarith only [hge]
      have hlog4 : |Real.log (1 - 4 * t ^ 2)| ≤ 8 * R₀ ^ 2 := by
        have h1m : 0 < 1 - 4 * t ^ 2 := by nlinarith only [ht.1, ht.2, hR₀_le]
        have hnonpos : Real.log (1 - 4 * t ^ 2) ≤ 0 := Real.log_nonpos h1m.le (by nlinarith only [sq_nonneg t])
        rw [abs_of_nonpos hnonpos]
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m)
        rw [Real.log_inv] at hinv
        have h2 : (1 - 4 * t ^ 2)⁻¹ - 1 ≤ 8 * t ^ 2 := by
          rw [inv_eq_one_div, div_sub_one h1m.ne', div_le_iff₀ h1m]
          have ht_le : t ^ 2 ≤ 1 / 10000 := by nlinarith only [ht.1, ht.2, hR₀_le]
          nlinarith only [ht_le, sq_nonneg t]
        have ht2 : t ^ 2 ≤ R₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htabs 2
        linarith only [hinv, h2, ht2]
      have hP_triv : ∀ s : ℝ, ‖P s‖ ≤ (T : ℝ) := fun s => by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ => ?_).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
        rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]
        exact ψ_le_one _
      have hE_diff : ‖E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1‖ ≤ 8 * K0 ^ 2 / (T : ℝ) := by
        refine (norm_E_sub_one_le _).trans ?_
        rw [abs_mul, abs_of_pos hTpos]
        have hm := mul_le_mul_of_nonneg_left hlog4 hTpos.le
        have heq : (T : ℝ) * (8 * R₀ ^ 2) = 8 * K0 ^ 2 / (T : ℝ) := by
          dsimp only [R₀]; field_simp [hTpos.ne']
        linarith only [hm, heq]
      have hconj_diff : ‖P (-t) - starRingEnd ℂ (P t)‖ ≤ 8 * K0 ^ 2 := by
        dsimp only [P]; rw [map_sum, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ j ∈ Finset.range T,
            ‖((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * (-t))) -
              starRingEnd ℂ (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E ((j : ℝ) * Real.log (1 + 2 * t)))‖ ≤
              8 * K0 ^ 2 / (T : ℝ) := by
          intro j hj
          have hj_le : (j : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          rw [map_mul, Complex.conj_ofReal]
          have hEc : starRingEnd ℂ (E ((j : ℝ) * Real.log (1 + 2 * t))) = E (-((j : ℝ) * Real.log (1 + 2 * t))) := by
            unfold E; rw [← Complex.exp_conj]; congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
          rw [hEc, ← mul_sub]
          have hfac : E ((j : ℝ) * Real.log (1 + 2 * (-t))) - E (-((j : ℝ) * Real.log (1 + 2 * t))) =
              E (-((j : ℝ) * Real.log (1 + 2 * t))) * (E ((j : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1) := by
            rw [mul_sub, mul_one, ← E_add]; congr 2
            have hp1 : 0 < 1 + 2 * t := by linarith only [ht.1, hR₀_le]
            have hp2 : 0 < 1 + 2 * (-t) := by linarith only [ht.2, hR₀_le]
            have hml : Real.log (1 + 2 * t) + Real.log (1 + 2 * (-t)) = Real.log (1 - 4 * t ^ 2) := by
              rw [← Real.log_mul hp1.ne' hp2.ne']; congr 1; ring
            linear_combination (j : ℝ) * hml
          rw [hfac, norm_mul, norm_mul, norm_E, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]
          have h1 : ‖E ((j : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1‖ ≤ 8 * K0 ^ 2 / (T : ℝ) := by
            refine (norm_E_sub_one_le _).trans ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
            have hm := mul_le_mul hj_le hlog4 (abs_nonneg _) hTpos.le
            have heq : (T : ℝ) * (8 * R₀ ^ 2) = 8 * K0 ^ 2 / (T : ℝ) := by
              dsimp only [R₀]; field_simp [hTpos.ne']
            linarith only [hm, heq]
          have hm := mul_le_mul (ψ_le_one ((j : ℝ) / (T : ℝ))) h1 (norm_nonneg _) (by norm_num)
          linarith only [hm]
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
      have hrew : g t - ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) * ‖P t‖ ^ 2 : ℝ) : ℂ) =
          ((1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
            ((E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1) * P t * P (-t) +
              P t * (P (-t) - starRingEnd ℂ (P t))) := by
        dsimp only [g]; rw [hχ1, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
      have htri := norm_add_le ((E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1) * P t * P (-t))
        (P t * (P (-t) - starRingEnd ℂ (P t)))
      have hA : ‖(E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1) * P t * P (-t)‖ ≤ 8 * K0 ^ 2 * (T : ℝ) := by
        rw [norm_mul, norm_mul]
        have h1 := mul_le_mul hE_diff (hP_triv t) (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 (hP_triv (-t)) (norm_nonneg _) (by positivity)
        have heq : 8 * K0 ^ 2 / (T : ℝ) * (T : ℝ) * (T : ℝ) = 8 * K0 ^ 2 * (T : ℝ) := by field_simp [hTpos.ne']
        linarith only [h2, heq]
      have hB : ‖P t * (P (-t) - starRingEnd ℂ (P t))‖ ≤ 8 * K0 ^ 2 * (T : ℝ) := by
        rw [norm_mul]
        have h1 := mul_le_mul (hP_triv t) hconj_diff (norm_nonneg _) hTpos.le
        linarith only [h1, show (T : ℝ) * (8 * K0 ^ 2) = 8 * K0 ^ 2 * (T : ℝ) by ring]
      have hsum : ‖(E ((T : ℝ) * Real.log (1 - 4 * t ^ 2)) - 1) * P t * P (-t) +
          P t * (P (-t) - starRingEnd ℂ (P t))‖ ≤ 16 * K0 ^ 2 * (T : ℝ) := by linarith only [htri, hA, hB]
      have hm := mul_le_mul hwt hsum (norm_nonneg _) (by norm_num)
      linarith only [hm]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 48 * K0 ^ 2 * (T : ℝ))
      (fun t ht => hpt_in t (by rw [Set.uIoc_of_le (by linarith only [hR₀_pos])] at ht; exact ⟨ht.1.le, ht.2⟩))).trans ?_
    have hlen : |R₀ - -R₀| = 2 * K0 / (T : ℝ) := by
      rw [show R₀ - -R₀ = 2 * R₀ by ring, abs_of_pos (by positivity)]; dsimp only [R₀]; ring
    rw [hlen]
    have hcalc : 48 * K0 ^ 2 * (T : ℝ) * (2 * K0 / (T : ℝ)) = 96 * K0 ^ 3 := by field_simp [hTpos.ne']; ring
    rw [hcalc]
    linarith only [hT_K0, (by positivity : 0 ≤ K0 ^ 3)]
  -- 4. Combine M_int with outer and inner errors!
  have hsplit : (∫ t in (-3 / 8 : ℝ)..(3 / 8), g t) =
      (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in (-R₀)..R₀, g t) + (∫ t in R₀..(3 / 8), g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
        intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3]
  have herr_tot : ‖(∫ t in (-3 / 8 : ℝ)..(3 / 8), g t) - (M_int : ℂ)‖ ≤ (3 / 10 ^ 6 : ℝ) * (T : ℝ) := by
    rw [hsplit, show (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in (-R₀)..R₀, g t) +
          (∫ t in R₀..(3 / 8), g t) - (M_int : ℂ) =
        ((∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in R₀..(3 / 8), g t)) +
        ((∫ t in (-R₀)..R₀, g t) - (M_int : ℂ)) by ring]
    have ht1 := norm_add_le ((∫ t in (-3 / 8 : ℝ)..(-R₀), g t) + (∫ t in R₀..(3 / 8), g t))
      ((∫ t in (-R₀)..R₀, g t) - (M_int : ℂ))
    have ht2 := norm_add_le (∫ t in (-3 / 8 : ℝ)..(-R₀), g t) (∫ t in R₀..(3 / 8), g t)
    linarith only [ht1, ht2, houter_bd.1, houter_bd.2, hinner_bd]
  have hint_ge : (23 / 10 ^ 6 : ℝ) * (T : ℝ) ≤ ‖∫ t in (-3 / 8 : ℝ)..(3 / 8), g t‖ := by
    have htri := norm_sub_norm_le (M_int : ℂ) (∫ t in (-3 / 8 : ℝ)..(3 / 8), g t)
    rw [norm_sub_rev] at htri
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hM_lo, hTpos])] at htri
    linarith only [htri, herr_tot, hM_lo]
  rw [hm0_eq, norm_mul, norm_mul, norm_div, norm_one, norm_E, mul_one]
  have hD0_le : ‖D0‖ ≤ (31 / 10 : ℝ) * (T : ℝ) := by
    dsimp only [D0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith only [hT_big, (by norm_num : (1 : ℝ) ≤ (1 / 10 : ℝ) * (10 : ℝ) ^ 20)]
  have hD0_pos : 0 < ‖D0‖ := norm_pos_iff.mpr (by intro h0; have := congrArg Complex.re h0; simp [D0] at this)
  have hinv_ge : 1 / ((31 / 10 : ℝ) * (T : ℝ)) ≤ 1 / ‖D0‖ := one_div_le_one_div_of_le hD0_pos hD0_le
  have hm := mul_le_mul hinv_ge hint_ge (by positivity) (by positivity)
  have heq : 1 / ((31 / 10 : ℝ) * (T : ℝ)) * ((23 / 10 ^ 6 : ℝ) * (T : ℝ)) = 23 / (31 / 10 * 10 ^ 6) := by
    field_simp [hTpos.ne']
  linarith only [hm, heq, (by norm_num : (7 / 10 ^ 6 : ℝ) ≤ 23 / (31 / 10 * 10 ^ 6))]

/-! ### Main theorem assembly for Mbr15 -/

lemma mbr15_corr_decay (T_thresh : ℕ) :
    let t : ℕ → ℕ := fun i => Tseq (i + T_thresh)
    let a : ℕ → ℕ → ℝ := fun i j => ψ ((j : ℝ) / (t i : ℝ)) * Real.cos ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))
    let b : ℕ → ℕ → ℝ := fun i j => ψ ((j : ℝ) / (t i : ℝ)) * Real.sin ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))
    let C := fun (T : ℕ) (f : ℕ → ℝ) (s h : ℕ) =>
      (∑ j ∈ Finset.range (T - h), ((2 * (j : ℝ) + (h : ℝ)) / (2 * (T : ℝ))) ^ s * f j * f (j + h)) / (T : ℝ)
    ∀ B : ℕ, 1 ≤ B → ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ h < t i, ∀ s : ℕ, s ≤ 1 →
      |C (t i) (a i) s h - C (t i) (b i) s h| ≤ M / (t i : ℝ) ^ B := by
  intro t a b C B hB
  obtain ⟨C_B, hCB_nn, hCB_bd⟩ := window_iteratedDeriv_bound B
  refine ⟨max (2 * (3 * (B : ℝ)) ^ B) C_B + 1, by positivity, fun i h hh s hs => ?_⟩
  set T : ℕ := t i
  set ω : ℝ := 3 * Real.log (T : ℝ) - Real.log 2
  have hT_big : (10 : ℝ) ^ 20 ≤ (T : ℝ) := Tseq_ge (i + T_thresh)
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (T : ℝ) := by linarith only [hT_big, (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 20)]
    exact_mod_cast this
  by_cases hTB : 3 * B ≤ T
  · set g : ℝ → ℝ := fun x =>
      ((2 * x + (h : ℝ)) / (2 * (T : ℝ))) ^ s * ψ (x / (T : ℝ)) * ψ ((x + (h : ℝ)) / (T : ℝ))
    have hg_cd := (hCB_bd T h s hT1 hh hs).1
    have hg_deriv := (hCB_bd T h s hT1 hh hs).2
    have hdiff_eq :
        C T (a i) s h - C T (b i) s h =
        (E (ω * (h : ℝ)) * ∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j).re / (T : ℝ) := by
      dsimp only [C]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcos_add : Real.cos (ω * (j : ℝ)) * Real.cos (ω * ((j + h : ℕ) : ℝ)) -
          Real.sin (ω * (j : ℝ)) * Real.sin (ω * ((j + h : ℕ) : ℝ)) =
          Real.cos (ω * (h : ℝ) + (j : ℝ) * (2 * ω)) := by
        rw [← Real.cos_add]; congr 1; push_cast; ring
      have hEre : (E (ω * (h : ℝ)) * ((g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j)).re =
          g (j : ℝ) * Real.cos (ω * (h : ℝ) + (j : ℝ) * (2 * ω)) := by
        have hpow : (E (2 * ω)) ^ j = E ((j : ℝ) * (2 * ω)) := by
          unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hpow, show E (ω * (h : ℝ)) * ((g (j : ℝ) : ℂ) * E ((j : ℝ) * (2 * ω))) =
            (g (j : ℝ) : ℂ) * (E (ω * (h : ℝ)) * E ((j : ℝ) * (2 * ω))) by ring,
            ← E_add, Complex.re_ofReal_mul]
        congr 1; unfold E; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      rw [hEre]
      have ha_j : a i j = ψ ((j : ℝ) / (T : ℝ)) * Real.cos (ω * (j : ℝ)) := rfl
      have ha_jh : a i (j + h) = ψ (((j + h : ℕ) : ℝ) / (T : ℝ)) * Real.cos (ω * ((j + h : ℕ) : ℝ)) := rfl
      have hb_j : b i j = ψ ((j : ℝ) / (T : ℝ)) * Real.sin (ω * (j : ℝ)) := rfl
      have hb_jh : b i (j + h) = ψ (((j + h : ℕ) : ℝ) / (T : ℝ)) * Real.sin (ω * ((j + h : ℕ) : ℝ)) := rfl
      rw [ha_j, ha_jh, hb_j, hb_jh]
      dsimp only [g]
      rw [show ((j + h : ℕ) : ℝ) = (j : ℝ) + (h : ℝ) by push_cast; rfl] at hcos_add ⊢
      linear_combination ((2 * (j : ℝ) + (h : ℝ)) / (2 * (T : ℝ))) ^ s * ψ ((j : ℝ) / (T : ℝ)) * ψ (((j : ℝ) + (h : ℝ)) / (T : ℝ)) * hcos_add
    rw [hdiff_eq, abs_div, abs_of_pos hTpos]
    have hre_le : |(E (ω * (h : ℝ)) * ∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j).re| ≤
        ‖∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j‖ := by
      have h := Complex.abs_re_le_norm (E (ω * (h : ℝ)) * ∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j)
      rwa [norm_mul, norm_E, one_mul] at h
    have h1mz : 1 ≤ ‖(1 : ℂ) - E (2 * ω)‖ := by
      have h := norm_one_sub_E_two_omega_ge (i + T_thresh) (θ := 0) (by norm_num) (by norm_num)
      simpa only [add_zero] using h
    have hz_ne1 : E (2 * ω) ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at h1mz; linarith only [h1mz]
    have hleft : ∀ k < B, g (k : ℝ) = 0 := by
      intro k hk
      dsimp only [g]
      have hk_le : (k : ℝ) / (T : ℝ) ≤ 49 / 100 := by
        rw [div_le_iff₀ hTpos]
        have h3B : (3 * (B : ℝ)) ≤ (T : ℝ) := by exact_mod_cast hTB
        have hkB : (k : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk.le
        linarith only [h3B, hkB]
      rw [ψ_eq_zero_of_le hk_le, mul_zero, zero_mul]
    have hright : ∀ k < B, g (((T - h + k : ℕ) : ℝ)) = 0 := by
      intro k _
      dsimp only [g]
      have hge : 51 / 100 ≤ (((T - h + k : ℕ) : ℝ) + (h : ℝ)) / (T : ℝ) := by
        rw [le_div_iff₀ hTpos]
        have heq : ((T - h + k : ℕ) : ℝ) + (h : ℝ) = (T : ℝ) + (k : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hh.le]; ring
        rw [heq]; linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hTpos]
      rw [ψ_eq_zero_of_ge hge, mul_zero]
    have habel := norm_sum_zero_boundary_iter B g (E (2 * ω)) (T - h) (norm_E _) hz_ne1 hleft hright
    have hinv1 : (1 / ‖(1 : ℂ) - E (2 * ω)‖) ^ B ≤ 1 :=
      (pow_le_pow_left₀ (by positivity) (by rw [div_le_one (by linarith only [h1mz])]; exact h1mz) B).trans (by rw [one_pow])
    have hfwd_le : ∀ j : ℕ, |(fwdDiff^[B] g) (j : ℝ)| ≤ C_B / (T : ℝ) ^ B :=
      fun j => abs_fwdDiff_iter_le B g hg_cd (by positivity) hg_deriv (j : ℝ)
    have hsum_fwd : (∑ j ∈ Finset.range (T - h), |(fwdDiff^[B] g) (j : ℝ)|) ≤ (T : ℝ) * (C_B / (T : ℝ) ^ B) := by
      refine (Finset.sum_le_sum fun j _ => hfwd_le j).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T h) (by positivity)
    have htot : ‖∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j‖ ≤ (T : ℝ) * (C_B / (T : ℝ) ^ B) := by
      have hm := mul_le_mul hinv1 hsum_fwd (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      rw [one_mul] at hm; exact habel.trans hm
    have hdiv : ‖∑ j ∈ Finset.range (T - h), (g (j : ℝ) : ℂ) * (E (2 * ω)) ^ j‖ / (T : ℝ) ≤ C_B / (T : ℝ) ^ B := by
      rw [div_le_iff₀ hTpos, mul_comm (C_B / (T : ℝ) ^ B) (T : ℝ)]; exact htot
    have hCB_le : C_B ≤ max (2 * (3 * (B : ℝ)) ^ B) C_B + 1 := (le_max_right _ _).trans (by linarith)
    exact (div_le_div_of_nonneg_right hre_le hTpos.le).trans (hdiv.trans (div_le_div_of_nonneg_right hCB_le (by positivity)))
  · push Not at hTB
    have hC_triv : ∀ (f : ℕ → ℝ), (∀ j < T, |f j| ≤ 1) → |C T f s h| ≤ 1 := by
      intro f hf
      dsimp only [C]
      rw [abs_div, abs_of_pos hTpos, div_le_one hTpos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ j ∈ Finset.range (T - h),
          |((2 * (j : ℝ) + (h : ℝ)) / (2 * (T : ℝ))) ^ s * f j * f (j + h)| ≤ 1 := by
        intro j hj
        have hj_lt : j < T - h := Finset.mem_range.mp hj
        rw [abs_mul, abs_mul, abs_pow]
        have hfrac : |(2 * (j : ℝ) + (h : ℝ)) / (2 * (T : ℝ))| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
          have h1 : (j : ℝ) + (h : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : j + h ≤ T)
          have h2 : (j : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : j ≤ T)
          linarith only [h1, h2]
        have hpow1 : |(2 * (j : ℝ) + (h : ℝ)) / (2 * (T : ℝ))| ^ s ≤ 1 :=
          (pow_le_pow_left₀ (abs_nonneg _) hfrac s).trans (by rw [one_pow])
        have hm1 := mul_le_mul hpow1 (hf j (by omega)) (abs_nonneg _) (by norm_num)
        rw [mul_one] at hm1
        have hm2 := mul_le_mul hm1 (hf (j + h) (by omega)) (abs_nonneg _) (by norm_num)
        linarith only [hm2]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le T h
    have ha_bd : ∀ j < T, |a i j| ≤ 1 := fun j _ => by
      dsimp only [a]; rw [abs_mul, abs_of_nonneg (ψ_nonneg ((j : ℝ) / (t i : ℝ)))]
      have h := mul_le_mul (ψ_le_one ((j : ℝ) / (t i : ℝ)))
        (Real.abs_cos_le_one ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))) (abs_nonneg _) (by norm_num)
      linarith only [h]
    have hb_bd : ∀ j < T, |b i j| ≤ 1 := fun j _ => by
      dsimp only [b]; rw [abs_mul, abs_of_nonneg (ψ_nonneg ((j : ℝ) / (t i : ℝ)))]
      have h := mul_le_mul (ψ_le_one ((j : ℝ) / (t i : ℝ)))
        (Real.abs_sin_le_one ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))) (abs_nonneg _) (by norm_num)
      linarith only [h]
    have hdiff2 : |C T (a i) s h - C T (b i) s h| ≤ 2 := by
      have htri := abs_sub (C T (a i) s h) (C T (b i) s h)
      linarith only [htri, hC_triv (a i) ha_bd, hC_triv (b i) hb_bd]
    have hTB_r : (T : ℝ) ≤ 3 * (B : ℝ) := by exact_mod_cast hTB.le
    have hpow_le : (T : ℝ) ^ B ≤ (3 * (B : ℝ)) ^ B :=
      pow_le_pow_left₀ hTpos.le hTB_r B
    have h2_le : (2 : ℝ) ≤ (max (2 * (3 * (B : ℝ)) ^ B) C_B + 1) / (T : ℝ) ^ B := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * (T : ℝ) ^ B ≤ 2 * (3 * (B : ℝ)) ^ B := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      have h2 : 2 * (3 * (B : ℝ)) ^ B ≤ max (2 * (3 * (B : ℝ)) ^ B) C_B + 1 := (le_max_left _ _).trans (by linarith)
      exact h1.trans h2
    exact hdiff2.trans h2_le

lemma mbr15_main :
    let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
    let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
    let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
     E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
    let V := fun (T : ℕ) (a : ℕ → ℝ) =>
     ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
      (a j:ℂ)*(a k:ℂ)*K ((T:ℝ)^3) ((T:ℝ)+j) ((T:ℝ)+k)
    let C := fun (T : ℕ) (a : ℕ → ℝ) (s h : ℕ) =>
     (∑ j ∈ Finset.range (T-h), ((2*(j:ℝ)+h)/(2*T))^s * a j * a (j+h))/(T:ℝ)
    ∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → ℕ → ℝ,
     (∀ i, 100 ≤ t i ∧ (∀ j < t i, |a i j| ≤ 1 ∧ |b i j| ≤ 1) ∧ c ≤ ‖V (t i) (a i)-V (t i) (b i)‖) ∧
     ∀ B : ℕ, 1 ≤ B → ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ h < t i, ∀ s : ℕ, s ≤ 1 →
     |C (t i) (a i) s h-C (t i) (b i) s h| ≤ M/(t i:ℝ)^B := by
  obtain ⟨M1, hM1_nn, hM1_bd⟩ := ψ_iteratedDeriv_bound 1
  set K0 : ℝ := max 1000 (10 ^ 8 * (M1 + 1) ^ 2)
  have hK0_lo : 1000 ≤ K0 := le_max_left _ _
  have hK0_M1 : 10 ^ 8 * (M1 + 1) ^ 2 ≤ K0 := le_max_right _ _
  -- Choose shift N0 so that Tseq N0 dominates both 10^10 * K0^3 and 10^8 * (M1 + 15000)^2
  set T_thresh : ℕ := ⌈max (10 ^ 10 * K0 ^ 3) (10 ^ 8 * (M1 + 15000) ^ 2)⌉₊
  -- Since Tseq is StrictMono, Tseq T_thresh >= T_thresh
  have hTseq_id : ∀ n : ℕ, n ≤ Tseq n := Tseq_strictMono.id_le
  set t : ℕ → ℕ := fun i => Tseq (i + T_thresh)
  have ht_mono : StrictMono t := fun i j hij => Tseq_strictMono (by omega)
  let a : ℕ → ℕ → ℝ := fun i j =>
    ψ ((j : ℝ) / (t i : ℝ)) * Real.cos ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))
  let b : ℕ → ℕ → ℝ := fun i j =>
    ψ ((j : ℝ) / (t i : ℝ)) * Real.sin ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))
  refine ⟨1 / 10 ^ 6, by norm_num, t, ht_mono, a, b, ?_, mbr15_corr_decay T_thresh⟩
  · -- Part 1: 100 <= t i, |a|, |b| <= 1, and 1 / 10^6 <= ‖V (t i) (a i) - V (t i) (b i)‖
    intro i
    have hT_big : (10 : ℝ) ^ 20 ≤ (t i : ℝ) := Tseq_ge (i + T_thresh)
    have hTpos : (0 : ℝ) < (t i : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
    have hT100 : 100 ≤ t i := by
      have : (100 : ℝ) ≤ (t i : ℝ) := by linarith only [hT_big, (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 20)]
      exact_mod_cast this
    have hT_ge_thresh : max (10 ^ 10 * K0 ^ 3) (10 ^ 8 * (M1 + 15000) ^ 2) ≤ (t i : ℝ) := by
      have h1 : (T_thresh : ℝ) ≤ (t i : ℝ) := by
        have hnat : T_thresh ≤ t i := (Nat.le_add_left T_thresh i).trans (hTseq_id (i + T_thresh))
        exact_mod_cast hnat
      exact (Nat.le_ceil _).trans h1
    have hT_K0 : 10 ^ 10 * K0 ^ 3 ≤ (t i : ℝ) := (le_max_left _ _).trans hT_ge_thresh
    have hT_M1 : 10 ^ 8 * (M1 + 15000) ^ 2 ≤ (t i : ℝ) := (le_max_right _ _).trans hT_ge_thresh
    refine ⟨hT100, fun j _ => ⟨?_, ?_⟩, ?_⟩
    · dsimp only [a]; rw [abs_mul, abs_of_nonneg (ψ_nonneg ((j : ℝ) / (t i : ℝ)))]
      have hm := mul_le_mul (ψ_le_one ((j : ℝ) / (t i : ℝ)))
        (Real.abs_cos_le_one ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))) (abs_nonneg _) (by norm_num)
      linarith only [hm]
    · dsimp only [b]; rw [abs_mul, abs_of_nonneg (ψ_nonneg ((j : ℝ) / (t i : ℝ)))]
      have hm := mul_le_mul (ψ_le_one ((j : ℝ) / (t i : ℝ)))
        (Real.abs_sin_le_one ((3 * Real.log (t i : ℝ) - Real.log 2) * (j : ℝ))) (abs_nonneg _) (by norm_num)
      linarith only [hm]
    · set T : ℕ := t i
      set ω : ℝ := 3 * Real.log (T : ℝ) - Real.log 2
      set w_neg : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (-(ω * (j : ℝ)))
      set w_pos : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (ω * (j : ℝ))
      -- Exact decomposition (a j)*(a k) - (b j)*(b k) = (1/2) * (w_neg j * w_neg k + w_pos j * w_pos k)
      have hab_decomp : ∀ j k : ℕ,
          ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) - ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (w_neg j * w_neg k + w_pos j * w_pos k) := by
        intro j k
        have hreal : a i j * a i k - b i j * b i k =
            ψ ((j : ℝ) / (T : ℝ)) * ψ ((k : ℝ) / (T : ℝ)) * Real.cos (ω * (j : ℝ) + ω * (k : ℝ)) := by
          have ha_j : a i j = ψ ((j : ℝ) / (T : ℝ)) * Real.cos (ω * (j : ℝ)) := rfl
          have ha_k : a i k = ψ ((k : ℝ) / (T : ℝ)) * Real.cos (ω * (k : ℝ)) := rfl
          have hb_j : b i j = ψ ((j : ℝ) / (T : ℝ)) * Real.sin (ω * (j : ℝ)) := rfl
          have hb_k : b i k = ψ ((k : ℝ) / (T : ℝ)) * Real.sin (ω * (k : ℝ)) := rfl
          rw [ha_j, ha_k, hb_j, hb_k, Real.cos_add]; ring
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hreal,
          Complex.ofReal_mul, Complex.ofReal_mul]
        have hcs : ((Real.cos (ω * (j : ℝ) + ω * (k : ℝ)) : ℝ) : ℂ) =
            (E (ω * (j : ℝ) + ω * (k : ℝ)) + E (-(ω * (j : ℝ) + ω * (k : ℝ)))) / 2 := by
          unfold E
          have h1 : Complex.exp (Complex.I * ((ω * (j : ℝ) + ω * (k : ℝ) : ℝ) : ℂ)) =
              Complex.exp (((ω * (j : ℝ) + ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by congr 1; ring
          have h2 : Complex.exp (Complex.I * ((-(ω * (j : ℝ) + ω * (k : ℝ)) : ℝ) : ℂ)) =
              Complex.exp (-((ω * (j : ℝ) + ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
            congr 1; push_cast; ring
          rw [Complex.ofReal_cos, Complex.cos, h1, h2]
        rw [hcs, E_add, show -(ω * (j : ℝ) + ω * (k : ℝ)) = -(ω * (j : ℝ)) + -(ω * (k : ℝ)) by ring, E_add]
        dsimp only [w_neg, w_pos]; ring
      have hV_eq :
          (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) -
          (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) =
          (1 / 2 : ℂ) * (midTermW T 0 w_neg +
            ((∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_neg j * w_neg k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) - midTermW T 0 w_neg) +
            (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_pos j * w_pos k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) +
            (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, (w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k))) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : (∑ j ∈ Finset.range T, ((∑ k ∈ Finset.range T, ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) -
              (∑ k ∈ Finset.range T, ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)))) =
            (1 / 2 : ℂ) * ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
              (w_neg j * w_neg k + w_pos j * w_pos k) * (K_tail T ((T : ℝ) + j) ((T : ℝ) + k) + K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_mul, hab_decomp j k, K_eq_tail_add_mid hT100]; ring
        rw [h1]; congr 1
        simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
        ring
      change 1 / 10 ^ 6 ≤ ‖(∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((a i j : ℝ) : ℂ) * ((a i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k)) -
          (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, ((b i j : ℝ) : ℂ) * ((b i k : ℝ) : ℂ) * K ((T : ℝ) ^ 3) ((T : ℝ) + j) ((T : ℝ) + k))‖
      rw [hV_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hm0 := resonant_m0_lower hT_big hM1_nn hM1_bd hK0_lo hK0_M1 hT_K0
      have hm1 := resonant_mge1_bound hT100 hT_big
      have hpos := antiresonant_mid_bound (i + T_thresh) hM1_nn hM1_bd
      have hpos_small : 4 * (M1 + 15000) ^ 2 / (T : ℝ) ≤ 1 / 10 ^ 6 := by
        rw [div_le_iff₀ hTpos]
        have h1 : (4 : ℝ) * (M1 + 15000) ^ 2 ≤ (1 / 10 ^ 6 : ℝ) * (10 ^ 8 * (M1 + 15000) ^ 2) := by
          have hnn : 0 ≤ (M1 + 15000) ^ 2 := sq_nonneg _; linarith only [hnn]
        have h2 := mul_le_mul_of_nonneg_left hT_M1 (by positivity : 0 ≤ (1 / 10 ^ 6 : ℝ))
        linarith only [h1, h2]
      have htail_bd : ‖∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
          (w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k)‖ ≤ 1 / 10 ^ 6 := by
        have hjk : ∀ j ∈ Finset.range T, ∀ k ∈ Finset.range T,
            ‖(w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k)‖ ≤
            24000 / (T : ℝ) ^ 3 := by
          intro j hj k hk
          rw [norm_mul]
          have hw1 : ‖w_neg j * w_neg k + w_pos j * w_pos k‖ ≤ 2 := by
            have hwn : ∀ n : ℕ, ‖w_neg n‖ ≤ 1 := fun n => by
              dsimp only [w_neg]; rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]; exact ψ_le_one _
            have hwp : ∀ n : ℕ, ‖w_pos n‖ ≤ 1 := fun n => by
              dsimp only [w_pos]; rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]; exact ψ_le_one _
            refine (norm_add_le _ _).trans ?_
            have ha : ‖w_neg j * w_neg k‖ ≤ 1 := by
              rw [norm_mul]
              have h := mul_le_mul (hwn j) (hwn k) (norm_nonneg _) (by norm_num)
              linarith only [h]
            have hb : ‖w_pos j * w_pos k‖ ≤ 1 := by
              rw [norm_mul]
              have h := mul_le_mul (hwp j) (hwp k) (norm_nonneg _) (by norm_num)
              linarith only [h]
            linarith only [ha, hb]
          have hj_m : (T : ℝ) + (j : ℝ) ∈ Set.Ico (T : ℝ) (2 * T) :=
            ⟨by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
             by have hlt : (j : ℝ) < (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
                linarith only [hlt]⟩
          have hk_m : (T : ℝ) + (k : ℝ) ∈ Set.Ico (T : ℝ) (2 * T) :=
            ⟨by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
             by have hlt : (k : ℝ) < (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
                linarith only [hlt]⟩
          have hkt := K_tail_le hT100 hj_m hk_m
          have hm := mul_le_mul hw1 hkt (norm_nonneg _) (by norm_num)
          linarith only [hm, show (2 : ℝ) * (12000 / (T : ℝ) ^ 3) = 24000 / (T : ℝ) ^ 3 by ring]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk => hjk j hj k hk)).trans ?_)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have heq : (T : ℝ) * ((T : ℝ) * (24000 / (T : ℝ) ^ 3)) = 24000 / (T : ℝ) := by field_simp [hTpos.ne']
        rw [heq, div_le_iff₀ hTpos]
        linarith only [hT_big, (by norm_num : (24000 : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * (10 : ℝ) ^ 20)]
      set E1 := (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_neg j * w_neg k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) - midTermW T 0 w_neg
      set E2 := ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_pos j * w_pos k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)
      set E3 := ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, (w_neg j * w_neg k + w_pos j * w_pos k) * K_tail T ((T : ℝ) + j) ((T : ℝ) + k)
      have htri := norm_sub_norm_le (midTermW T 0 w_neg) (-(E1 + E2 + E3))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hE_sum : ‖E1 + E2 + E3‖ ≤ 3 / 10 ^ 6 := by
        have h1 := norm_add_le (E1 + E2) E3
        have h2 := norm_add_le E1 E2
        linarith only [h1, h2, hm1, hpos, hpos_small, htail_bd]
      have hrew : midTermW T 0 w_neg + E1 + E2 + E3 = midTermW T 0 w_neg + (E1 + E2 + E3) := by ring
      rw [hrew]
      linarith only [htri, hm0, hE_sum]

end

end Conjectures.TriangleLogSaving.Mbr15Proof

theorem Conjectures.TriangleLogSaving.Mbr15 : (open scoped Classical in
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
 E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
let V := fun (T : ℕ) (a : ℕ → ℝ) =>
 ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
  (a j:ℂ)*(a k:ℂ)*K ((T:ℝ)^3) ((T:ℝ)+j) ((T:ℝ)+k)
let C := fun (T : ℕ) (a : ℕ → ℝ) (s h : ℕ) =>
 (∑ j ∈ Finset.range (T-h), ((2*(j:ℝ)+h)/(2*T))^s * a j * a (j+h))/(T:ℝ)
∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → ℕ → ℝ,
 (∀ i, 100 ≤ t i ∧ (∀ j < t i, |a i j| ≤ 1 ∧ |b i j| ≤ 1) ∧ c ≤ ‖V (t i) (a i)-V (t i) (b i)‖) ∧
 ∀ B : ℕ, 1 ≤ B → ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ h < t i, ∀ s : ℕ, s ≤ 1 →
 |C (t i) (a i) s h-C (t i) (b i) s h| ≤ M/(t i:ℝ)^B) :=
  Conjectures.TriangleLogSaving.Mbr15Proof.mbr15_main
