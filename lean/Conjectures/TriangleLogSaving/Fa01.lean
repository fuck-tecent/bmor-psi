import Mathlib

namespace Fa01Aux

open Real Complex MeasureTheory Filter Topology

private lemma integrableOn_exp_neg_two_mul_cos (d : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-2 * t) * Real.cos (d * t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
    simpa [mul_comm] using this
  refine h1.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-2 * t) * |Real.cos (d * t)|
      ≤ Real.exp (-2 * t) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
    _ = Real.exp (-2 * t) := mul_one _

private lemma integral_Ioi_exp_neg_two_mul_cos (d : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos (d * t)) = 2 / (4 + d ^ 2) := by
  let a : ℂ := -(2 : ℂ) + Complex.I * (d : ℂ)
  have ha_ne : a ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [a] at hre
  let f : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ))
  let F : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ)) / a
  have hder : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t :=
      h1.cexp
    exact (h2.div_const a).congr_deriv (by simp [f, mul_div_cancel_right₀ _ ha_ne])
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) := by
      have := integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
      simpa [mul_comm] using this
    refine h1.mono' (by dsimp only [f]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [f]
    rw [Complex.norm_exp]
    have hre : (a * (t : ℂ)).re = -2 * t := by
      simp [a, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
  have hF_tendsto_top : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖F t‖) = fun t : ℝ => Real.exp (-2 * t) / ‖a‖ := by
      ext t
      dsimp only [F]
      rw [norm_div, Complex.norm_exp]
      have hre : (a * (t : ℂ)).re = -2 * t := by
        simp [a, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
    rw [hnorm]
    have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    simpa using hexp.div_const ‖a‖
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder hf_int hF_tendsto_top
  have hre_int : (∫ t in Set.Ioi (0 : ℝ), (f t).re) = (∫ t in Set.Ioi (0 : ℝ), f t).re :=
    Complex.reCLM.integral_comp_comm hf_int
  have hfre : ∀ t : ℝ, (f t).re = Real.exp (-2 * t) * Real.cos (d * t) := by
    intro t
    dsimp only [f, a]
    rw [show (-(2 : ℂ) + Complex.I * (d : ℂ)) * (t : ℂ) =
      ((-2 * t : ℝ) : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hF0 : (0 - F 0).re = 2 / (4 + d ^ 2) := by
    dsimp only [F, a]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, Complex.neg_re,
      one_div, Complex.inv_re]
    have hre : (-(2 : ℂ) + Complex.I * (d : ℂ)).re = -2 := by simp
    have him : (-(2 : ℂ) + Complex.I * (d : ℂ)).im = d := by simp
    have hns : Complex.normSq (-(2 : ℂ) + Complex.I * (d : ℂ)) = 4 + d ^ 2 := by
      rw [Complex.normSq_apply, hre, him]; ring
    rw [hre, hns]
    ring
  calc (∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos (d * t))
      = ∫ t in Set.Ioi (0 : ℝ), (f t).re := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro t _; exact (hfre t).symm
    _ = (∫ t in Set.Ioi (0 : ℝ), f t).re := hre_int
    _ = (0 - F 0).re := by rw [hint]
    _ = 2 / (4 + d ^ 2) := hF0

private lemma sum_cos_diff_nonneg (n : ℕ) (γ : Fin n → ℝ) (s : ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, Real.cos (s * (γ i - γ j)) := by
  have heq : (∑ i : Fin n, ∑ j : Fin n, Real.cos (s * (γ i - γ j))) =
      (∑ i : Fin n, Real.cos (s * γ i)) ^ 2 + (∑ i : Fin n, Real.sin (s * γ i)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_sub, Real.cos_sub]
  rw [heq]
  positivity

end Fa01Aux

theorem Conjectures.TriangleLogSaving.Fa01 : (∀ (T : ℝ), 2 ≤ T → ∀ (n : ℕ) (γ : Fin n → ℝ),
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let F : ℝ → ℝ := fun α =>
    (2 * Real.pi / (T * Real.log T)) *
      (∑ i : Fin n, ∑ j : Fin n,
        (w (γ i - γ j) : ℂ) *
          Complex.exp (Complex.I * ((α * (γ i - γ j) * Real.log T : ℝ) : ℂ))).re
  ∀ α : ℝ, 0 ≤ F α ∧ F α ≤ F 0) := by
  intro T hT n γ w F α
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hCpos : 0 < 2 * Real.pi / (T * Real.log T) := by positivity
  have hF_eq : ∀ a : ℝ, F a = (2 * Real.pi / (T * Real.log T)) *
      ∑ i : Fin n, ∑ j : Fin n, w (γ i - γ j) * Real.cos (a * (γ i - γ j) * Real.log T) := by
    intro a
    dsimp only [F]
    congr 1
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  constructor
  · rw [hF_eq α]
    apply mul_nonneg hCpos.le
    let u : ℝ := α * Real.log T
    have hw_int : ∀ i j : Fin n,
        w (γ i - γ j) * Real.cos (α * (γ i - γ j) * Real.log T) =
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))) := by
      intro i j
      have h1 : w (γ i - γ j) = 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t) * Real.cos ((γ i - γ j) * t) := by
        dsimp only [w]
        rw [Fa01Aux.integral_Ioi_exp_neg_two_mul_cos (γ i - γ j)]
        ring
      rw [h1, mul_assoc, ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro t _
      have htrig : 2 * Real.cos ((γ i - γ j) * t) * Real.cos (α * (γ i - γ j) * Real.log T) =
          Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j)) := by
        have h1 : (t + u) * (γ i - γ j) = (γ i - γ j) * t + α * (γ i - γ j) * Real.log T := by
          dsimp only [u]; ring
        have h2 : (t - u) * (γ i - γ j) = (γ i - γ j) * t - α * (γ i - γ j) * Real.log T := by
          dsimp only [u]; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
      dsimp only
      rw [← htrig]
      ring
    simp_rw [hw_int]
    have hint_ij : ∀ i j : Fin n,
        MeasureTheory.IntegrableOn (fun t : ℝ =>
          Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))))
          (Set.Ioi 0) := by
      intro i j
      have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) := by
        have := integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
        simpa [mul_comm] using this
      refine (h1.const_mul 2).mono' (by fun_prop) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hc1 := Real.abs_cos_le_one ((t + u) * (γ i - γ j))
      have hc2 := Real.abs_cos_le_one ((t - u) * (γ i - γ j))
      have htri : |Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      calc Real.exp (-2 * t) * _ ≤ Real.exp (-2 * t) * 2 :=
            mul_le_mul_of_nonneg_left htri (Real.exp_nonneg _)
        _ = 2 * Real.exp (-2 * t) := mul_comm _ _
    have hfinset_int_able : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ → ℝ),
        (∀ k ∈ s, MeasureTheory.IntegrableOn (g k) (Set.Ioi 0)) →
        MeasureTheory.IntegrableOn (fun t => ∑ k ∈ s, g k t) (Set.Ioi 0) := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have h1 : (fun t => ∑ k ∈ Finset.cons a s ha, g k t) = fun t => g a t + ∑ k ∈ s, g k t := by
          ext t; exact Finset.sum_cons ha
        rw [h1]
        exact (hg a (Finset.mem_cons_self a s)).add (ih (fun k hk => hg k (Finset.mem_cons_of_mem hk)))
    have hfinset_int : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ → ℝ),
        (∀ k ∈ s, MeasureTheory.IntegrableOn (g k) (Set.Ioi 0)) →
        (∑ k ∈ s, ∫ t in Set.Ioi (0 : ℝ), g k t) = ∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ s, g k t := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        rw [ih (fun k hk => hg k (Finset.mem_cons_of_mem hk))]
        exact (MeasureTheory.integral_add (hg a (Finset.mem_cons_self a s))
          (hfinset_int_able s g (fun k hk => hg k (Finset.mem_cons_of_mem hk)))).symm
    have hsum_int : (∑ i : Fin n, ∑ j : Fin n, ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j)))) =
        ∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n,
          Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))) := by
      calc (∑ i : Fin n, ∑ j : Fin n, ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))))
          = ∑ i : Fin n, ∫ t in Set.Ioi (0 : ℝ), ∑ j : Fin n,
              Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))) := by
              apply Finset.sum_congr rfl; intro i _
              exact hfinset_int Finset.univ _ (fun j _ => hint_ij i j)
        _ = ∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n,
              Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j))) := by
              exact hfinset_int Finset.univ _ (fun i _ => hfinset_int_able Finset.univ _ (fun j _ => hint_ij i j))
    rw [hsum_int]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro t _
    have hfactor : (∑ i : Fin n, ∑ j : Fin n,
        Real.exp (-2 * t) * (Real.cos ((t + u) * (γ i - γ j)) + Real.cos ((t - u) * (γ i - γ j)))) =
        Real.exp (-2 * t) * ((∑ i : Fin n, ∑ j : Fin n, Real.cos ((t + u) * (γ i - γ j))) +
          (∑ i : Fin n, ∑ j : Fin n, Real.cos ((t - u) * (γ i - γ j)))) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hfactor]
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (Fa01Aux.sum_cos_diff_nonneg n γ (t + u))
        (Fa01Aux.sum_cos_diff_nonneg n γ (t - u)))
  · rw [hF_eq α, hF_eq 0]
    apply mul_le_mul_of_nonneg_left _ hCpos.le
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hw_nn : 0 ≤ w (γ i - γ j) := by dsimp only [w]; positivity
    calc w (γ i - γ j) * Real.cos (α * (γ i - γ j) * Real.log T)
        ≤ w (γ i - γ j) * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hw_nn
      _ = w (γ i - γ j) := mul_one _
