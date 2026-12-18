import Mathlib

open Filter
open Complex

theorem Conjectures.Cuts.Refuted362725fc7d6d2f730e9e641 : ¬ (∀ (θ σ A C1 : ℝ) (H : ℂ → ℂ),
  0 < θ → θ < σ → σ < 1 / 2 → 0 ≤ A → 0 < C1 →
  let Ω : Set ℂ := {s : ℂ | θ < s.re}
  DifferentiableOn ℂ H Ω →
  (∀ s ∈ Ω, H s ≠ 0) →
  H 1 = 1 →
  (∀ s : ℂ, θ < s.re → s.re ≤ 2 → ‖H s‖ ≤ C1 * Real.rpow (1 + |s.im|) A) →
  ∃ (B C2 : ℝ), 0 ≤ B ∧ 0 < C2 ∧
    ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
      ‖deriv H s / H s‖ ≤ C2 * Real.rpow (1 + |s.im|) B) := by

  intro h
  let G : ℂ → ℂ := fun s => exp ((s-1)*I)
  let H : ℂ → ℂ := fun s => exp (1-G s)
  have hG (s : ℂ) : HasDerivAt G (G s * I) s := by
    simpa only [G,one_mul] using (((hasDerivAt_id' s).sub_const 1).mul_const I).cexp
  have hH (s : ℂ) : HasDerivAt H (H s * -(G s * I)) s := ((hG s).const_sub 1).cexp
  have hn (s : ℂ) : H s ≠ 0 := exp_ne_zero _
  have hbound (s : ℂ) (hl : 1/8 < s.re) (hr : s.re ≤ 2) :
      ‖H s‖ ≤ Real.exp 1 * Real.rpow (1+|s.im|) 0 := by
    change ‖H s‖ ≤ Real.exp 1 * (1+|s.im|)^(0:ℝ)
    unfold H G
    rw [Real.rpow_zero,mul_one,norm_exp,Real.exp_le_exp,sub_re,one_re,exp_re]
    apply sub_le_self
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    simp only [mul_I_im,sub_re,one_re,Set.mem_Icc]
    constructor <;> linarith [Real.pi_gt_three]
  obtain ⟨B,C,_,_,hc⟩ := h (1/8) (1/4) 0 (Real.exp 1) H
    (by norm_num) (by norm_num) (by norm_num) le_rfl (Real.exp_pos _)
    (fun s _ => (hH s).differentiableAt.differentiableWithinAt)
    (fun s _ => hn s) (by simp [H,G]) hbound
  obtain ⟨x,hx,hv⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_exp_div_rpow_atTop B).eventually (eventually_gt_atTop (C*Real.exp 1)))).exists
  let s := 1 + ((1-x:ℝ):ℂ) * I
  have hs : s.re = 1 := by simp [s]
  have hi : s.im = 1-x := by simp [s]
  have he : deriv H s / H s = -(G s * I) := by
    rw [(hH s).deriv, mul_div_cancel_left₀ _ (hn s)]
  specialize hc s (by rw [hs]; norm_num) (by rw [hs];norm_num)
  rw [he,norm_neg,norm_mul,norm_I,mul_one,hi,abs_of_neg (by linarith : 1-x < 0),
    show 1 + -(1-x) = x by ring] at hc
  unfold G at hc
  rw [norm_exp,mul_I_re,sub_im,hi,one_im,sub_zero,neg_sub,Real.exp_sub] at hc
  change Real.exp x / Real.exp 1 ≤ C*x^B at hc
  change C*Real.exp 1 < Real.exp x / x^B at hv
  rw [div_le_iff₀ (Real.exp_pos _)] at hc
  rw [lt_div_iff₀ (by positivity : 0 < x^B)] at hv
  linarith