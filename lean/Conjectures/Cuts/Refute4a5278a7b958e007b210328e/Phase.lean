import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

open Filter Set AnalyticNumberTheory.AnalyticTools.Gamma
open scoped Topology

namespace Shift18

private theorem deriv_logGamma (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    {w : ℂ} (hw : 0 < w.re) : deriv G w = digamma w := by
  have he : (fun v => Complex.exp (G v)) =ᶠ[𝓝 w] Complex.Gamma := by
    have ho : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hw] with v hv
    exact (hG.2 v hv).2
  have h := (((hG.2 w hw).1.hasDerivAt.cexp).congr_of_eventuallyEq he.symm).deriv
  rw [(hG.2 w hw).2] at h
  symm
  rw [digamma, div_eq_iff (Complex.Gamma_ne_zero_of_re_pos hw)]
  rw [h, mul_comm]

theorem theta_hasDeriv (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (u : ℂ) (hu : |u.im| ≤ 1/4) :
    HasDerivAt (SM23.th G)
      ((digamma (1/4+Complex.I*u/2) + digamma (1/4-Complex.I*u/2))/4
      - (Real.log Real.pi:ℂ)/2) u := by
  let A : ℂ → ℂ := fun z => 1/4+Complex.I*z/2
  let B : ℂ → ℂ := fun z => 1/4-Complex.I*z/2
  have hA : HasDerivAt A (Complex.I/2) u := by
    simpa [A] using (((hasDerivAt_id u).const_mul Complex.I).div_const 2).const_add (1/4)
  have hB : HasDerivAt B (-(Complex.I/2)) u := by
    simpa [B, Pi.sub_def] using (hasDerivAt_const u (1/4 : ℂ)).sub
      (((hasDerivAt_id u).const_mul Complex.I).div_const 2)
  have hAp : 0 < (A u).re := by simp [A]; linarith [(abs_le.mp hu).2]
  have hBp : 0 < (B u).re := by simp [B]; linarith [(abs_le.mp hu).1]
  have hGa := ((hG.2 _ hAp).1.hasDerivAt).comp u hA
  have hGb := ((hG.2 _ hBp).1.hasDerivAt).comp u hB
  rw [deriv_logGamma G hG hAp] at hGa
  rw [deriv_logGamma G hG hBp] at hGb
  have hl := (((hasDerivAt_id u).mul_const (Real.log Real.pi:ℂ)).div_const 2)
  have H := ((hGa.sub hGb).div_const (2*Complex.I)).sub hl
  change HasDerivAt (SM23.th G) _ u at H
  convert H using 1
  dsimp [A, B]
  field_simp [Complex.I_ne_zero]
  ring

private theorem horizontal_log (σ r : ℝ) (hr : r ≠ 0) :
    ‖Complex.log ((σ:ℂ)+(r:ℂ)*Complex.I) - Complex.log ((r:ℂ)*Complex.I)‖ ≤
      |r|⁻¹ * |σ| := by
  let S : Set ℂ := {w | r ≤ w.im} ∩ {w | w.im ≤ r}
  have hs : Convex ℝ S := (convex_halfSpace_im_ge r).inter (convex_halfSpace_im_le r)
  have him (w : ℂ) (hw : w ∈ S) : w.im = r := le_antisymm hw.2 hw.1
  have hslit (w : ℂ) (hw : w ∈ S) : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr ((him w hw).symm ▸ hr))
  have hderiv (w : ℂ) (hw : w ∈ S) : ‖deriv Complex.log w‖ ≤ |r|⁻¹ := by
    rw [(Complex.hasDerivAt_log (hslit w hw)).deriv, norm_inv]
    have h := Complex.abs_im_le_norm w
    rw [him w hw] at h
    exact inv_anti₀ (abs_pos.mpr hr) h
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (Complex.hasDerivAt_log (hslit w hw)).differentiableAt)
    hderiv hs (x := (r:ℂ)*Complex.I) (y := (σ:ℂ)+(r:ℂ)*Complex.I)
    (by simp [S]) (by simp [S])
  simpa [Complex.norm_real, Real.norm_eq_abs] using hb

private theorem digamma_comparison (σ r : ℝ) (hσ : σ ∈ Set.Icc 0 1) (hr : 1 ≤ |r|) :
    ‖digamma ((σ:ℂ)+(r:ℂ)*Complex.I) - Complex.log ((r:ℂ)*Complex.I)‖ ≤
      (1/2+(1+8*((max |(0:ℝ)| |(1:ℝ)|)^2+1)^(3/2:ℝ))/12+1) / |r| := by
  have hr' : 0 < |r| := by linarith
  have h₁ := norm_digamma_sub_log_strip_le hσ hr
  have h₂ := horizontal_log σ r (abs_pos.mp hr')
  have h₃ := mul_le_mul_of_nonneg_left (show |σ| ≤ 1 by simpa [abs_of_nonneg hσ.1] using hσ.2)
    (inv_nonneg.mpr hr'.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Complex.log ((σ:ℂ)+(r:ℂ)*Complex.I)) _).trans ?_
  rw [add_div]
  exact add_le_add h₁ (by simpa [one_div, mul_comm] using h₂.trans h₃)

/-- The phase derivative differs from its real leading term by a reciprocal-height error. -/
theorem theta_deriv {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 10≤z.re → |z.im|≤1/4 →
      ‖deriv (SM23.th G) z - ((Real.log (z.re/(2*Real.pi))/2:ℝ):ℂ)‖ ≤ C/z.re := by
  let C : ℝ := 1/2+(1+8*((max |(0:ℝ)| |(1:ℝ)|)^2+1)^(3/2:ℝ))/12+1
  refine ⟨C, by dsimp [C]; positivity, fun z hz hi ↦ ?_⟩
  let r : ℝ := z.re/2
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr' : 0 < r := by linarith
  let σ : ℝ := 1/4-z.im/2
  let τ : ℝ := 1/4+z.im/2
  have hσ : σ ∈ Set.Icc 0 1 := ⟨by dsimp [σ]; linarith [(abs_le.mp hi).2],
    by dsimp [σ]; linarith [(abs_le.mp hi).1]⟩
  have hτ : τ ∈ Set.Icc 0 1 := ⟨by dsimp [τ]; linarith [(abs_le.mp hi).1],
    by dsimp [τ]; linarith [(abs_le.mp hi).2]⟩
  have hb := digamma_comparison σ r hσ (by rwa [abs_of_pos hr'])
  have hc := digamma_comparison τ (-r) hτ (by rwa [abs_neg, abs_of_pos hr'])
  rw [abs_of_pos hr'] at hb
  rw [abs_neg, abs_of_pos hr'] at hc
  have hp : (1/4+Complex.I*z/2) = (σ:ℂ)+(r:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [σ, r, neg_div, sub_eq_add_neg]
  have hm : (1/4-Complex.I*z/2) = (τ:ℂ)+((-r:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [τ, r, neg_div]
  have hl : Complex.log ((r:ℂ)*Complex.I) + Complex.log (((-r:ℝ):ℂ)*Complex.I) =
      2*(Real.log r:ℂ) := by
    rw [show ((-r:ℝ):ℂ)*Complex.I = (r:ℂ)*(-Complex.I) by push_cast; ring,
      Complex.log_ofReal_mul hr' Complex.I_ne_zero,
      Complex.log_ofReal_mul hr' (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_I, Complex.log_neg_I]
    ring
  have hL : Real.log (z.re/(2*Real.pi)) = Real.log r - Real.log Real.pi := by
    rw [show z.re/(2*Real.pi) = r / Real.pi by dsimp [r]; ring,
      Real.log_div hr'.ne' Real.pi_pos.ne']
  rw [(theta_hasDeriv G hG z hi).deriv, hp, hm, hL]
  push_cast only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  rw [show ((digamma ((σ:ℂ)+(r:ℂ)*Complex.I) + digamma ((τ:ℂ)+((-r:ℝ):ℂ)*Complex.I))/4
      - (Real.log Real.pi:ℂ)/2 - ((Real.log r:ℂ)-(Real.log Real.pi:ℂ))/2) =
    ((digamma ((σ:ℂ)+(r:ℂ)*Complex.I) - Complex.log ((r:ℂ)*Complex.I)) +
      (digamma ((τ:ℂ)+((-r:ℝ):ℂ)*Complex.I) - Complex.log (((-r:ℝ):ℂ)*Complex.I)))/4 by
    rw [show (Real.log r:ℂ) = (Complex.log ((r:ℂ)*Complex.I) +
        Complex.log (((-r:ℝ):ℂ)*Complex.I))/2 by rw [hl]; ring]
    ring]
  rw [norm_div, show ‖(4:ℂ)‖ = 4 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  apply (norm_add_le _ _).trans
  have he : C/r + C/r = C/z.re * 4 := by dsimp [r]; ring
  rw [← he]
  exact add_le_add hb hc

end Shift18
