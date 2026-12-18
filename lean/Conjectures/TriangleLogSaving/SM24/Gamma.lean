import Conjectures.TriangleLogSaving.SM23

open Filter Set
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace Mesh24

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

private theorem deriv_theta (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (u : ℝ) :
    deriv (SM23.th G) (u : ℂ) =
      (digamma (1/4+Complex.I*(u:ℂ)/2) + digamma (1/4-Complex.I*(u:ℂ)/2))/4
      - (Real.log Real.pi:ℂ)/2 := by
  let A : ℂ → ℂ := fun z => 1/4+Complex.I*z/2
  let B : ℂ → ℂ := fun z => 1/4-Complex.I*z/2
  have hA : HasDerivAt A (Complex.I/2) (u:ℂ) := by
    simpa [A] using (((hasDerivAt_id (u:ℂ)).const_mul Complex.I).div_const 2).const_add (1/4)
  have hB : HasDerivAt B (-(Complex.I/2)) (u:ℂ) := by
    simpa [B, Pi.sub_def] using (hasDerivAt_const (u:ℂ) (1/4 : ℂ)).sub
      (((hasDerivAt_id (u:ℂ)).const_mul Complex.I).div_const 2)
  have hAp : 0 < (A (u:ℂ)).re := by norm_num [A]
  have hBp : 0 < (B (u:ℂ)).re := by norm_num [B]
  have hGa := ((hG.2 _ hAp).1.hasDerivAt).comp (u:ℂ) hA
  have hGb := ((hG.2 _ hBp).1.hasDerivAt).comp (u:ℂ) hB
  rw [deriv_logGamma G hG hAp] at hGa
  rw [deriv_logGamma G hG hBp] at hGb
  have hl := (((hasDerivAt_id (u:ℂ)).mul_const (Real.log Real.pi:ℂ)).div_const 2)
  have H := (((hGa.sub hGb).div_const (2*Complex.I)).sub hl).deriv
  change deriv (SM23.th G) (u:ℂ) = _ at H
  rw [H]
  dsimp [A, B]
  field_simp [Complex.I_ne_zero]
  ring

private theorem digamma_error : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ |r| →
    |(digamma ((1/4:ℂ)+(r:ℂ)*Complex.I)).re - Real.log (|r|)| ≤ C := by
  let D : ℝ := 1/2 + (1 + 8 * ((max |(0:ℝ)| |(1:ℝ)|)^2 + 1)^(3/2:ℝ))/12
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + Real.log 2, by positivity, ?_⟩
  intro r hr
  let z : ℂ := (1/4:ℂ) + (r:ℂ)*Complex.I
  have hnorm : |r| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have hnorm' : ‖z‖ ≤ 2*|r| := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    norm_num [z] at h
    linarith
  have hd := norm_digamma_sub_log_strip_le (σ₁ := 0) (σ₂ := 1) (σ := 1/4)
    (t := r) (by norm_num : (1/4:ℝ) ∈ Set.Icc 0 1) hr
  have hd' : |(digamma z).re - Real.log ‖z‖| ≤ D / |r| := by
    have hz : ((↑(1/4:ℝ) : ℂ) + (r:ℂ)*Complex.I) = z := by norm_num [z]
    rw [hz] at hd
    simpa only [Complex.sub_re, Complex.log_re] using (Complex.abs_re_le_norm _).trans hd
  have hloglow := Real.log_le_log (show 0 < |r| by linarith) hnorm
  have hloghigh := Real.log_le_log (show 0 < ‖z‖ by linarith) hnorm'
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith)] at hloghigh
  calc
    _ ≤ |(digamma z).re - Real.log ‖z‖| + |Real.log ‖z‖ - Real.log (|r|)| := abs_sub_le ..
    _ ≤ D + Real.log 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hloglow)]
      linarith [hd'.trans (div_le_self hD.le hr)]

private theorem phase_lower : ∃ b : ℝ, 0 < b ∧ ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    ∀ u y : ℝ, 2 ≤ u → 0 ≤ y → y ≤ 1/10000 →
      b ≤ ‖Complex.exp (Complex.I * SM23.th G ((u:ℂ) - (y:ℂ)*Complex.I))‖ := by
  obtain ⟨c, C, hc, hcC, h⟩ := norm_complex_gamma_strip_bounds (1/12) (5/12)
  have hC := hc.trans_le hcC
  refine ⟨Real.sqrt (c/C) / Real.pi, by positivity, ?_⟩
  intro G hG u y hu hy hy'
  let z : ℂ := (u:ℂ) - (y:ℂ)*Complex.I
  have hyz : z.im = -y := by simp [z]
  have hz : |z.im| < 1/2 := by rw [hyz, abs_neg, abs_of_nonneg hy]; linarith
  have e₁ : (1/4+Complex.I*z/2) =
      ((1/4 + y/2 : ℝ):ℂ) + ((u/2:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z]
  have e₂ : (1/4-Complex.I*z/2) =
      ((1/4 - y/2 : ℝ):ℂ) + ((-(u/2):ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z]
  have ht : 1 ≤ u/2 := by linarith
  have ht' : (0:ℝ) ≤ u/2 := by linarith
  have h₁ := (h (σ := 1/4+y/2) (t := u/2) ⟨by linarith, by linarith⟩
    (by rwa [abs_of_nonneg ht'])).1
  have h₂ := (h (σ := 1/4-y/2) (t := -(u/2)) ⟨by linarith, by linarith⟩
    (by rwa [abs_neg, abs_of_nonneg ht'])).2
  rw [← e₁, abs_of_nonneg ht'] at h₁
  rw [← e₂, abs_neg, abs_of_nonneg ht'] at h₂
  have hE : 0 < Real.exp (-(Real.pi / 2) * (u/2)) := Real.exp_pos _
  have hΓ : 0 < ‖Complex.Gamma (1/4-Complex.I*z/2)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [e₂]
    simp
    linarith
  have hp : (u/2)^(1/4-y/2-1/2:ℝ) ≤ (u/2)^(1/4+y/2-1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hratio : c/C ≤
      ‖Complex.Gamma (1/4+Complex.I*z/2)‖ / ‖Complex.Gamma (1/4-Complex.I*z/2)‖ := by
    apply (le_div_iff₀ hΓ).2
    calc
      _ ≤ (c/C) * (C * Real.exp (-(Real.pi/2)*(u/2)) * (u/2)^(1/4-y/2-1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = c * Real.exp (-(Real.pi/2)*(u/2)) * (u/2)^(1/4-y/2-1/2:ℝ) := by
        field_simp
      _ ≤ c * Real.exp (-(Real.pi/2)*(u/2)) * (u/2)^(1/4+y/2-1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := h₁
  have hpi : Real.pi⁻¹ ≤ Real.pi^(z.im/2) := by
    rw [← Real.rpow_neg_one, hyz]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  rw [div_eq_mul_inv, SM23.norm_exp_I_th G hG z hz]
  exact mul_le_mul (Real.sqrt_le_sqrt hratio) hpi (by positivity) (by positivity)

theorem pow16_atLeast (B : ℝ) : ∀ᶠ q : ℝ in atTop, 1 ≤ q ∧ B ≤ q ^ 16 := by
  filter_upwards [eventually_ge_atTop (max 1 B)] with q hq
  have hq₁ : 1 ≤ q := (le_max_left _ _).trans hq
  refine ⟨hq₁, ((le_max_right _ _).trans hq).trans ?_⟩
  calc q = q ^ (1:ℕ) := (pow_one _).symm
    _ ≤ q ^ (16:ℕ) := pow_le_pow_right₀ hq₁ (by norm_num)

theorem gamma_bounds : ∀ᶠ q : ℝ in atTop, ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    ∀ u : ℝ, 2*q^16 ≤ Real.log u → Real.log u ≤ 2*q^16+5 → 2 ≤ u →
    (q^16 * 3 / 4 ≤ (deriv (SM23.th G) (u : ℂ)).re ∧
     (deriv (SM23.th G) (u : ℂ)).re ≤ q^16 * 5 / 4) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1/10000 →
        Real.exp (-(q^16 / 1000)) ≤ ‖Complex.exp (Complex.I * SM23.th G ((u:ℂ) - (y:ℂ)*Complex.I))‖ := by
  obtain ⟨C, hC, hD⟩ := digamma_error
  obtain ⟨b, hb, hphase⟩ := phase_lower
  filter_upwards [pow16_atLeast (4*(C + |Real.log 2| + |Real.log Real.pi| + 5)),
    pow16_atLeast (-1000*Real.log b)] with q hq hq'
  intro G hG u hu hu' hu₂
  refine ⟨?_, ?_⟩
  · have ht : 1 ≤ u/2 := by linarith
    have ht' : (0:ℝ) ≤ u/2 := by linarith
    have h₁ := hD (u/2) (by rwa [abs_of_nonneg ht'])
    have h₂ := hD (-(u/2)) (by rwa [abs_neg, abs_of_nonneg ht'])
    rw [abs_of_nonneg ht', Real.log_div (by linarith) (by norm_num)] at h₁
    rw [abs_neg, abs_of_nonneg ht', Real.log_div (by linarith) (by norm_num)] at h₂
    have e₁ : (1/4+Complex.I*(u:ℂ)/2) = (1/4:ℂ)+((u/2:ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    have e₂ : (1/4-Complex.I*(u:ℂ)/2) = (1/4:ℂ)+((-(u/2):ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [deriv_theta G hG u, e₁, e₂]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.ofReal_re]
    obtain ⟨h₁a, h₁b⟩ := abs_le.mp h₁
    obtain ⟨h₂a, h₂b⟩ := abs_le.mp h₂
    have hπ : -|Real.log Real.pi| ≤ Real.log Real.pi := neg_abs_le _
    have h₂' : -|Real.log 2| ≤ Real.log 2 := neg_abs_le _
    constructor <;> linarith [hq.2, le_abs_self (Real.log Real.pi), le_abs_self (Real.log 2)]
  · intro y hy hy'
    calc
      _ ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr (by linarith [hq'.2])
      _ = b := Real.exp_log hb
      _ ≤ _ := hphase G hG u y hu₂ hy hy'

open AnalyticNumberTheory.RiemannZeta in
/-- Real-axis identity used in SM23 (`p4ax_Zf`, Wu Yichao). -/
private theorem Zf_ofReal (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (u : ℝ) :
    SM23.Zf G (u:ℂ) = (hardyZ u:ℂ) := by
  rw [hardyZ_eq_gammaUnit_mul_zeta, ← SM23.exp_I_th_ofReal G hG u]
  simp only [SM23.Zf, mul_comm]

private theorem reflectOn (F : ℂ → ℂ)
    (hA : ∀ z : ℂ, 0 < z.re → |z.im| < 1/2 → AnalyticAt ℂ F z)
    (hreal : ∀ a : ℝ, F (a:ℂ) = (starRingEnd ℂ) (F (a:ℂ)))
    (u y : ℝ) (hu : 2 ≤ u) (hy : 0 ≤ y) (hy' : y ≤ 1/10000) :
    ‖F ((u:ℂ)+(y:ℂ)*Complex.I)‖ = ‖F ((u:ℂ)-(y:ℂ)*Complex.I)‖ := by
  let Fc : ℂ → ℂ := fun z => (starRingEnd ℂ) (F ((starRingEnd ℂ) z))
  let S := Metric.ball (u:ℂ) (1/4)
  have hs : ∀ z ∈ S, 0 < z.re ∧ |z.im| < 1/2 := by
    intro z hz
    have hnorm : ‖z-(u:ℂ)‖ < 1/4 := by simpa [S, Metric.mem_ball, dist_eq_norm] using hz
    have hre := Complex.abs_re_le_norm (z-(u:ℂ))
    have him := Complex.abs_im_le_norm (z-(u:ℂ))
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre him
    exact ⟨by linarith [neg_abs_le (z.re-u)], (him.trans_lt hnorm).trans (by norm_num)⟩
  have hF : AnalyticOnNhd ℂ F S :=
    fun z hz => hA z (hs z hz).1 (hs z hz).2
  have hFc : AnalyticOnNhd ℂ Fc S := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    intro z hz
    have hd := (hA ((starRingEnd ℂ) z) (by simpa using (hs z hz).1)
      (by simpa using (hs z hz).2)).differentiableAt.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableAt.differentiableWithinAt
  have hreal' (a : ℝ) : F (a:ℂ) = Fc (a:ℂ) := by simpa [Fc] using hreal a
  have hf : ∃ᶠ z in 𝓝[≠] (u:ℂ), F z = Fc z := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro s hs' hs
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hs (u:ℂ) hs'
    refine ⟨((u+ε/2:ℝ):ℂ), hεs ?_, hreal' _, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        show u + ε/2 - u = ε/2 by ring, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · suffices hne : (((u+ε/2:ℝ):ℂ)) ≠ (u:ℂ) by simpa using hne
      exact fun he => (by linarith [Complex.ofReal_injective he] : False)
  have hcenter : (u:ℂ) ∈ S := Metric.mem_ball_self (by norm_num)
  have hz : (u:ℂ)+(y:ℂ)*Complex.I ∈ S := by
    rw [show S = Metric.ball (u:ℂ) (1/4) from rfl, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    linarith
  have hc := hF.eqOn_of_preconnected_of_frequently_eq hFc
    (convex_ball (u:ℂ) (1/4)).isPreconnected hcenter hf hz
  have he : (starRingEnd ℂ) ((u:ℂ)+(y:ℂ)*Complex.I) = ((u:ℂ)-(y:ℂ)*Complex.I) := by
    simp [sub_eq_add_neg]
  simpa [Fc, he] using congrArg norm hc

theorem reflect (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (u y : ℝ)
    (hu : 2 ≤ u) (hy : 0 ≤ y) (hy' : y ≤ 1/10000) :
    ‖SM23.Zf G ((u:ℂ)+(y:ℂ)*Complex.I)‖ = ‖SM23.Zf G ((u:ℂ)-(y:ℂ)*Complex.I)‖ := by
  apply reflectOn _ (SM23.analyticAt_Zf G hG) _ u y hu hy hy'
  intro a
  rw [Zf_ofReal G hG a]
  simp

end Mesh24
