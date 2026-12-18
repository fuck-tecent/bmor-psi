import Conjectures.Cuts.Refute20a9f61063251284452456cd.ResMass
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetScale

open Filter Set Real Shift18
noncomputable section
namespace Shift20.Lock
private theorem tune_V {G : ℂ → ℂ} {C δ : ℝ}
    (hD : ∀ z : ℂ, 10 ≤ z.re → |z.im| ≤ 1/4 →
      ‖deriv (SM23.th G) z - ((Real.log (z.re/(2*π))/2:ℝ):ℂ)‖ ≤ C/z.re)
    (hδ : 0 < δ) {K : ℕ} (hk : 10 ≤ (K:ℝ)) (hk' : (C+1)/δ ≤ (K:ℝ))
    (hC : 0 < C) {c : ℝ} (hc : base K ≤ c) (hc' : c ≤ base K + a*K) :
    |V G c - Real.log K| ≤ δ := by
  have hkp : 0 < (K:ℝ) := by linarith
  have hcK : (K:ℝ) ≤ c := by unfold base at hc; nlinarith [Real.pi_gt_three]
  have hc0 : 0 < c := by linarith
  have h := hD (c:ℂ) (by simp; linarith) (by norm_num)
  have h₁ := (Complex.abs_re_le_norm _).trans h
  simp only [Complex.sub_re, Complex.ofReal_re] at h₁
  have hr : C / c ≤ C / K := div_le_div_of_nonneg_left hC.le hkp hcK
  have hp : 0 < 2*π := by positivity
  have hB : 0 < base K := by unfold base; positivity
  have he : Real.log (c/(2*π)) - 2*Real.log K = Real.log (c/base K) := by
    unfold base
    rw [show c/(2*π*(K:ℝ)^2) = (c/(2*π))/(K:ℝ)^2 by ring,
      Real.log_div (div_pos hc0 hp).ne' (pow_pos hkp 2).ne',Real.log_pow]
    norm_num
  have h₂ : 0 ≤ Real.log (c/base K) := Real.log_nonneg ((one_le_div hB).mpr hc)
  have h₃ : Real.log (c/base K) ≤ 1/(K:ℝ) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hc0 hB)).trans ?_
    rw [div_sub_one hB.ne']
    apply (div_le_div_iff₀ hB hkp).mpr
    have ha : a ≤ 2*π := by linarith [a_bounds.2, Real.pi_gt_three]
    have h₄ : c - base K ≤ 2*π*K :=
      (sub_le_iff_le_add'.mpr hc').trans (mul_le_mul_of_nonneg_right ha hkp.le)
    unfold base at *
    linarith only [mul_le_mul_of_nonneg_right h₄ hkp.le]
  have h₄ : C/(K:ℝ) + 1/(K:ℝ) ≤ δ := by
    rw [← add_div,div_le_iff₀ hkp]
    linarith [(div_le_iff₀ hδ).mp hk']
  unfold V
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [one_div_pos.mpr hkp]

private theorem low_b {K : ℕ} (hk : 0 < (K:ℝ)) {y : ℝ}
    (h₁ : -(624/100:ℝ)*K ≤ y) (h₂ : y ≤ -(615/100:ℝ)*K) :
    |2*b (-y) - log K| ≤ 1/2 := by
  have hp : 0 < -y := by linarith
  have hv : 0 < 2*π := by positivity
  let w := (-y)/(2*π)
  have hw : 0 < w := div_pos hp hv
  have hw₁ : (K:ℝ) ≤ (3/2)*w := by
    unfold w
    rw [← mul_div_assoc,le_div_iff₀ hv]
    nlinarith [Real.pi_lt_four]
  have hw₂ : w ≤ (3/2)*(K:ℝ) := by
    unfold w
    rw [div_le_iff₀ hv]
    nlinarith [Real.pi_gt_three]
  have hu {x z : ℝ} (hx : 0<x) (hz : 0<z) (h : x ≤ 3/2*z) :
      log x - log z ≤ 1/2 := by
    rw [← Real.log_div hx.ne' hz.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hx hz), (div_le_iff₀ hz).mpr h]
  change |2 * (log w / 2) - log K| ≤ 1/2
  rw [abs_le]
  constructor <;> linarith [hu hw hk hw₂, hu hk hw hw₁]

theorem small_phase (K : ℕ) (hk : 200 ≤ log K) (σ : ℝ) (hσ : σ ∈ seg) :
    |σ/log K| ≤ 1/20 := by
  rw [abs_div,abs_of_nonneg hσ.1,abs_of_pos (by linarith : 0 < log K),
    div_le_iff₀ (by linarith : 0 < log K)]
  linarith [show σ ≤ 2*π from hσ.2, Real.pi_lt_four]

theorem resonant_window (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ, base K+(49/10)*(K:ℝ) ≤ c →
      c ≤ base K+(247/50)*(K:ℝ) → -(624/100:ℝ)*K ≤ y → y ≤ -(615/100:ℝ)*K →
      1 ≤ innerMass K y → 1000*outerMass K y ≤ innerMass K y →
      ∀ σ ∈ seg,
      0 < M (rho K) (y-σ/log K) ∧ 9*M (rho K) (y-σ/log K) ≤
        10*‖raw K (y-σ/log K) (V G c - l G K/4)‖ := by
  obtain ⟨C,hC,hD⟩ := theta_deriv hG
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [phase_approx_window G hG (1/1000) (by norm_num),
    zeta_approx_window (1/1000) (by norm_num), hcast.eventually_ge_atTop 10,
    hcast.eventually_ge_atTop ((C+1)/(1/10)),
    (tendsto_log_atTop.comp hcast).eventually_ge_atTop 200] with K hθ hz hk hc hlog
  change 10 ≤ (K:ℝ) at hk
  change 200 ≤ log K at hlog
  intro c y hc₁ hc₂ hy₁ hy₂ h₁ h₂ σ hσ
  have ha : 5*(K:ℝ) ≤ a*K := mul_le_mul_of_nonneg_right a_bounds.1 (by positivity)
  have hv := tune_V hD (by norm_num : (0:ℝ)<1/10) hk hc hC (c:=c)
    (by linarith) (by linarith)
  have hvm := tune_V hD (by norm_num : (0:ℝ)<1/10) hk hc hC (c:=base K+a*K/2)
    (by linarith) (by linarith)
  let v := V G c - l G K/4
  have hfreq : |2*v-2*b (-y)| ≤ 2 := by
    have hb := low_b (K:=K) (by linarith) hy₁ hy₂
    have he : l G K = 2*V G (base K+a*K/2) + 11/5 := rfl
    unfold v
    rw [abs_le] at hv hvm hb ⊢
    constructor <;> linarith
  have hd := small_phase K hlog σ hσ
  refine mass K y _ v (2*v*y-2*(SM23.th G y).re) hd h₁ h₂ ?_
  intro h hh
  have hh' : |h| ≤ 7 := hh.trans (by norm_num)
  exact core G hG (by linarith [(abs_le.mp hh).2]) hd hh hfreq
    (hz y hy₁ hy₂ h hh') (hθ y hy₁ hy₂ h hh')

end Shift20.Lock
