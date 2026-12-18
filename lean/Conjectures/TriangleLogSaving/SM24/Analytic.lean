import Conjectures.TriangleLogSaving.SM24.Gamma

open Complex Filter Set

namespace Mesh24

/-- Window endpoints from the defining floor, as in SM23 (`p5x_geom`, Wu Yichao). -/
private theorem floor_window {K : ℕ} {t : ℝ} (ht : 0 < t)
    (hwin : ∀ u ∈ Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) :
    2*Real.pi*(K:ℝ)^2 ≤ t ∧ t + 2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 := by
  have hs := Real.sqrt_nonneg t
  have h₁ := hwin t ⟨le_rfl, by linarith⟩
  have h₂ := hwin (t+2*Real.sqrt t) ⟨by linarith, le_rfl⟩
  constructor
  · have h := Nat.floor_le (Real.sqrt_nonneg (t/(2*Real.pi)))
    rw [h₁] at h
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg K) h 2
    rw [Real.sq_sqrt (by positivity)] at h'
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  · have h := Nat.lt_floor_add_one (Real.sqrt ((t+2*Real.sqrt t)/(2*Real.pi)))
    rw [h₂, Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)] at h
    linarith

theorem strip_transfer : ∀ᶠ q : ℝ in atTop, ∀ (K : ℕ) (t : ℝ) (G : ℂ → ℂ),
    Real.log K = q^16 → 1000 ≤ K → 0 < t →
    (∀ u ∈ Set.Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    SM23.IsLogGamma G → ∀ z : ℂ, t+1 ≤ z.re → z.re ≤ t+2*Real.sqrt t - 1 →
    |z.im| ≤ 1/10000 → AnalyticAt ℂ (SM23.Zf G) z ∧ AnalyticAt ℂ (SM23.Yf G K) z ∧
     ‖SM23.Zf G z‖ ≤ Real.exp (5*q^16) ∧
     ‖SM23.Yf G K z - SM23.Zf G z‖ ≤ Real.exp (-(1.48*q^16)) := by
  obtain ⟨A, hA, hap⟩ := SM23.apriori
  obtain ⟨C, hC, hre⟩ := SM23.real_axis
  filter_upwards [pow16_atLeast (Real.log (2*A)), pow16_atLeast (100*Real.log C)] with q hq hq'
  intro K t G hlog hK ht hw hG z hzlow hzhigh hz
  let B := q^16
  have hB : 0 ≤ B := by positivity
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hKp : 0 < (K:ℝ) := by linarith
  obtain ⟨htlo, hthi⟩ := floor_window ht hw
  have hπ := Real.pi_gt_three
  have hKsq : (1000:ℝ)^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hKr 2
  have hlarge : 6000000 ≤ t := by
    linarith [mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ 2*Real.pi by linarith) (sq_nonneg (K:ℝ))]
  have hsq : (K:ℝ)^2 ≤ t := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*Real.pi by linarith)
      (sq_nonneg (K:ℝ))
    rw [one_mul] at h
    exact h.trans htlo
  have htlog : 2*B ≤ Real.log t := by
    have h := Real.log_le_log (by positivity : 0 < (K:ℝ)^2) hsq
    rw [Real.log_pow, hlog] at h
    norm_num at h
    exact h
  let F : ℂ → ℂ := fun w => SM23.Yf G K w - SM23.Zf G w
  have hdom (w : ℂ) (hwre : |w.re - z.re| < 2) (hwim : |w.im| < 1/3) :
      w ∈ SM23.Dom K ∧ 0 < w.re := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hwre
    exact ⟨⟨by linarith, by linarith, hwim⟩, by linarith⟩
  have hzdom := hdom z (by simp) (by linarith)
  have hZa := SM23.analyticAt_Zf G hG z hzdom.2 (by linarith)
  have hYa := SM23.analyticAt_Yf G hG K hK z hzdom.1
  have hfd : DifferentiableOn ℂ F {w : ℂ | |w.re - z.re| < 2 ∧ |w.im| < 1/3} := by
    intro w hw
    obtain ⟨hd, hp⟩ := hdom w hw.1 hw.2
    exact ((SM23.analyticAt_Yf G hG K hK w hd).differentiableAt.sub
      (SM23.analyticAt_Zf G hG w hp (hw.2.trans (by norm_num))).differentiableAt).differentiableWithinAt
  have hKexp : (K:ℝ)^4 = Real.exp (4*B) := by
    calc
      _ = (Real.exp (Real.log K))^4 := by rw [Real.exp_log hKp]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num [B, hlog]
  have hAK : 2*A*(K:ℝ)^4 ≤ Real.exp (5*B) := by
    rw [hKexp, ← Real.exp_log (by positivity : 0 < 2*A), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [B]
    linarith [hq.2]
  have hbox (w : ℂ) (h₁ : |w.re - z.re| ≤ 1) (h₂ : |w.im| ≤ 1/4) :
      ‖F w‖ ≤ Real.exp (5*B) := by
    obtain ⟨hza, hya⟩ := hap K hK G hG w (hdom w (by linarith) (by linarith)).1
    exact (norm_sub_le _ _).trans ((show ‖SM23.Yf G K w‖ + ‖SM23.Zf G w‖
      ≤ 2*A*(K:ℝ)^4 by linarith).trans hAK)
  have hreal (u : ℝ) (h₁ : |u - z.re| ≤ 1) :
      ‖F (u:ℂ)‖ ≤ Real.exp (-(1.49*B)) := by
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp h₁
    have hu : t ≤ u := by linarith
    have hup : 0 < u := ht.trans_le hu
    have hul := htlog.trans (Real.log_le_log ht hu)
    have huf := hw u ⟨hu, by linarith⟩
    have hr := hre G hG u (by linarith [Real.pi_lt_d2]) K huf
    have hpow : C * u^(-(3/4:ℝ)) ≤ Real.exp (-(1.49*B)) := by
      rw [Real.rpow_def_of_pos hup, ← Real.exp_log hC, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [B] at *
      linarith [hq'.2]
    exact (by simpa [F, norm_sub_rev] using hr : ‖F (u:ℂ)‖ ≤ C*u^(-(3/4:ℝ))).trans hpow
  have hεM : Real.exp (-(1.49*B)) ≤ Real.exp (5*B) := Real.exp_le_exp.mpr (by linarith)
  have hmain := SM23.strip_bound F z.re (Real.exp (-(1.49*B))) (Real.exp (5*B))
    (Real.exp_pos _) hεM hfd hbox hreal z.im (by linarith)
  rw [Complex.re_add_im, ← Real.exp_sub, Real.log_exp, ← Real.exp_add] at hmain
  have hexp : -(1.49*B) + 5 * |z.im| *(5*B - -(1.49*B)) ≤ -(1.48*B) := by
    nlinarith only [hB, mul_le_mul_of_nonneg_right hz hB]
  have hZ := (hap K hK G hG z hzdom.1).1
  have hZa' : A*(K:ℝ)^4 ≤ 2*A*(K:ℝ)^4 := by
    linarith [mul_nonneg hA.le (pow_nonneg hKp.le 4)]
  exact ⟨hZa, hYa, hZ.trans (hZa'.trans hAK),
    hmain.trans (Real.exp_le_exp.mpr hexp)⟩

end Mesh24
