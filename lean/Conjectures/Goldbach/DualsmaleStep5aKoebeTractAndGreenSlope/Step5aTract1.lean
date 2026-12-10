import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5aZeroExclusion

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Interval Classical

lemma eqOn_poly_lift_of_eq {P : ℂ[X]} {A_d : ℂ} (hA : ‖A_d‖ = 1)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    {g₁ g₂ : ℂ → ℂ} (hg₁ : DifferentiableOn ℂ g₁ W) (hg₂ : DifferentiableOn ℂ g₂ W)
    (hP₁ : ∀ s ∈ W, P.eval (g₁ s) = A_d * (1 - Complex.exp (-s)))
    (hP₂ : ∀ s ∈ W, P.eval (g₂ s) = A_d * (1 - Complex.exp (-s)))
    {s₀ : ℂ} (hs₀ : s₀ ∈ W) (heq₀ : g₁ s₀ = g₂ s₀) :
    Set.EqOn g₁ g₂ W := by
  have hA_ne : A_d ≠ 0 := fun h => by rw [h, norm_zero] at hA; norm_num at hA
  have hP'_ne : P.derivative.eval (g₁ s₀) ≠ 0 := by
    intro h0
    have hg1_at := (hg₁.differentiableAt (hW_open.mem_nhds hs₀)).hasDerivAt
    have hcomp := (P.hasDerivAt (g₁ s₀)).comp s₀ hg1_at
    have hΦ_d : HasDerivAt (fun s : ℂ => A_d * (1 - Complex.exp (-s))) (A_d * Complex.exp (-s₀)) s₀ := by
      refine (((hasDerivAt_neg s₀).cexp).const_sub (1 : ℂ) |>.const_mul A_d).congr_deriv ?_
      ring
    have hev : (fun s => P.eval (g₁ s)) =ᶠ[𝓝 s₀] (fun s => A_d * (1 - Complex.exp (-s))) :=
      Filter.eventually_of_mem (hW_open.mem_nhds hs₀) hP₁
    have heq_d := (hcomp.congr_of_eventuallyEq hev.symm).unique hΦ_d
    rw [h0, zero_mul] at heq_d
    exact mul_ne_zero hA_ne (Complex.exp_ne_zero (-s₀)) heq_d.symm
  have hleft := (P.hasStrictDerivAt (g₁ s₀)).eventually_left_inverse hP'_ne
  obtain ⟨δ₁, hδ₁, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
  have hc₁ := (hg₁.continuousOn.continuousAt (hW_open.mem_nhds hs₀)).tendsto
  have hc₂ := (hg₂.continuousOn.continuousAt (hW_open.mem_nhds hs₀)).tendsto
  have hev_eq : g₁ =ᶠ[𝓝 s₀] g₂ := by
    filter_upwards [hW_open.mem_nhds hs₀,
      hc₁.eventually (Metric.ball_mem_nhds (g₁ s₀) hδ₁),
      hc₂.eventually (by rw [← heq₀]; exact Metric.ball_mem_nhds (g₁ s₀) hδ₁)] with s hsW hb₁ hb₂
    have e₁ := hball_inv (g₁ s) hb₁
    have e₂ := hball_inv (g₂ s) hb₂
    rw [← e₁, ← e₂, hP₁ s hsW, hP₂ s hsW]
  exact (hg₁.analyticOnNhd hW_open).eqOn_of_preconnected_of_eventuallyEq
    (hg₂.analyticOnNhd hW_open) hW_conn hs₀ hev_eq

lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  rw [Real.exp_neg]
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ :=
    inv_anti₀ (by linarith only [hu0]) h1
  have h3 : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by linarith only [hu0])]
    nlinarith only [hu0, hu1]
  linarith only [h2, h3]

lemma koebe_step_shift_bounds
    {P : ℂ[X]} {w₀ w₁ : ℂ} {r : ℝ} (hr : 0 < r)
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball w₀ r))
    (hψ_inj : InjOn ψ (Metric.ball w₀ r))
    (hψ_inv : ∀ w ∈ Metric.ball w₀ r, P.eval (ψ w) = w)
    (hw₁ : ‖w₁ - w₀‖ ≤ r / 4) :
    ‖ψ w₁ - ψ w₀‖ ≤ r / ‖P.derivative.eval (ψ w₀)‖ ∧
    (1 / 16 : ℝ) * ‖P.derivative.eval (ψ w₀)‖ ≤ ‖P.derivative.eval (ψ w₁)‖ ∧
    ‖P.derivative.eval (ψ w₁)‖ ≤ 16 * ‖P.derivative.eval (ψ w₀)‖ := by
  have hw₀_B : w₀ ∈ Metric.ball w₀ r := mem_ball_self hr
  have hw₁_B : w₁ ∈ Metric.ball w₀ r := by
    rw [mem_ball, dist_eq_norm]; linarith only [hw₁, hr]
  have hd_chain : ∀ w ∈ Metric.ball w₀ r, P.derivative.eval (ψ w) * deriv ψ w = 1 := fun w hw => by
    have h1 := (P.hasDerivAt (ψ w)).comp w ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
    have h2 : HasDerivAt (fun u => P.eval (ψ u)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hψ_inv)
    simpa [Function.comp_def] using h1.unique h2
  have hdψ0_ne : deriv ψ w₀ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ_diff hψ_inj w₀ hw₀_B
  have hP'0_pos : 0 < ‖P.derivative.eval (ψ w₀)‖ := by
    have h1 := congrArg norm (hd_chain w₀ hw₀_B); rw [norm_mul, norm_one] at h1
    by_contra hle; push Not at hle
    have h0 : ‖P.derivative.eval (ψ w₀)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at h1; norm_num at h1
  have hdψ0_norm : ‖deriv ψ w₀‖ = 1 / ‖P.derivative.eval (ψ w₀)‖ := by
    have h1 := congrArg norm (hd_chain w₀ hw₀_B); rw [norm_mul, norm_one] at h1
    exact eq_one_div_of_mul_eq_one_right h1
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let g : ℂ → ℂ := fun ξ => (ψ (w₀ + (r : ℂ) * ξ) - ψ w₀) / ((r : ℂ) * deriv ψ w₀)
  have hmaps : MapsTo (fun ξ : ℂ => w₀ + (r : ℂ) * ξ) (Metric.ball 0 1) (Metric.ball w₀ r) := fun ξ hξ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have := mem_ball_zero_iff.mp hξ; nlinarith only [this, hr]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((hψ_diff.comp ((differentiableOn_const w₀).add ((differentiableOn_const (r : ℂ)).mul differentiableOn_id)) hmaps).sub
      (differentiableOn_const _)).div_const _
  have hg_inj : InjOn g (Metric.ball 0 1) := fun ξ₁ hξ₁ ξ₂ hξ₂ heq => by
    have h1 := sub_left_inj.mp ((div_left_inj₀ (mul_ne_zero hr_ne hdψ0_ne)).mp heq)
    exact mul_left_cancel₀ hr_ne (add_left_cancel (hψ_inj (hmaps hξ₁) (hmaps hξ₂) h1))
  have hg0 : g 0 = 0 := by simp [g]
  have hdg0 : deriv g 0 = 1 := by
    have hlin : HasDerivAt (fun ξ : ℂ => w₀ + (r : ℂ) * ξ) (r : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add w₀
    have hψd : HasDerivAt ψ (deriv ψ (w₀ + (r : ℂ) * 0)) (w₀ + (r : ℂ) * 0) := by
      simpa using (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw₀_B)).hasDerivAt
    have hcomp : HasDerivAt g (deriv ψ (w₀ + (r : ℂ) * 0) * (r : ℂ) / ((r : ℂ) * deriv ψ w₀)) 0 := by
      simpa only [g, Function.comp_def] using ((hψd.comp (0 : ℂ) hlin).sub_const (ψ w₀)).div_const ((r : ℂ) * deriv ψ w₀)
    simp only [mul_zero, add_zero] at hcomp
    rw [hcomp.deriv, mul_comm, div_self (mul_ne_zero hr_ne hdψ0_ne)]
  set ξ₁ : ℂ := (w₁ - w₀) / (r : ℂ)
  have hξ₁_le : ‖ξ₁‖ ≤ 1 / 4 := by
    dsimp [ξ₁]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_le_iff₀ hr).mpr (by linarith only [hw₁])
  have hξ₁_B : ξ₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith only [hξ₁_le]
  have hw₁_eq : w₀ + (r : ℂ) * ξ₁ = w₁ := by
    dsimp [ξ₁]; rw [mul_div_cancel₀ _ hr_ne, add_sub_cancel]
  have hgr := (koebe_growth hg_diff hg_inj hg0 hdg0 hξ₁_B).2
  have hdist := koebe_distortion hg_diff hg_inj hg0 hdg0 hξ₁_B
  have hdg_ξ : deriv g ξ₁ = deriv ψ w₁ / deriv ψ w₀ := by
    have hlin : HasDerivAt (fun ξ : ℂ => w₀ + (r : ℂ) * ξ) (r : ℂ) ξ₁ := by
      simpa using ((hasDerivAt_id ξ₁).const_mul (r : ℂ)).const_add w₀
    have hψd : HasDerivAt ψ (deriv ψ (w₀ + (r : ℂ) * ξ₁)) (w₀ + (r : ℂ) * ξ₁) := by
      rw [hw₁_eq]; exact (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw₁_B)).hasDerivAt
    have hcomp : HasDerivAt g (deriv ψ (w₀ + (r : ℂ) * ξ₁) * (r : ℂ) / ((r : ℂ) * deriv ψ w₀)) ξ₁ := by
      simpa only [g, Function.comp_def] using ((hψd.comp ξ₁ hlin).sub_const (ψ w₀)).div_const ((r : ℂ) * deriv ψ w₀)
    rw [hcomp.deriv, hw₁_eq]
    field_simp [hr_ne, hdψ0_ne]
  have hdψ1_norm : ‖deriv ψ w₁‖ = 1 / ‖P.derivative.eval (ψ w₁)‖ := by
    have h1 := congrArg norm (hd_chain w₁ hw₁_B); rw [norm_mul, norm_one] at h1
    exact eq_one_div_of_mul_eq_one_right h1
  have hP'1_pos : 0 < ‖P.derivative.eval (ψ w₁)‖ := by
    have h1 := congrArg norm (hd_chain w₁ hw₁_B); rw [norm_mul, norm_one] at h1
    by_contra hle; push Not at hle
    have h0 : ‖P.derivative.eval (ψ w₁)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at h1; norm_num at h1
  have hdg_norm : ‖deriv g ξ₁‖ = ‖P.derivative.eval (ψ w₀)‖ / ‖P.derivative.eval (ψ w₁)‖ := by
    rw [hdg_ξ, norm_div, hdψ1_norm, hdψ0_norm]; field_simp [hP'0_pos.ne', hP'1_pos.ne']
  rw [hdg_norm] at hdist
  refine ⟨?_, ?_, ?_⟩
  · dsimp [g] at hgr; rw [hw₁_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      hdψ0_norm, div_le_iff₀ (mul_pos hr (div_pos one_pos hP'0_pos))] at hgr
    have h1 : ‖ξ₁‖ / (1 - ‖ξ₁‖) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (by linarith only [hξ₁_le]))]
      have hp : (3 / 4 : ℝ) ^ 2 ≤ (1 - ‖ξ₁‖) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hξ₁_le]) 2
      nlinarith only [hp, hξ₁_le, norm_nonneg ξ₁]
    have h2 : (‖ξ₁‖ / (1 - ‖ξ₁‖) ^ 2) * (r * (1 / ‖P.derivative.eval (ψ w₀)‖)) ≤
        1 * (r * (1 / ‖P.derivative.eval (ψ w₀)‖)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 1 * (r * (1 / ‖P.derivative.eval (ψ w₀)‖)) = r / ‖P.derivative.eval (ψ w₀)‖ := by ring
    rw [h3] at h2
    exact hgr.trans h2
  · have hhi : (1 + ‖ξ₁‖) / (1 - ‖ξ₁‖) ^ 3 ≤ 16 := by
      rw [div_le_iff₀ (pow_pos (by linarith only [hξ₁_le]) 3)]
      have hp : (3 / 4 : ℝ) ^ 3 ≤ (1 - ‖ξ₁‖) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hξ₁_le]) 3
      nlinarith only [hp, hξ₁_le]
    have h1 : ‖P.derivative.eval (ψ w₀)‖ / ‖P.derivative.eval (ψ w₁)‖ ≤ 16 := hdist.2.trans hhi
    have h2 := (div_le_iff₀ hP'1_pos).mp h1
    linarith only [h2]
  · have hlo : (1 / 16 : ℝ) ≤ (1 - ‖ξ₁‖) / (1 + ‖ξ₁‖) ^ 3 := by
      rw [le_div_iff₀ (pow_pos (by linarith [norm_nonneg ξ₁]) 3)]
      have hp : (1 + ‖ξ₁‖) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hξ₁_le]) 3
      nlinarith only [hp, hξ₁_le]
    have h1 : (1 / 16 : ℝ) ≤ ‖P.derivative.eval (ψ w₀)‖ / ‖P.derivative.eval (ψ w₁)‖ := hlo.trans hdist.1
    have h2 := (le_div_iff₀ hP'1_pos).mp h1
    linarith only [h2]

set_option maxHeartbeats 2400000 in
theorem exists_koebe_tract_on_tangent_disc
    {d : ℕ} {P : ℂ[X]} (hP : IsNormalized d P)
    (hweak_crit : ∀ z : ℂ, P.derivative.eval z = 0 → ‖P.eval z‖ ≤ ‖z‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch P f_c 1)
    (hfc_sing : IsFirstSingularTarget P f_c 1 A_d c₁)
    {L : ℝ} (hL : 100 ≤ L)
    (hd_big : Real.exp ((10 : ℝ) ^ 8 * L ^ 2) ≤ (d : ℝ)) :
    let D : Set ℂ := Metric.ball (L : ℂ) L ∪ Metric.ball (0 : ℂ) (7 / 16)
    ∃ Ψ : ℂ → ℂ,
      Ψ 0 = 0 ∧
      DifferentiableOn ℂ Ψ D ∧
      (∀ s ∈ D, P.eval (Ψ s) = A_d * (1 - Complex.exp (-s))) ∧
      (∀ t : ℝ, 0 < t → t < 2 * L → Ψ (t : ℂ) = f_c (((1 - Real.exp (-t) : ℝ) : ℂ) * A_d)) ∧
      (∀ s ∈ Metric.ball (L : ℂ) L, ‖Ψ s‖ < (d : ℝ) / 2) := by
  intro D
  have hL_pos : 0 < L := by linarith only [hL]
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hfc_inj : InjOn f_c (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [← hfc_inv.2.2.2.1 u₁ hu₁, ← hfc_inv.2.2.2.1 u₂ hu₂, heq]
  have hdf_c0 : deriv f_c 0 = 1 := by
    have h1 := (P.hasDerivAt (f_c 0)).comp (0 : ℂ)
      ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
    have h2 : HasDerivAt (fun w => P.eval (f_c w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hfc_inv.2.2.2.1)
    simpa [Function.comp_def, hfc_inv.2.2.1, hP.2.2] using h1.unique h2
  let Φ : ℂ → ℂ := fun s => A_d * (1 - Complex.exp (-s))
  have hΦ_diff : Differentiable ℂ Φ :=
    (differentiable_const A_d).mul ((differentiable_const 1).sub (Complex.differentiable_exp.comp differentiable_neg))
  have hΦ_real : ∀ t : ℝ, Φ (t : ℂ) = ((1 - Real.exp (-t) : ℝ) : ℂ) * A_d := fun t => by
    dsimp [Φ]; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
  have hΦ_U0 : MapsTo Φ (Metric.ball (0 : ℂ) (7 / 16)) (Metric.ball (0 : ℂ) (7 / 8)) := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢
    dsimp [Φ]; rw [norm_mul, hA, one_mul, norm_sub_rev]
    have h1 := Complex.norm_exp_sub_one_le (x := -s) (by rw [norm_neg]; linarith only [hs])
    rw [norm_neg] at h1
    linarith only [h1, hs]
  set δ_step : ℝ := 1 / (2048 * L)
  have hδs_pos : 0 < δ_step := by dsimp [δ_step]; positivity
  set K_p : ℝ := (10 : ℝ) ^ 5 * L ^ 2
  have hKp_ge10 : 10 ≤ K_p := by
    dsimp [K_p]; nlinarith only [hL]
  have hd_min_Kp : ∀ {r_σ t_lo : ℝ},
      Real.exp (-K_p) ≤ r_σ → r_σ ≤ 1 → 0 < t_lo → t_lo ≤ 1 →
      prop43MinDeg r_σ r_σ (Real.exp K_p) t_lo 1 (Real.exp (-K_p)) (Real.exp K_p) ≤ (d : ℝ) := by
    intro r_σ t_lo hr_lo hr_hi ht_lo ht_lo1
    refine (prop43MinDeg_le_exp hKp_ge10 hr_lo hr_hi hr_lo hr_hi
      (Real.exp_pos _).le le_rfl ht_lo ht_lo1 le_rfl (Real.one_le_exp (by linarith only [hKp_ge10]))
      le_rfl (Real.exp_le_one_iff.mpr (by linarith only [hKp_ge10]))
      (Real.one_le_exp (by linarith only [hKp_ge10])) le_rfl).trans ?_
    have : 1000 * K_p = (10 : ℝ) ^ 8 * L ^ 2 := by dsimp [K_p]; ring
    rw [this]; exact hd_big
  let rOf : ℝ → ℝ := fun σ => (1 / 2) * min (Real.exp (-σ)) (1 / (128 * L))
  let Rect : ℝ → ℝ → Set ℂ := fun σ Y => {s : ℂ | |s.re - σ| < δ_step / 2 ∧ |s.im| < Y}
  have hRect_open : ∀ σ Y, IsOpen (Rect σ Y) := fun σ Y =>
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hRect_conv : ∀ σ Y, Convex ℝ (Rect σ Y) := fun σ Y => by
    intro s₁ hs₁ s₂ hs₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have h1 : (a • s₁ + b • s₂).re - σ = a * (s₁.re - σ) + b * (s₂.re - σ) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        linear_combination σ * hab
      rw [h1]
      calc |a * (s₁.re - σ) + b * (s₂.re - σ)|
          ≤ |a * (s₁.re - σ)| + |b * (s₂.re - σ)| := abs_add_le _ _
        _ = a * |s₁.re - σ| + b * |s₂.re - σ| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (δ_step / 2) + b * (δ_step / 2) := by
            by_cases ha0 : a = 0
            · rw [ha0, zero_add] at hab; rw [ha0, hab]; simp [hs₂.1]
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hlt1 : a * |s₁.re - σ| < a * (δ_step / 2) := mul_lt_mul_of_pos_left hs₁.1 ha_pos
              have hle2 : b * |s₂.re - σ| ≤ b * (δ_step / 2) := mul_le_mul_of_nonneg_left hs₂.1.le hb
              linarith only [hlt1, hle2]
        _ = δ_step / 2 := by linear_combination (δ_step / 2) * hab
    · have h1 : (a • s₁ + b • s₂).im = a * s₁.im + b * s₂.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [h1]
      calc |a * s₁.im + b * s₂.im|
          ≤ |a * s₁.im| + |b * s₂.im| := abs_add_le _ _
        _ = a * |s₁.im| + b * |s₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * Y + b * Y := by
            by_cases ha0 : a = 0
            · rw [ha0, zero_add] at hab; rw [ha0, hab]; simp [hs₂.2]
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hlt1 : a * |s₁.im| < a * Y := mul_lt_mul_of_pos_left hs₁.2 ha_pos
              have hle2 : b * |s₂.im| ≤ b * Y := mul_le_mul_of_nonneg_left hs₂.2.le hb
              linarith only [hlt1, hle2]
        _ = Y := by linear_combination Y * hab
  have hΦ_ball_r : ∀ {σ : ℝ}, 1 / (64 * L) < σ → ∀ {s₁ : ℂ}, s₁.re = σ →
      ∀ u ∈ Metric.ball s₁ δ_step, ‖Φ u - Φ s₁‖ < rOf σ / 4 := by
    intro σ hσ_lo s₁ hs₁ u hu
    have hdu : ‖u - s₁‖ < δ_step := by simpa [mem_ball, dist_eq_norm] using hu
    have hdu_1 : ‖-(u - s₁)‖ ≤ 1 := by
      rw [norm_neg]; dsimp [δ_step] at hdu
      have : 1 / (2048 * L) ≤ 1 := div_le_one_of_le₀ (by linarith only [hL]) (by positivity)
      linarith only [hdu, this]
    have hdiff : Φ u - Φ s₁ = A_d * Complex.exp (-s₁) * (1 - Complex.exp (-(u - s₁))) := by
      dsimp [Φ]; have : -u = -s₁ + -(u - s₁) := by ring
      rw [this, Complex.exp_add]; ring
    have h1 : ‖Φ u - Φ s₁‖ ≤ Real.exp (-σ) * (2 * ‖u - s₁‖) := by
      rw [hdiff, norm_mul, norm_mul, hA, one_mul, Complex.norm_exp, Complex.neg_re, hs₁, norm_sub_rev]
      have hce := Complex.norm_exp_sub_one_le hdu_1
      rw [norm_neg] at hce
      exact mul_le_mul_of_nonneg_left hce (Real.exp_pos _).le
    have h2 : Real.exp (-σ) * (2 * ‖u - s₁‖) < Real.exp (-σ) / (1024 * L) := by
      have h2δ : 2 * δ_step = 1 / (1024 * L) := by dsimp [δ_step]; ring
      have hlt : 2 * ‖u - s₁‖ < 1 / (1024 * L) := by linarith only [hdu, h2δ]
      calc Real.exp (-σ) * (2 * ‖u - s₁‖)
          < Real.exp (-σ) * (1 / (1024 * L)) := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
        _ = Real.exp (-σ) / (1024 * L) := mul_one_div _ _
    have h3 : Real.exp (-σ) / (1024 * L) ≤ rOf σ / 4 := by
      dsimp [rOf]
      have hmin_div : (1 / 2) * min (Real.exp (-σ)) (1 / (128 * L)) / 4 =
          min (Real.exp (-σ) / 8) (1 / (1024 * L)) := by
        rw [div_eq_mul_inv, mul_comm _ (4 : ℝ)⁻¹, ← mul_assoc]
        have : (4 : ℝ)⁻¹ * (1 / 2) = 1 / 8 := by norm_num
        rw [this, mul_min_of_nonneg _ _ (by norm_num)]
        congr 1 <;> ring
      rw [hmin_div]
      refine le_min ?_ ?_
      · exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith only [hL])
      · have hexp_le1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show 0 < 1 / (64 * L) by positivity])
        exact div_le_div_of_nonneg_right hexp_le1 (by positivity)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hr_sep : ∀ {σ : ℝ}, 1 / (64 * L) < σ → σ < 3 * L → ∀ {s₁ : ℂ}, s₁.re = σ →
      ∀ v : ℂ, ‖v - Φ s₁‖ < rOf σ → rOf σ ≤ ‖v‖ ∧ rOf σ ≤ ‖v - A_d‖ := by
    intro σ hσ_lo hσ_hi s₁ hs₁ v hv
    have h2r_A : 2 * rOf σ ≤ ‖Φ s₁ - A_d‖ := by
      have hsub : Φ s₁ - A_d = -(A_d * Complex.exp (-s₁)) := by dsimp [Φ]; ring
      rw [hsub, norm_neg, norm_mul, hA, one_mul, Complex.norm_exp, Complex.neg_re, hs₁]
      dsimp [rOf]; linarith [min_le_left (Real.exp (-σ)) (1 / (128 * L))]
    have h2r_0 : 2 * rOf σ ≤ ‖Φ s₁‖ := by
      dsimp [Φ]; rw [norm_mul, hA, one_mul]
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-s₁))
      rw [norm_one, Complex.norm_exp, Complex.neg_re, hs₁] at htri
      have hlo : 1 / (128 * L) ≤ 1 - Real.exp (-σ) := by
        have hu0 : 0 < 1 / (64 * L) := by positivity
        have hu1 : 1 / (64 * L) ≤ 1 := div_le_one_of_le₀ (by linarith only [hL]) (by positivity)
        have h1 := one_sub_exp_neg_ge_half hu0 hu1
        have h2 : Real.exp (-σ) ≤ Real.exp (-(1 / (64 * L))) := Real.exp_le_exp.mpr (by linarith only [hσ_lo])
        have h3 : (1 / (64 * L)) / 2 = 1 / (128 * L) := by ring
        linarith only [h1, h2, h3]
      have h2r : 2 * rOf σ ≤ 1 / (128 * L) := by
        dsimp [rOf]; linarith [min_le_right (Real.exp (-σ)) (1 / (128 * L))]
      linarith only [htri, hlo, h2r]
    constructor
    · have htri := norm_sub_norm_le (Φ s₁) v
      rw [norm_sub_rev] at htri; linarith only [htri, hv, h2r_0]
    · have htri := norm_sub_norm_le (Φ s₁ - A_d) (v - A_d)
      have hrew : (Φ s₁ - A_d) - (v - A_d) = Φ s₁ - v := by ring
      rw [hrew, norm_sub_rev (Φ s₁) v] at htri; linarith only [htri, hv, h2r_A]
  set N_max : ℕ := Nat.ceil (16384 * L ^ 2) + 1
  have hNmax_le : (N_max : ℝ) ≤ 16386 * L ^ 2 := by
    dsimp [N_max]
    have h1 : (Nat.ceil (16384 * L ^ 2) : ℝ) < 16384 * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
    push_cast; linarith only [h1, h2]
  have hYmax_gt : 2 * L < ((N_max + 1 : ℕ) : ℝ) * (δ_step / 4) := by
    have h1 : 16384 * L ^ 2 ≤ (Nat.ceil (16384 * L ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : 16384 * L ^ 2 + 1 < ((N_max + 1 : ℕ) : ℝ) := by dsimp [N_max]; push_cast; linarith only [h1]
    dsimp [δ_step]
    have h3 : (16384 * L ^ 2) * (1 / (2048 * L) / 4) = 2 * L := by field_simp [hL_pos.ne']; ring
    have h4 : (16384 * L ^ 2) * (1 / (2048 * L) / 4) < ((N_max + 1 : ℕ) : ℝ) * (1 / (2048 * L) / 4) :=
      mul_lt_mul_of_pos_right (by linarith only [h2]) (by positivity)
    linarith only [h3, h4]
  have hRect_ind : ∀ {σ : ℝ}, 1 / (64 * L) < σ → σ < 3 * L → ∀ k : ℕ, k ≤ N_max →
      let Yk : ℝ := ((k + 1 : ℕ) : ℝ) * (δ_step / 4)
      let s_top : ℂ := ⟨σ, (k : ℝ) * (δ_step / 4)⟩
      let s_bot : ℂ := ⟨σ, -((k : ℝ) * (δ_step / 4))⟩
      ∃ (g ψ_t ψ_b : ℂ → ℂ),
        DifferentiableOn ℂ g (Rect σ Yk) ∧
        (∀ s ∈ Rect σ Yk, P.eval (g s) = Φ s) ∧
        g (σ : ℂ) = f_c (Φ (σ : ℂ)) ∧
        (∀ s ∈ Rect σ Yk, ‖g s‖ ≤ ((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) * Real.exp (3 * σ)) ∧
        DifferentiableOn ℂ ψ_t (Metric.ball (Φ s_top) (rOf σ)) ∧
        InjOn ψ_t (Metric.ball (Φ s_top) (rOf σ)) ∧
        (∀ w ∈ Metric.ball (Φ s_top) (rOf σ), P.eval (ψ_t w) = w) ∧
        g s_top = ψ_t (Φ s_top) ∧
        (16 : ℝ)⁻¹ ^ (k + 1) * (Real.exp (-3 * σ) / 8) ≤ ‖P.derivative.eval (g s_top)‖ ∧
        ‖P.derivative.eval (g s_top)‖ ≤ (16 : ℝ) ^ (k + 1) * (8 * Real.exp σ) ∧
        DifferentiableOn ℂ ψ_b (Metric.ball (Φ s_bot) (rOf σ)) ∧
        InjOn ψ_b (Metric.ball (Φ s_bot) (rOf σ)) ∧
        (∀ w ∈ Metric.ball (Φ s_bot) (rOf σ), P.eval (ψ_b w) = w) ∧
        g s_bot = ψ_b (Φ s_bot) ∧
        (16 : ℝ)⁻¹ ^ (k + 1) * (Real.exp (-3 * σ) / 8) ≤ ‖P.derivative.eval (g s_bot)‖ ∧
        ‖P.derivative.eval (g s_bot)‖ ≤ (16 : ℝ) ^ (k + 1) * (8 * Real.exp σ) := by
    intro σ hσ_lo hσ_hi
    have hσ_pos : 0 < σ := lt_trans (by positivity) hσ_lo
    have hr_pos : 0 < rOf σ := by
      dsimp [rOf]; exact mul_pos (by norm_num) (lt_min (Real.exp_pos _) (by positivity))
    have hr_le_exp : rOf σ ≤ Real.exp (-σ) / 2 := by
      dsimp [rOf]; linarith [min_le_left (Real.exp (-σ)) (1 / (128 * L))]
    have hr_le1 : rOf σ ≤ 1 := hr_le_exp.trans (by linarith [Real.exp_le_one_iff.mpr (by linarith only [hσ_pos] : -σ ≤ 0)])
    have hr_ge_Kp : Real.exp (-K_p) ≤ rOf σ := by
      dsimp [rOf]
      have h1 : Real.exp (-3 * L) ≤ min (Real.exp (-σ)) (1 / (128 * L)) := by
        refine le_min (Real.exp_le_exp.mpr (by linarith only [hσ_hi])) ?_
        rw [show -3 * L = -(3 * L) by ring, Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        have ha : 128 * L ≤ Real.exp (3 * L) := by
          have h128 : (128 : ℝ) ≤ Real.exp L :=
            (by linarith [exp_ten_ge_20000] : (128 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr (by linarith only [hL]))
          have hL_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
          calc 128 * L ≤ Real.exp L * Real.exp L := mul_le_mul h128 hL_exp hL_pos.le (Real.exp_pos _).le
            _ = Real.exp (2 * L) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (3 * L) := Real.exp_le_exp.mpr (by linarith only [hL])
        exact ha
      have h2 : Real.exp (-4 * L) ≤ (1 / 2) * Real.exp (-3 * L) := by
        have hhalf : Real.exp (-L) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos L) (by norm_num)]
          linarith [Real.add_one_le_exp L, hL]
        calc Real.exp (-4 * L) = Real.exp (-L) * Real.exp (-3 * L) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ (1 / 2) * Real.exp (-3 * L) := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      have h3 : Real.exp (-K_p) ≤ Real.exp (-4 * L) :=
        Real.exp_le_exp.mpr (by dsimp [K_p]; nlinarith only [hL])
      exact h3.trans (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    intro k hk_max
    induction k with
    | zero =>
      dsimp only
      have hs0_eq : (⟨σ, ((0 : ℕ) : ℝ) * (δ_step / 4)⟩ : ℂ) = (σ : ℂ) := by apply Complex.ext <;> simp
      have hs0_eq' : (⟨σ, -(((0 : ℕ) : ℝ) * (δ_step / 4))⟩ : ℂ) = (σ : ℂ) := by apply Complex.ext <;> simp
      rw [hs0_eq, hs0_eq']
      have hΦσ_norm : ‖Φ (σ : ℂ)‖ = 1 - Real.exp (-σ) := by
        rw [hΦ_real σ, norm_mul, Complex.norm_real, hA, mul_one,
          Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hσ_pos] : -σ < 0)])]
      have hball_in_1 : Metric.ball (Φ (σ : ℂ)) (rOf σ) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw => by
        rw [mem_ball_zero_iff]
        have h1 : ‖w - Φ (σ : ℂ)‖ < rOf σ := by simpa [mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖Φ (σ : ℂ) + (w - Φ (σ : ℂ))‖ := by ring_nf
          _ ≤ ‖Φ (σ : ℂ)‖ + ‖w - Φ (σ : ℂ)‖ := norm_add_le _ _
          _ < (1 - Real.exp (-σ)) + Real.exp (-σ) / 2 := by rw [hΦσ_norm]; linarith only [h1, hr_le_exp]
          _ < 1 := by linarith [Real.exp_pos (-σ)]
      have hΦσ_B : Φ (σ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hball_in_1 (mem_ball_self hr_pos)
      have hy0_norm : ‖f_c (Φ (σ : ℂ))‖ ≤ Real.exp (2 * σ) := by
        have hgr := (koebe_growth hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hΦσ_B).2
        rw [hΦσ_norm] at hgr
        have h1 : 1 - (1 - Real.exp (-σ)) = Real.exp (-σ) := by ring
        rw [h1] at hgr
        have h2 : (1 - Real.exp (-σ)) / (Real.exp (-σ)) ^ 2 ≤ 1 / (Real.exp (-σ)) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-σ)]) (sq_nonneg _)
        have h3 : 1 / (Real.exp (-σ)) ^ 2 = Real.exp (2 * σ) := by
          rw [sq, ← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring
        exact hgr.trans (h2.trans h3.le)
      have hP'0_bounds : Real.exp (-3 * σ) / 8 ≤ ‖P.derivative.eval (f_c (Φ (σ : ℂ)))‖ ∧
          ‖P.derivative.eval (f_c (Φ (σ : ℂ)))‖ ≤ 8 * Real.exp σ := by
        have hdist := koebe_distortion hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hΦσ_B
        rw [hΦσ_norm] at hdist
        have h1 : 1 - (1 - Real.exp (-σ)) = Real.exp (-σ) := by ring
        rw [h1] at hdist
        have hchain : P.derivative.eval (f_c (Φ (σ : ℂ))) * deriv f_c (Φ (σ : ℂ)) = 1 := by
          have hc1 := (P.hasDerivAt (f_c (Φ (σ : ℂ)))).comp _
            ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds hΦσ_B)).hasDerivAt)
          have hc2 : HasDerivAt (fun w => P.eval (f_c w)) 1 (Φ (σ : ℂ)) :=
            (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hΦσ_B) hfc_inv.2.2.2.1)
          simpa [Function.comp_def] using hc1.unique hc2
        have hprod := congrArg norm hchain; rw [norm_mul, norm_one] at hprod
        have hdf_ne : deriv f_c (Φ (σ : ℂ)) ≠ 0 :=
          deriv_ne_zero_of_injOn isOpen_ball hfc_inv.2.1 hfc_inj _ hΦσ_B
        have hdf_pos : 0 < ‖deriv f_c (Φ (σ : ℂ))‖ := norm_pos_iff.mpr hdf_ne
        have hP'_eq : ‖P.derivative.eval (f_c (Φ (σ : ℂ)))‖ = 1 / ‖deriv f_c (Φ (σ : ℂ))‖ :=
          eq_one_div_of_mul_eq_one_left hprod
        rw [hP'_eq]
        constructor
        · have hhi : (1 + (1 - Real.exp (-σ))) / (Real.exp (-σ)) ^ 3 ≤ 8 * Real.exp (3 * σ) := by
            have ha : 1 + (1 - Real.exp (-σ)) ≤ 8 := by linarith [Real.exp_pos (-σ)]
            have hb : 8 / (Real.exp (-σ)) ^ 3 = 8 * Real.exp (3 * σ) := by
              rw [ ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
            exact (div_le_div_of_nonneg_right ha (by positivity)).trans hb.le
          have h2 := one_div_le_one_div_of_le hdf_pos (hdist.2.trans hhi)
          have h3 : 1 / (8 * Real.exp (3 * σ)) = Real.exp (-3 * σ) / 8 := by
            rw [one_div, mul_inv, ← Real.exp_neg, show -(3 * σ) = -3 * σ by ring]; ring
          rwa [h3] at h2
        · have hlo : Real.exp (-σ) / 8 ≤ Real.exp (-σ) / (1 + (1 - Real.exp (-σ))) ^ 3 := by
            refine div_le_div_of_nonneg_left (Real.exp_pos _).le
              (pow_pos (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hσ_pos] : -σ < 0)]) 3) ?_
            have : (1 + (1 - Real.exp (-σ))) ^ 3 ≤ (2 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hσ_pos] : -σ < 0)])
                (by linarith [Real.exp_pos (-σ)]) 3
            norm_num at this; exact this
          have h2 := one_div_le_one_div_of_le (by positivity) (hlo.trans hdist.1)
          have h3 : 1 / (Real.exp (-σ) / 8) = 8 * Real.exp σ := by
            rw [div_div_eq_mul_div, one_mul, div_eq_mul_inv, Real.exp_neg, inv_inv]
          rwa [h3] at h2
      have hRect_sub : Rect σ (((0 + 1 : ℕ) : ℝ) * (δ_step / 4)) ⊆ Metric.ball (σ : ℂ) δ_step := fun s hs => by
        rw [mem_ball, dist_eq_norm]
        have hre : |s.re - σ| < δ_step / 2 := hs.1
        have him : |s.im| < δ_step / 4 := by simpa using hs.2
        have hsq : ‖s - (σ : ℂ)‖ ^ 2 < δ_step ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
          have h1 : (s.re - σ) * (s.re - σ) = |s.re - σ| ^ 2 := by rw [sq_abs]; ring
          have h2 : s.im * s.im = |s.im| ^ 2 := by rw [sq_abs]; ring
          rw [h1, h2]; nlinarith only [hre, him, abs_nonneg (s.re - σ), abs_nonneg s.im]
        nlinarith only [hsq, norm_nonneg (s - (σ : ℂ)), hδs_pos]
      have hmaps_0 : MapsTo Φ (Rect σ (((0 + 1 : ℕ) : ℝ) * (δ_step / 4))) (Metric.ball (Φ (σ : ℂ)) (rOf σ)) :=
        fun s hs => Metric.ball_subset_ball (by linarith only [hr_pos] : rOf σ / 4 ≤ rOf σ)
          (mem_ball.mpr (by rw [dist_eq_norm]; exact hΦ_ball_r hσ_lo (by simp) s (hRect_sub hs)))
      refine ⟨f_c ∘ Φ, f_c, f_c,
        (hfc_inv.2.1.mono hball_in_1).comp hΦ_diff.differentiableOn hmaps_0,
        fun s hs => hfc_inv.2.2.2.1 _ (hball_in_1 (hmaps_0 hs)),
        rfl, fun s hs => ?_,
        hfc_inv.2.1.mono hball_in_1, hfc_inj.mono hball_in_1,
        fun w hw => hfc_inv.2.2.2.1 w (hball_in_1 hw), rfl,
        (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hP'0_bounds.1,
        hP'0_bounds.2.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),
        hfc_inv.2.1.mono hball_in_1, hfc_inj.mono hball_in_1,
        fun w hw => hfc_inv.2.2.2.1 w (hball_in_1 hw), rfl,
        (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hP'0_bounds.1,
        hP'0_bounds.2.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩
      have hw_le : ‖Φ s - Φ (σ : ℂ)‖ ≤ rOf σ / 4 :=
        (hΦ_ball_r hσ_lo (by simp) s (hRect_sub hs)).le
      have hstep := (koebe_step_shift_bounds hr_pos (hfc_inv.2.1.mono hball_in_1) (hfc_inj.mono hball_in_1)
        (fun w hw => hfc_inv.2.2.2.1 w (hball_in_1 hw)) hw_le).1
      have hshift_le : ‖f_c (Φ s) - f_c (Φ (σ : ℂ))‖ ≤ 4 * Real.exp (3 * σ) := by
        calc ‖f_c (Φ s) - f_c (Φ (σ : ℂ))‖
            ≤ rOf σ / ‖P.derivative.eval (f_c (Φ (σ : ℂ)))‖ := hstep
          _ ≤ (1 / 2) / (Real.exp (-3 * σ) / 8) :=
              div_le_div₀ (by norm_num) (hr_le_exp.trans (by linarith [Real.exp_le_one_iff.mpr (by linarith only [hσ_pos] : -σ ≤ 0)]))
                (by positivity) hP'0_bounds.1
          _ = 4 * Real.exp (3 * σ) := by
              rw [div_div_eq_mul_div, div_eq_mul_inv, show -3 * σ = -(3 * σ) by ring, Real.exp_neg, inv_inv]; ring
      have he2_3 : Real.exp (2 * σ) ≤ Real.exp (3 * σ) := Real.exp_le_exp.mpr (by linarith only [hσ_pos])
      calc ‖(f_c ∘ Φ) s‖ = ‖f_c (Φ (σ : ℂ)) + (f_c (Φ s) - f_c (Φ (σ : ℂ)))‖ := by dsimp; ring_nf
        _ ≤ ‖f_c (Φ (σ : ℂ))‖ + ‖f_c (Φ s) - f_c (Φ (σ : ℂ))‖ := norm_add_le _ _
        _ ≤ ((0 + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (0 + 2) * Real.exp (3 * σ) := by
            push_cast; norm_num; linarith [hy0_norm, hshift_le, he2_3, Real.exp_pos (3 * σ)]
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk_max) with
        ⟨g, ψ_t, ψ_b, hg_diff, hgP, hgσ, hg_norm,
         hψt_diff, hψt_inj, hψt_inv, hgt_eq, hP't_lo, hP't_hi,
         hψb_diff, hψb_inj, hψb_inv, hgb_eq, hP'b_lo, hP'b_hi⟩
      set Yk : ℝ := ((k + 1 : ℕ) : ℝ) * (δ_step / 4)
      set Yk1 : ℝ := ((k + 1 + 1 : ℕ) : ℝ) * (δ_step / 4)
      set s_tk : ℂ := ⟨σ, (k : ℝ) * (δ_step / 4)⟩
      set s_bk : ℂ := ⟨σ, -((k : ℝ) * (δ_step / 4))⟩
      set s_tk1 : ℂ := ⟨σ, ((k + 1 : ℕ) : ℝ) * (δ_step / 4)⟩
      set s_bk1 : ℂ := ⟨σ, -(((k + 1 : ℕ) : ℝ) * (δ_step / 4))⟩
      have hext_anchor : ∀ (s_old s_new : ℂ) (ψ_old : ℂ → ℂ),
          s_old.re = σ → s_new.re = σ → ‖s_new - s_old‖ < δ_step →
          DifferentiableOn ℂ ψ_old (Metric.ball (Φ s_old) (rOf σ)) →
          InjOn ψ_old (Metric.ball (Φ s_old) (rOf σ)) →
          (∀ w ∈ Metric.ball (Φ s_old) (rOf σ), P.eval (ψ_old w) = w) →
          ‖ψ_old (Φ s_old)‖ ≤ ((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) * Real.exp (3 * σ) →
          (16 : ℝ)⁻¹ ^ (k + 1) * (Real.exp (-3 * σ) / 8) ≤ ‖P.derivative.eval (ψ_old (Φ s_old))‖ →
          ‖P.derivative.eval (ψ_old (Φ s_old))‖ ≤ (16 : ℝ) ^ (k + 1) * (8 * Real.exp σ) →
          ∃ ψ_new : ℂ → ℂ,
            DifferentiableOn ℂ ψ_new (Metric.ball (Φ s_new) (rOf σ)) ∧
            InjOn ψ_new (Metric.ball (Φ s_new) (rOf σ)) ∧
            (∀ w ∈ Metric.ball (Φ s_new) (rOf σ), P.eval (ψ_new w) = w) ∧
            ψ_new (Φ s_new) = ψ_old (Φ s_new) ∧
            ψ_new (Φ s_old) = ψ_old (Φ s_old) ∧
            (16 : ℝ)⁻¹ ^ (k + 2) * (Real.exp (-3 * σ) / 8) ≤ ‖P.derivative.eval (ψ_new (Φ s_new))‖ ∧
            ‖P.derivative.eval (ψ_new (Φ s_new))‖ ≤ (16 : ℝ) ^ (k + 2) * (8 * Real.exp σ) ∧
            (∀ u ∈ Metric.ball s_new δ_step,
              ‖ψ_new (Φ u)‖ ≤ ((k + 3 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 3) * Real.exp (3 * σ)) := by
        intro s_old s_new ψ_old hs_old hs_new hdist_s hψo_d hψo_i hψo_inv hy_old_norm hPo_lo hPo_hi
        have hw_dist : ‖Φ s_new - Φ s_old‖ < rOf σ / 4 :=
          hΦ_ball_r hσ_lo hs_old s_new (by rwa [mem_ball, dist_eq_norm])
        obtain ⟨hy_shift, hPn_lo1, hPn_hi1⟩ :=
          koebe_step_shift_bounds hr_pos hψo_d hψo_i hψo_inv hw_dist.le
        set y_new : ℂ := ψ_old (Φ s_new)
        have hPn_lo : (16 : ℝ)⁻¹ ^ (k + 2) * (Real.exp (-3 * σ) / 8) ≤ ‖P.derivative.eval y_new‖ := by
          calc (16 : ℝ)⁻¹ ^ (k + 2) * (Real.exp (-3 * σ) / 8)
              = (1 / 16 : ℝ) * ((16 : ℝ)⁻¹ ^ (k + 1) * (Real.exp (-3 * σ) / 8)) := by ring
            _ ≤ (1 / 16 : ℝ) * ‖P.derivative.eval (ψ_old (Φ s_old))‖ :=
                mul_le_mul_of_nonneg_left hPo_lo (by norm_num)
            _ ≤ ‖P.derivative.eval y_new‖ := hPn_lo1
        have hPn_hi : ‖P.derivative.eval y_new‖ ≤ (16 : ℝ) ^ (k + 2) * (8 * Real.exp σ) := by
          calc ‖P.derivative.eval y_new‖
              ≤ 16 * ‖P.derivative.eval (ψ_old (Φ s_old))‖ := hPn_hi1
            _ ≤ 16 * ((16 : ℝ) ^ (k + 1) * (8 * Real.exp σ)) :=
                mul_le_mul_of_nonneg_left hPo_hi (by norm_num)
            _ = (16 : ℝ) ^ (k + 2) * (8 * Real.exp σ) := by ring
        have hy_new_norm : ‖y_new‖ ≤ (((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) + 4 * (16 : ℝ) ^ (k + 1)) * Real.exp (3 * σ) := by
          have h1 : ‖y_new - ψ_old (Φ s_old)‖ ≤ 4 * (16 : ℝ) ^ (k + 1) * Real.exp (3 * σ) := by
            calc ‖y_new - ψ_old (Φ s_old)‖
                ≤ rOf σ / ‖P.derivative.eval (ψ_old (Φ s_old))‖ := hy_shift
              _ ≤ (1 / 2) / ((16 : ℝ)⁻¹ ^ (k + 1) * (Real.exp (-3 * σ) / 8)) :=
                  div_le_div₀ (by norm_num)
                    (hr_le_exp.trans (by linarith [Real.exp_le_one_iff.mpr (by linarith only [hσ_pos] : -σ ≤ 0)]))
                    (by positivity) hPo_lo
              _ = 4 * (16 : ℝ) ^ (k + 1) * Real.exp (3 * σ) := by
                  have hexp3 : Real.exp (-3 * σ) = (Real.exp (3 * σ))⁻¹ := by
                    rw [show -3 * σ = -(3 * σ) by ring, Real.exp_neg]
                  rw [hexp3, inv_pow]; field_simp; ring
          calc ‖y_new‖ = ‖ψ_old (Φ s_old) + (y_new - ψ_old (Φ s_old))‖ := by ring_nf
            _ ≤ ‖ψ_old (Φ s_old)‖ + ‖y_new - ψ_old (Φ s_old)‖ := norm_add_le _ _
            _ ≤ _ := by linarith only [hy_old_norm, h1]
        have hk_le_R : (k : ℝ) ≤ 16386 * L ^ 2 := by
          have : (k : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hk_max)
          exact this.trans hNmax_le
        have h16_pow_exp : (16 : ℝ) ^ (k + 3) ≤ Real.exp (50000 * L ^ 2) := by
          have h16_e3 : (16 : ℝ) ≤ Real.exp 3 := by
            have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
          calc (16 : ℝ) ^ (k + 3) ≤ (Real.exp 3) ^ (k + 3) := pow_le_pow_left₀ (by norm_num) h16_e3 _
            _ = Real.exp (((k + 3 : ℕ) : ℝ) * 3) := (Real.exp_nat_mul 3 (k + 3)).symm
            _ ≤ Real.exp (50000 * L ^ 2) := Real.exp_le_exp.mpr (by push_cast; nlinarith only [hk_le_R, hL])
        have hy_Kp : ‖y_new‖ ≤ Real.exp K_p := by
          have h1 : ((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) + 4 * (16 : ℝ) ^ (k + 1) ≤
              ((k + 3 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 3) := by
            push_cast
            have hp1 : (16 : ℝ) ^ (k + 1) ≤ (16 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
            have hp3 : (16 : ℝ) ^ (k + 3) = 16 * (16 : ℝ) ^ (k + 2) := by ring
            have hp_pos : (0 : ℝ) < (16 : ℝ) ^ (k + 2) := by positivity
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith only [hp1, hp3, hp_pos, hk0]
          have h2 : ((k + 3 : ℕ) : ℝ) ≤ Real.exp (L ^ 2) := by
            have ha : ((k + 3 : ℕ) : ℝ) ≤ 17000 * L ^ 2 := by push_cast; nlinarith only [hk_le_R, hL]
            have hb : 17000 * L ^ 2 ≤ Real.exp (L ^ 2) := by
              have h17 : (17000 : ℝ) ≤ Real.exp 10 := by linarith [exp_ten_ge_20000]
              have hL2 : L ^ 2 ≤ Real.exp (L ^ 2 - 10) := by
                have hX : 10000 ≤ L ^ 2 := by nlinarith only [hL]
                set X : ℝ := L ^ 2
                have h1x := Real.add_one_le_exp ((X - 10) / 2)
                have hsq : (Real.exp ((X - 10) / 2)) ^ 2 = Real.exp (X - 10) := by
                  rw [sq, ← Real.exp_add]; congr 1; ring
                rw [← hsq]; nlinarith only [h1x, hX]
              calc 17000 * L ^ 2 ≤ Real.exp 10 * Real.exp (L ^ 2 - 10) :=
                    mul_le_mul h17 hL2 (by positivity) (Real.exp_pos _).le
                _ = Real.exp (L ^ 2) := by rw [← Real.exp_add]; congr 1; ring
            exact ha.trans hb
          calc ‖y_new‖ ≤ (((k + 3 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 3)) * Real.exp (3 * σ) :=
                hy_new_norm.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            _ ≤ (Real.exp (L ^ 2) * Real.exp (50000 * L ^ 2)) * Real.exp (9 * L) :=
                mul_le_mul (mul_le_mul h2 h16_pow_exp (by positivity) (Real.exp_pos _).le)
                  (Real.exp_le_exp.mpr (by linarith only [hσ_hi])) (Real.exp_pos _).le (by positivity)
            _ = Real.exp (50001 * L ^ 2 + 9 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp K_p := Real.exp_le_exp.mpr (by dsimp [K_p]; nlinarith only [hL])
        have hPy_new : P.eval y_new = Φ s_new :=
          hψo_inv (Φ s_new) (by rw [mem_ball, dist_eq_norm]; linarith only [hw_dist, hr_pos])
        have hPy_Kp : ‖P.eval y_new‖ ≤ Real.exp K_p := by
          rw [hPy_new]; dsimp [Φ]; rw [norm_mul, hA, one_mul]
          have h1 : ‖1 - Complex.exp (-s_new)‖ ≤ 2 := by
            calc ‖(1 : ℂ) - Complex.exp (-s_new)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-s_new)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := by
                  rw [norm_one, Complex.norm_exp, Complex.neg_re, hs_new]
                  linarith [Real.exp_le_one_iff.mpr (by linarith only [hσ_pos] : -σ ≤ 0)]
              _ = 2 := by norm_num
          have h2 : (2 : ℝ) ≤ Real.exp K_p := by linarith [Real.add_one_le_exp K_p, hKp_ge10]
          exact h1.trans h2
        have hPn_Kp_lo : Real.exp (-K_p) ≤ ‖P.derivative.eval y_new‖ := by
          have h1 : Real.exp (-K_p) ≤ (16 : ℝ)⁻¹ ^ (k + 2) * (Real.exp (-3 * σ) / 8) := by
            have ha : Real.exp (-50000 * L ^ 2) ≤ (16 : ℝ)⁻¹ ^ (k + 2) := by
              rw [inv_pow, show -50000 * L ^ 2 = -(50000 * L ^ 2) by ring, Real.exp_neg,
                inv_le_inv₀ (Real.exp_pos _) (by positivity)]
              exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.le_succ _)).trans h16_pow_exp
            have hb : Real.exp (-9 * L - 10) ≤ Real.exp (-3 * σ) / 8 := by
              have h8 : (8 : ℝ) ≤ Real.exp 10 := by linarith [exp_ten_ge_20000]
              have hc : Real.exp (-9 * L) / Real.exp 10 ≤ Real.exp (-3 * σ) / 8 :=
                div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith only [hσ_hi])) (by norm_num) h8
              rwa [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, show -9 * L + -10 = -9 * L - 10 by ring] at hc
            calc Real.exp (-K_p) ≤ Real.exp (-50000 * L ^ 2 + (-9 * L - 10)) :=
                  Real.exp_le_exp.mpr (by dsimp [K_p]; nlinarith only [hL])
              _ = Real.exp (-50000 * L ^ 2) * Real.exp (-9 * L - 10) := Real.exp_add _ _
              _ ≤ _ := mul_le_mul ha hb (Real.exp_pos _).le (by positivity)
          exact h1.trans hPn_lo
        have hPn_Kp_hi : ‖P.derivative.eval y_new‖ ≤ Real.exp K_p := by
          have h8 : 8 * Real.exp σ ≤ Real.exp (3 * L + 10) := by
            have ha : (8 : ℝ) ≤ Real.exp 10 := by linarith [exp_ten_ge_20000]
            calc 8 * Real.exp σ ≤ Real.exp 10 * Real.exp (3 * L) :=
                  mul_le_mul ha (Real.exp_le_exp.mpr hσ_hi.le) (Real.exp_pos _).le (Real.exp_pos _).le
              _ = Real.exp (3 * L + 10) := by rw [← Real.exp_add]; congr 1; ring
          have h1 : (16 : ℝ) ^ (k + 2) * (8 * Real.exp σ) ≤ Real.exp K_p := by
            calc (16 : ℝ) ^ (k + 2) * (8 * Real.exp σ)
                ≤ (16 : ℝ) ^ (k + 3) * (8 * Real.exp σ) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by positivity)
              _ ≤ Real.exp (50000 * L ^ 2) * Real.exp (3 * L + 10) :=
                  mul_le_mul h16_pow_exp h8 (by positivity) (Real.exp_pos _).le
              _ = Real.exp (50000 * L ^ 2 + 3 * L + 10) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp K_p := Real.exp_le_exp.mpr (by dsimp [K_p]; nlinarith only [hL])
          exact hPn_hi.trans h1
        have hsub_half : Metric.ball (Φ s_new) (rOf σ / 2) ⊆ Metric.ball (Φ s_old) (rOf σ) := fun w hw => by
          rw [mem_ball, dist_eq_norm] at hw ⊢
          calc ‖w - Φ s_old‖ = ‖(w - Φ s_new) + (Φ s_new - Φ s_old)‖ := by ring_nf
            _ ≤ ‖w - Φ s_new‖ + ‖Φ s_new - Φ s_old‖ := norm_add_le _ _
            _ < rOf σ := by linarith only [hw, hw_dist, hr_pos]
        obtain ⟨ψ_new, hψn_d, hψn_i, hψn_y, hψn_inv⟩ :=
          univalent_inverse_ball_of_local hr_pos hr_le1 hr_pos (Real.exp_pos _).le
            (half_pos hr_pos) (by linarith only [hr_le1]) le_rfl
            (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith only [hKp_ge10]))
            (Real.one_le_exp (by linarith only [hKp_ge10]))
            (hd_min_Kp hr_ge_Kp hr_le1 (half_pos hr_pos) (by linarith only [hr_le1]))
            hP hweak_crit hcount hfc_inv hfc_sing
            (by linarith only [hr_pos] : rOf σ / 2 ≤ rOf σ) hr_le1 hy_Kp hPy_Kp hPn_Kp_lo hPn_Kp_hi
            (hψo_d.mono (by rwa [hPy_new])) (by rw [hPy_new])
            (fun w hw => hψo_inv w (hsub_half (by rwa [hPy_new] at hw)))
            (fun v _ hv_hi => by rw [hPy_new] at hv_hi; exact hr_sep hσ_lo hσ_hi hs_new v hv_hi)
        rw [hPy_new] at hψn_d hψn_i hψn_y hψn_inv
        have hagree_half : Set.EqOn ψ_new ψ_old (Metric.ball (Φ s_new) (rOf σ / 2)) := by
          have hP'_ne : P.derivative.eval y_new ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hPn_Kp_lo)
          have hleft := (P.hasStrictDerivAt y_new).eventually_left_inverse hP'_ne
          obtain ⟨δ₁, hδ₁, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
          have hc1 := (hψn_d.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).tendsto
          have hc2 := ((hψo_d.mono hsub_half).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_pos)))).tendsto
          have hev : ψ_new =ᶠ[𝓝 (Φ s_new)] ψ_old := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_pos)),
              hc1.eventually (by rw [hψn_y]; exact Metric.ball_mem_nhds y_new hδ₁),
              hc2.eventually (Metric.ball_mem_nhds y_new hδ₁)] with w hw hb1 hb2
            have e1 := hball_inv (ψ_new w) hb1
            have e2 := hball_inv (ψ_old w) hb2
            rw [← e1, ← e2, hψn_inv w (Metric.ball_subset_ball (by linarith only [hr_pos]) hw),
              hψo_inv w (hsub_half hw)]
          exact ((hψn_d.mono (Metric.ball_subset_ball (by linarith only [hr_pos]))).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
            ((hψo_d.mono hsub_half).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
            (mem_ball_self (half_pos hr_pos)) hev
        have hψn_old : ψ_new (Φ s_old) = ψ_old (Φ s_old) :=
          hagree_half (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith only [hw_dist, hr_pos])
        refine ⟨ψ_new, hψn_d, hψn_i, hψn_inv, hψn_y, hψn_old,
          by rwa [hψn_y], by rwa [hψn_y], fun u hu => ?_⟩
        have hwu : ‖Φ u - Φ s_new‖ ≤ rOf σ / 4 := (hΦ_ball_r hσ_lo hs_new u hu).le
        have hsh_u := (koebe_step_shift_bounds hr_pos hψn_d hψn_i hψn_inv hwu).1
        have hdu_le : ‖ψ_new (Φ u) - ψ_new (Φ s_new)‖ ≤ 4 * (16 : ℝ) ^ (k + 2) * Real.exp (3 * σ) := by
          rw [hψn_y] at hsh_u ⊢
          calc ‖ψ_new (Φ u) - y_new‖
              ≤ rOf σ / ‖P.derivative.eval y_new‖ := hsh_u
            _ ≤ (1 / 2) / ((16 : ℝ)⁻¹ ^ (k + 2) * (Real.exp (-3 * σ) / 8)) :=
                div_le_div₀ (by norm_num)
                  (hr_le_exp.trans (by linarith [Real.exp_le_one_iff.mpr (by linarith only [hσ_pos] : -σ ≤ 0)]))
                  (by positivity) hPn_lo
            _ = 4 * (16 : ℝ) ^ (k + 2) * Real.exp (3 * σ) := by
                have hexp3 : Real.exp (-3 * σ) = (Real.exp (3 * σ))⁻¹ := by
                  rw [show -3 * σ = -(3 * σ) by ring, Real.exp_neg]
                rw [hexp3, inv_pow]; field_simp; ring
        rw [hψn_y] at hdu_le
        have halg : ((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) + 4 * (16 : ℝ) ^ (k + 1) + 4 * (16 : ℝ) ^ (k + 2) ≤
            ((k + 3 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 3) := by
          push_cast
          have hp1 : (16 : ℝ) ^ (k + 1) ≤ (16 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
          have hp3 : (16 : ℝ) ^ (k + 3) = 16 * (16 : ℝ) ^ (k + 2) := by ring
          have hp_pos : (0 : ℝ) < (16 : ℝ) ^ (k + 2) := by positivity
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith only [hp1, hp3, hp_pos, hk0]
        calc ‖ψ_new (Φ u)‖ = ‖y_new + (ψ_new (Φ u) - y_new)‖ := by ring_nf
          _ ≤ ‖y_new‖ + ‖ψ_new (Φ u) - y_new‖ := norm_add_le _ _
          _ ≤ (((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) + 4 * (16 : ℝ) ^ (k + 1) + 4 * (16 : ℝ) ^ (k + 2)) * Real.exp (3 * σ) := by
              linarith only [hy_new_norm, hdu_le]
          _ ≤ _ := mul_le_mul_of_nonneg_right halg (Real.exp_pos _).le
      have hstk_mem : s_tk ∈ Rect σ Yk := by
        refine ⟨by simp [s_tk, hδs_pos], ?_⟩
        dsimp [s_tk, Yk]; rw [abs_of_nonneg (by positivity)]; push_cast; linarith only [hδs_pos]
      have hsbk_mem : s_bk ∈ Rect σ Yk := by
        refine ⟨by simp [s_bk, hδs_pos], ?_⟩
        dsimp [s_bk, Yk]; rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; linarith only [hδs_pos]
      have hdist_t : ‖s_tk1 - s_tk‖ < δ_step := by
        have hsub : s_tk1 - s_tk = ⟨0, δ_step / 4⟩ := by
          apply Complex.ext <;> simp [s_tk1, s_tk]; ring
        rw [hsub]
        have hsq : ‖(⟨0, δ_step / 4⟩ : ℂ)‖ ^ 2 = (δ_step / 4) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith only [hsq, norm_nonneg (⟨0, δ_step / 4⟩ : ℂ), hδs_pos]
      have hdist_b : ‖s_bk1 - s_bk‖ < δ_step := by
        have hsub : s_bk1 - s_bk = ⟨0, -(δ_step / 4)⟩ := by
          apply Complex.ext <;> simp [s_bk1, s_bk]; ring
        rw [hsub]
        have hsq : ‖(⟨0, -(δ_step / 4)⟩ : ℂ)‖ ^ 2 = (δ_step / 4) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith only [hsq, norm_nonneg (⟨0, -(δ_step / 4)⟩ : ℂ), hδs_pos]
      obtain ⟨ψ_t1, hψt1_d, hψt1_i, hψt1_inv, hψt1_new, hψt1_old, hPt1_lo, hPt1_hi, hψt1_norm⟩ :=
        hext_anchor s_tk s_tk1 ψ_t rfl rfl hdist_t hψt_diff hψt_inj hψt_inv
          (hgt_eq ▸ hg_norm s_tk hstk_mem) (hgt_eq ▸ hP't_lo) (hgt_eq ▸ hP't_hi)
      obtain ⟨ψ_b1, hψb1_d, hψb1_i, hψb1_inv, hψb1_new, hψb1_old, hPb1_lo, hPb1_hi, hψb1_norm⟩ :=
        hext_anchor s_bk s_bk1 ψ_b rfl rfl hdist_b hψb_diff hψb_inj hψb_inv
          (hgb_eq ▸ hg_norm s_bk hsbk_mem) (hgb_eq ▸ hP'b_lo) (hgb_eq ▸ hP'b_hi)
      let g_top : ℂ → ℂ := ψ_t1 ∘ Φ
      let g_bot : ℂ → ℂ := ψ_b1 ∘ Φ
      have hg_top_d : DifferentiableOn ℂ g_top (Metric.ball s_tk1 δ_step) :=
        hψt1_d.comp hΦ_diff.differentiableOn (fun u hu => by
          rw [mem_ball, dist_eq_norm]; exact (hΦ_ball_r hσ_lo rfl u hu).trans (by linarith only [hr_pos]))
      have hg_top_P : ∀ u ∈ Metric.ball s_tk1 δ_step, P.eval (g_top u) = Φ u := fun u hu =>
        hψt1_inv (Φ u) (by rw [mem_ball, dist_eq_norm]; exact (hΦ_ball_r hσ_lo rfl u hu).trans (by linarith only [hr_pos]))
      have hg_bot_d : DifferentiableOn ℂ g_bot (Metric.ball s_bk1 δ_step) :=
        hψb1_d.comp hΦ_diff.differentiableOn (fun u hu => by
          rw [mem_ball, dist_eq_norm]; exact (hΦ_ball_r hσ_lo rfl u hu).trans (by linarith only [hr_pos]))
      have hg_bot_P : ∀ u ∈ Metric.ball s_bk1 δ_step, P.eval (g_bot u) = Φ u := fun u hu =>
        hψb1_inv (Φ u) (by rw [mem_ball, dist_eq_norm]; exact (hΦ_ball_r hσ_lo rfl u hu).trans (by linarith only [hr_pos]))
      have hstk_in_b1 : s_tk ∈ Metric.ball s_tk1 δ_step := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hdist_t
      have hsbk_in_b1 : s_bk ∈ Metric.ball s_bk1 δ_step := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hdist_b
      have hg_top_eq : Set.EqOn g_top g (Rect σ Yk ∩ Metric.ball s_tk1 δ_step) :=
        eqOn_poly_lift_of_eq hA ((hRect_open σ Yk).inter isOpen_ball)
          ((hRect_conv σ Yk).inter (convex_ball s_tk1 δ_step)).isPreconnected
          (hg_top_d.mono inter_subset_right) (hg_diff.mono inter_subset_left)
          (fun u hu => hg_top_P u hu.2) (fun u hu => hgP u hu.1)
          ⟨hstk_mem, hstk_in_b1⟩ (by dsimp [g_top]; rw [hψt1_old, ← hgt_eq])
      have hg_bot_eq : Set.EqOn g_bot g (Rect σ Yk ∩ Metric.ball s_bk1 δ_step) :=
        eqOn_poly_lift_of_eq hA ((hRect_open σ Yk).inter isOpen_ball)
          ((hRect_conv σ Yk).inter (convex_ball s_bk1 δ_step)).isPreconnected
          (hg_bot_d.mono inter_subset_right) (hg_diff.mono inter_subset_left)
          (fun u hu => hg_bot_P u hu.2) (fun u hu => hgP u hu.1)
          ⟨hsbk_mem, hsbk_in_b1⟩ (by dsimp [g_bot]; rw [hψb1_old, ← hgb_eq])
      have htop_cov : ∀ s ∈ Rect σ Yk1, Yk - δ_step / 4 < s.im → s ∈ Metric.ball s_tk1 δ_step := fun s hs him => by
        rw [mem_ball, dist_eq_norm]
        have hre : |s.re - σ| < δ_step / 2 := hs.1
        have hYk1 : Yk1 = Yk + δ_step / 4 := by dsimp [Yk, Yk1]; push_cast; ring
        have him_lt : s.im < Yk + δ_step / 4 := hYk1 ▸ (abs_lt.mp hs.2).2
        have him_d : |s.im - Yk| < δ_step / 4 := abs_lt.mpr ⟨by linarith only [him], by linarith only [him_lt]⟩
        have hsq : ‖s - s_tk1‖ ^ 2 < δ_step ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, s_tk1]
          change (s.re - σ) * (s.re - σ) + (s.im - Yk) * (s.im - Yk) < δ_step ^ 2
          have h1 : (s.re - σ) * (s.re - σ) = |s.re - σ| ^ 2 := by rw [sq_abs]; ring
          have h2 : (s.im - Yk) * (s.im - Yk) = |s.im - Yk| ^ 2 := by rw [sq_abs]; ring
          rw [h1, h2]; nlinarith only [hre, him_d, abs_nonneg (s.re - σ), abs_nonneg (s.im - Yk)]
        nlinarith only [hsq, norm_nonneg (s - s_tk1), hδs_pos]
      have hbot_cov : ∀ s ∈ Rect σ Yk1, s.im < -(Yk - δ_step / 4) → s ∈ Metric.ball s_bk1 δ_step := fun s hs him => by
        rw [mem_ball, dist_eq_norm]
        have hre : |s.re - σ| < δ_step / 2 := hs.1
        have hYk1 : Yk1 = Yk + δ_step / 4 := by dsimp [Yk, Yk1]; push_cast; ring
        have him_gt : -(Yk + δ_step / 4) < s.im := hYk1 ▸ (abs_lt.mp hs.2).1
        have him_d : |s.im - (-Yk)| < δ_step / 4 := abs_lt.mpr ⟨by linarith only [him_gt], by linarith only [him]⟩
        have hsq : ‖s - s_bk1‖ ^ 2 < δ_step ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, s_bk1]
          change (s.re - σ) * (s.re - σ) + (s.im - -Yk) * (s.im - -Yk) < δ_step ^ 2
          have h1 : (s.re - σ) * (s.re - σ) = |s.re - σ| ^ 2 := by rw [sq_abs]; ring
          have h2 : (s.im - -Yk) * (s.im - -Yk) = |s.im - -Yk| ^ 2 := by rw [sq_abs]; ring
          rw [h1, h2]; nlinarith only [hre, him_d, abs_nonneg (s.re - σ), abs_nonneg (s.im - -Yk)]
        nlinarith only [hsq, norm_nonneg (s - s_bk1), hδs_pos]
      let g' : ℂ → ℂ := fun s => if Yk ≤ s.im then g_top s else if s.im ≤ -Yk then g_bot s else g s
      have hYk_ge : δ_step / 4 ≤ Yk := by
        dsimp [Yk]; have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith only [this, hδs_pos]
      have hg'_mid : ∀ s ∈ Rect σ Yk, g' s = g s := fun s hs => by
        have habs := abs_lt.mp hs.2
        dsimp [g']; rw [if_neg (by linarith only [habs.2]), if_neg (by linarith only [habs.1])]
      have hg'_top : ∀ s ∈ Rect σ Yk1, Yk - δ_step / 4 < s.im → g' s = g_top s := fun s hs him => by
        dsimp [g']; split_ifs with h1 h2
        · rfl
        · exfalso; linarith only [him, h2, hYk_ge, hδs_pos]
        · push Not at h1 h2
          have hsYk : s ∈ Rect σ Yk := ⟨hs.1, abs_lt.mpr ⟨by linarith only [him, hYk_ge, hδs_pos], h1⟩⟩
          exact (hg_top_eq ⟨hsYk, htop_cov s hs him⟩).symm
      have hg'_bot : ∀ s ∈ Rect σ Yk1, s.im < -(Yk - δ_step / 4) → g' s = g_bot s := fun s hs him => by
        dsimp [g']; split_ifs with h1 h2
        · exfalso; linarith only [h1, him, hYk_ge, hδs_pos]
        · rfl
        · push Not at h1 h2
          have hsYk : s ∈ Rect σ Yk := ⟨hs.1, abs_lt.mpr ⟨h2, by linarith only [him, hYk_ge, hδs_pos]⟩⟩
          exact (hg_bot_eq ⟨hsYk, hbot_cov s hs him⟩).symm
      have hstk1_mem : s_tk1 ∈ Rect σ Yk1 := by
        refine ⟨by simp [s_tk1, hδs_pos], ?_⟩
        dsimp [s_tk1, Yk1]; rw [abs_of_nonneg (by positivity)]; push_cast; linarith only [hδs_pos]
      have hsbk1_mem : s_bk1 ∈ Rect σ Yk1 := by
        refine ⟨by simp [s_bk1, hδs_pos], ?_⟩
        dsimp [s_bk1, Yk1]; rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; linarith only [hδs_pos]
      have hg'_stk1 : g' s_tk1 = ψ_t1 (Φ s_tk1) := by
        rw [hg'_top s_tk1 hstk1_mem (by dsimp [s_tk1, Yk]; linarith only [hδs_pos])]; rfl
      have hg'_sbk1 : g' s_bk1 = ψ_b1 (Φ s_bk1) := by
        rw [hg'_bot s_bk1 hsbk1_mem (by dsimp [s_bk1, Yk]; linarith only [hδs_pos])]; rfl
      refine ⟨g', ψ_t1, ψ_b1, ?_, ?_, ?_, ?_,
        hψt1_d, hψt1_i, hψt1_inv, hg'_stk1, hg'_stk1.symm ▸ hPt1_lo, hg'_stk1.symm ▸ hPt1_hi,
        hψb1_d, hψb1_i, hψb1_inv, hg'_sbk1, hg'_sbk1.symm ▸ hPb1_lo, hg'_sbk1.symm ▸ hPb1_hi⟩
      · intro s hs
        by_cases h1 : |s.im| < Yk
        · have hsYk : s ∈ Rect σ Yk := ⟨hs.1, h1⟩
          have hev : g' =ᶠ[𝓝 s] g := Filter.eventually_of_mem ((hRect_open σ Yk).mem_nhds hsYk) hg'_mid
          exact ((hg_diff.differentiableAt ((hRect_open σ Yk).mem_nhds hsYk)).congr_of_eventuallyEq hev).differentiableWithinAt
        · by_cases h2 : 0 ≤ s.im
          · have him : Yk - δ_step / 4 < s.im := by rw [abs_of_nonneg h2] at h1; linarith only [h1, hδs_pos]
            have hopen_t : IsOpen (Rect σ Yk1 ∩ {u : ℂ | Yk - δ_step / 4 < u.im}) :=
              (hRect_open σ Yk1).inter (isOpen_lt (continuous_const : Continuous fun _ : ℂ => Yk - δ_step / 4) Complex.continuous_im)
            have hev : g' =ᶠ[𝓝 s] g_top :=
              Filter.eventually_of_mem (hopen_t.mem_nhds ⟨hs, him⟩) (fun u hu => hg'_top u hu.1 hu.2)
            exact ((hg_top_d.differentiableAt (isOpen_ball.mem_nhds (htop_cov s hs him))).congr_of_eventuallyEq hev).differentiableWithinAt
          · have him : s.im < -(Yk - δ_step / 4) := by rw [abs_of_neg (lt_of_not_ge h2)] at h1; linarith only [h1, hδs_pos]
            have hopen_b : IsOpen (Rect σ Yk1 ∩ {u : ℂ | u.im < -(Yk - δ_step / 4)}) :=
              (hRect_open σ Yk1).inter (isOpen_lt Complex.continuous_im continuous_const)
            have hev : g' =ᶠ[𝓝 s] g_bot :=
              Filter.eventually_of_mem (hopen_b.mem_nhds ⟨hs, him⟩) (fun u hu => hg'_bot u hu.1 hu.2)
            exact ((hg_bot_d.differentiableAt (isOpen_ball.mem_nhds (hbot_cov s hs him))).congr_of_eventuallyEq hev).differentiableWithinAt
      · intro s hs; dsimp [g']; split_ifs with h1 h2
        · exact hg_top_P s (htop_cov s hs (by linarith only [h1, hδs_pos]))
        · exact hg_bot_P s (hbot_cov s hs (by linarith only [h2, hδs_pos]))
        · push Not at h1 h2; exact hgP s ⟨hs.1, abs_lt.mpr ⟨h2, h1⟩⟩
      · have hσ_mem : (σ : ℂ) ∈ Rect σ Yk := ⟨by simp [hδs_pos], by simp; linarith only [hYk_ge, hδs_pos]⟩
        rw [hg'_mid (σ : ℂ) hσ_mem, hgσ]
      · intro s hs; dsimp [g']; split_ifs with h1 h2
        · exact hψt1_norm s (htop_cov s hs (by linarith only [h1, hδs_pos]))
        · exact hψb1_norm s (hbot_cov s hs (by linarith only [h2, hδs_pos]))
        · push Not at h1 h2
          have hle := hg_norm s ⟨hs.1, abs_lt.mpr ⟨h2, h1⟩⟩
          have hmono : ((k + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 2) ≤ ((k + 1 + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (k + 1 + 2) :=
            mul_le_mul (by push_cast; linarith)
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
          exact hle.trans (mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le)
  set Y_max : ℝ := ((N_max + 1 : ℕ) : ℝ) * (δ_step / 4)
  have hYmax_pos : 0 < Y_max := lt_trans (by positivity) hYmax_gt
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) (7 / 16)
  let U₁ : Set ℂ := {s : ℂ | 1 / (64 * L) < s.re ∧ s.re < 3 * L ∧ |s.im| < 2 * L}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ => 1 / (64 * L)) Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hU₁_conv : Convex ℝ U₁ := by
    have h1 : U₁ = {s : ℂ | 1 / (64 * L) < s.re} ∩ ({s : ℂ | s.re < 3 * L} ∩ {s : ℂ | -2 * L < s.im ∧ s.im < 2 * L}) := by
      ext s; simp only [U₁, mem_setOf_eq, mem_inter_iff, abs_lt, neg_mul]
    rw [h1]
    exact (convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))
  have hg_for : ∀ {σ : ℝ}, 1 / (64 * L) < σ → σ < 3 * L →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Rect σ Y_max) ∧
        (∀ s ∈ Rect σ Y_max, P.eval (g s) = Φ s) ∧
        g (σ : ℂ) = f_c (Φ (σ : ℂ)) ∧
        (∀ s ∈ Rect σ Y_max, ‖g s‖ ≤ Real.exp K_p) := by
    intro σ h1 h2
    obtain ⟨g, _, _, hg_d, hg_P, hg_σ, hg_n, _⟩ := hRect_ind h1 h2 N_max le_rfl
    refine ⟨g, hg_d, hg_P, hg_σ, fun s hs => (hg_n s hs).trans ?_⟩
    have h16_e3 : (16 : ℝ) ≤ Real.exp 3 := by
      have ha : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hb : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
      rw [← Real.exp_nat_mul] at hb; norm_num at hb; linarith only [hb]
    have hp1 : ((N_max + 2 : ℕ) : ℝ) ≤ Real.exp (L ^ 2) := by
      have ha : ((N_max + 2 : ℕ) : ℝ) ≤ 17000 * L ^ 2 := by push_cast; nlinarith only [hNmax_le, hL]
      have h17 : (17000 : ℝ) ≤ Real.exp 10 := by linarith [exp_ten_ge_20000]
      have hL2 : L ^ 2 ≤ Real.exp (L ^ 2 - 10) := by
        have hX : 10000 ≤ L ^ 2 := by nlinarith only [hL]
        set X : ℝ := L ^ 2
        have h1x := Real.add_one_le_exp ((X - 10) / 2)
        have hsq : (Real.exp ((X - 10) / 2)) ^ 2 = Real.exp (X - 10) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← hsq]; nlinarith only [h1x, hX]
      calc ((N_max + 2 : ℕ) : ℝ) ≤ 17000 * L ^ 2 := ha
        _ ≤ Real.exp 10 * Real.exp (L ^ 2 - 10) := mul_le_mul h17 hL2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (L ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hp2 : (16 : ℝ) ^ (N_max + 2) ≤ Real.exp (50000 * L ^ 2) := by
      calc (16 : ℝ) ^ (N_max + 2) ≤ (Real.exp 3) ^ (N_max + 2) := pow_le_pow_left₀ (by norm_num) h16_e3 _
        _ = Real.exp (((N_max + 2 : ℕ) : ℝ) * 3) := (Real.exp_nat_mul 3 _).symm
        _ ≤ Real.exp (50000 * L ^ 2) := Real.exp_le_exp.mpr (by push_cast; nlinarith only [hNmax_le, hL])
    calc ((N_max + 2 : ℕ) : ℝ) * (16 : ℝ) ^ (N_max + 2) * Real.exp (3 * σ)
        ≤ (Real.exp (L ^ 2) * Real.exp (50000 * L ^ 2)) * Real.exp (9 * L) :=
          mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (by linarith only [h2])) (Real.exp_pos _).le (by positivity)
      _ = Real.exp (50001 * L ^ 2 + 9 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K_p := Real.exp_le_exp.mpr (by dsimp [K_p]; nlinarith only [hL])
  have hRect_real_eq : ∀ {σ : ℝ} (h1 : 1 / (64 * L) < σ) (_h2 : σ < 3 * L) {g : ℂ → ℂ},
      DifferentiableOn ℂ g (Rect σ Y_max) →
      (∀ s ∈ Rect σ Y_max, P.eval (g s) = Φ s) →
      g (σ : ℂ) = f_c (Φ (σ : ℂ)) →
      ∀ t : ℝ, |(t : ℝ) - σ| < δ_step / 2 → g (t : ℂ) = f_c (Φ (t : ℂ)) := by
    intro σ h1 _ g hg_d hg_P hg_σ t ht
    have hRect_re_pos : ∀ s ∈ Rect σ Y_max, 0 < s.re := fun s hs => by
      have ha := (abs_lt.mp hs.1).1
      dsimp [δ_step] at ha
      have hb : 1 / (2048 * L) / 2 < 1 / (64 * L) := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hL]
      linarith only [h1, ha, hb]
    let W₀ : Set ℂ := connectedComponentIn (Rect σ Y_max ∩ {s : ℂ | ‖Φ s‖ < 1}) (σ : ℂ)
    have hopen_int : IsOpen (Rect σ Y_max ∩ {s : ℂ | ‖Φ s‖ < 1}) :=
      (hRect_open σ Y_max).inter (isOpen_lt (continuous_norm.comp hΦ_diff.continuous) continuous_const)
    have hΦ_r_lt1 : ∀ r : ℝ, 0 < r → ‖Φ (r : ℂ)‖ < 1 := fun r hr => by
      rw [hΦ_real r, norm_mul, Complex.norm_real, hA, mul_one,
        Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hr] : -r < 0)])]
      linarith [Real.exp_pos (-r)]
    have hσ_in : (σ : ℂ) ∈ Rect σ Y_max ∩ {s : ℂ | ‖Φ s‖ < 1} :=
      ⟨⟨by simp [hδs_pos], by simp [hYmax_pos]⟩, hΦ_r_lt1 σ (lt_trans (by positivity) h1)⟩
    have hseg : (fun r : ℝ => (r : ℂ)) '' Set.uIcc σ t ⊆ Rect σ Y_max ∩ {s : ℂ | ‖Φ s‖ < 1} := by
      rintro _ ⟨r, hr, rfl⟩
      have hr_R : (r : ℂ) ∈ Rect σ Y_max := by
        refine ⟨?_, by simp [hYmax_pos]⟩
        simp only [Complex.ofReal_re]
        rcases le_total σ t with hst | hts
        · rw [Set.uIcc_of_le hst] at hr
          have : |r - σ| ≤ |t - σ| := by
            rw [abs_of_nonneg (by linarith only [hr.1]), abs_of_nonneg (by linarith only [hst])]; linarith only [hr.2]
          exact lt_of_le_of_lt this ht
        · rw [Set.uIcc_of_ge hts] at hr
          have : |r - σ| ≤ |t - σ| := by
            rw [abs_of_nonpos (by linarith only [hr.2]), abs_of_nonpos (by linarith only [hts])]; linarith only [hr.1]
          exact lt_of_le_of_lt this ht
      exact ⟨hr_R, hΦ_r_lt1 r (hRect_re_pos (r : ℂ) hr_R)⟩
    have ht_W₀ : (t : ℂ) ∈ W₀ :=
      (isPreconnected_uIcc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
        ⟨σ, left_mem_uIcc, rfl⟩ hseg ⟨t, right_mem_uIcc, rfl⟩
    have hW₀_sub : W₀ ⊆ Rect σ Y_max ∩ {s : ℂ | ‖Φ s‖ < 1} := connectedComponentIn_subset _ _
    exact eqOn_poly_lift_of_eq hA hopen_int.connectedComponentIn isPreconnected_connectedComponentIn
      (hg_d.mono (hW₀_sub.trans inter_subset_left))
      (hfc_inv.2.1.comp hΦ_diff.differentiableOn (fun s hs => mem_ball_zero_iff.mpr (hW₀_sub hs).2))
      (fun s hs => hg_P s (hW₀_sub hs).1)
      (fun s hs => hfc_inv.2.2.2.1 _ (mem_ball_zero_iff.mpr (hW₀_sub hs).2))
      (mem_connectedComponentIn hσ_in) hg_σ ht_W₀
  let Ψ₁ : ℂ → ℂ := fun s =>
    if hs : s ∈ U₁ then (hg_for hs.1 hs.2.1).choose s else 0
  have hΨ₁_eq_rect : ∀ {σ : ℝ} (h1 : 1 / (64 * L) < σ) (h2 : σ < 3 * L) {g : ℂ → ℂ},
      DifferentiableOn ℂ g (Rect σ Y_max) →
      (∀ s ∈ Rect σ Y_max, P.eval (g s) = Φ s) →
      g (σ : ℂ) = f_c (Φ (σ : ℂ)) →
      ∀ s ∈ Rect σ Y_max ∩ U₁, Ψ₁ s = g s := by
    intro σ h1 h2 g hg_d hg_P hg_σ s ⟨hsR, hsU⟩
    dsimp [Ψ₁]; rw [dif_pos hsU]
    let g₂ := (hg_for hsU.1 hsU.2.1).choose
    have hg₂ := (hg_for hsU.1 hsU.2.1).choose_spec
    have hsre_1 : (s.re : ℂ) ∈ Rect σ Y_max := ⟨by simpa using hsR.1, by simp [hYmax_pos]⟩
    have hsre_2 : (s.re : ℂ) ∈ Rect s.re Y_max := ⟨by simp [hδs_pos], by simp [hYmax_pos]⟩
    have hs_2 : s ∈ Rect s.re Y_max := ⟨by simp [hδs_pos], lt_trans hsU.2.2 hYmax_gt⟩
    have heq_sre : g₂ (s.re : ℂ) = g (s.re : ℂ) := by
      dsimp [g₂]; rw [hg₂.2.2.1, hRect_real_eq h1 h2 hg_d hg_P hg_σ s.re hsR.1]
    exact eqOn_poly_lift_of_eq hA ((hRect_open σ Y_max).inter (hRect_open s.re Y_max))
      ((hRect_conv σ Y_max).inter (hRect_conv s.re Y_max)).isPreconnected
      (hg₂.1.mono inter_subset_right) (hg_d.mono inter_subset_left)
      (fun u hu => hg₂.2.1 u hu.2) (fun u hu => hg_P u hu.1)
      ⟨hsre_1, hsre_2⟩ heq_sre ⟨hsR, hs_2⟩
  have hΨ₁_diff : DifferentiableOn ℂ Ψ₁ U₁ := by
    intro s hs
    obtain ⟨g, hg_d, hg_P, hg_σ, _⟩ := hg_for hs.1 hs.2.1
    have hsR : s ∈ Rect s.re Y_max := ⟨by simp [hδs_pos], lt_trans hs.2.2 hYmax_gt⟩
    have hev : Ψ₁ =ᶠ[𝓝 s] g :=
      Filter.eventually_of_mem (((hRect_open s.re Y_max).inter hU₁_open).mem_nhds ⟨hsR, hs⟩)
        (hΨ₁_eq_rect hs.1 hs.2.1 hg_d hg_P hg_σ)
    exact ((hg_d.differentiableAt ((hRect_open s.re Y_max).mem_nhds hsR)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hΨ₁_P : ∀ s ∈ U₁, P.eval (Ψ₁ s) = Φ s := fun s hs => by
    dsimp [Ψ₁]; rw [dif_pos hs]
    exact (hg_for hs.1 hs.2.1).choose_spec.2.1 s ⟨by simp [hδs_pos], lt_trans hs.2.2 hYmax_gt⟩
  have hΨ₁_real : ∀ t : ℝ, 1 / (64 * L) < t → t < 3 * L → Ψ₁ (t : ℂ) = f_c (Φ (t : ℂ)) := fun t ht1 ht2 => by
    have htU : (t : ℂ) ∈ U₁ := ⟨by simpa using ht1, by simpa using ht2, by simp; linarith only [hL]⟩
    dsimp [Ψ₁]; rw [dif_pos htU]
    exact (hg_for htU.1 htU.2.1).choose_spec.2.2.1
  have hΨ₁_norm : ∀ s ∈ U₁, ‖Ψ₁ s‖ ≤ Real.exp K_p := fun s hs => by
    dsimp [Ψ₁]; rw [dif_pos hs]
    exact (hg_for hs.1 hs.2.1).choose_spec.2.2.2 s ⟨by simp [hδs_pos], lt_trans hs.2.2 hYmax_gt⟩
  have hagree_U0_U1 : Set.EqOn (f_c ∘ Φ) Ψ₁ (U₀ ∩ U₁) := by
    have hs_base : ((1 / 8 : ℝ) : ℂ) ∈ U₀ ∩ U₁ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
      · simp only [Complex.ofReal_re]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hL]
      · simp only [Complex.ofReal_re]; linarith only [hL]
      · simp only [Complex.ofReal_im, abs_zero]; linarith only [hL]
    exact eqOn_poly_lift_of_eq hA (isOpen_ball.inter hU₁_open)
      ((convex_ball (0 : ℂ) (7 / 16)).inter hU₁_conv).isPreconnected
      ((hfc_inv.2.1.mono (Metric.ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 1))).comp
        hΦ_diff.differentiableOn (fun s hs => hΦ_U0 hs.1))
      (hΨ₁_diff.mono inter_subset_right)
      (fun s hs => hfc_inv.2.2.2.1 _ (Metric.ball_subset_ball (by norm_num) (hΦ_U0 hs.1)))
      (fun s hs => hΨ₁_P s hs.2)
      hs_base (by dsimp; rw [hΨ₁_real (1 / 8) hs_base.2.1 hs_base.2.2.1])
  let Ψ : ℂ → ℂ := fun s => if s ∈ U₀ then f_c (Φ s) else Ψ₁ s
  have hΨ_on_U0 : ∀ s ∈ U₀, Ψ s = f_c (Φ s) := fun s hs => if_pos hs
  have hΨ_on_U1 : ∀ s ∈ U₁, Ψ s = Ψ₁ s := fun s hs => by
    dsimp [Ψ]; split_ifs with hs0
    · exact hagree_U0_U1 ⟨hs0, hs⟩
    · rfl
  have hBL_cov : Metric.ball (L : ℂ) L ⊆ U₀ ∪ U₁ := fun s hs => by
    by_cases hre : 1 / (64 * L) < s.re
    · right
      rw [mem_ball, dist_eq_norm] at hs
      have hsq : (s.re - L) ^ 2 + s.im ^ 2 < L ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [norm_nonneg (s - (L : ℂ)), hL_pos]) hs
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at h1
      have him_lt : |s.im| < 2 * L := by
        rw [abs_lt]; constructor <;> nlinarith only [hsq, sq_nonneg (s.re - L), hL_pos]
      refine ⟨hre, by nlinarith only [hsq, sq_nonneg s.im, hL_pos], him_lt⟩
    · left
      push Not at hre
      rw [mem_ball, dist_eq_norm] at hs
      have hsq : (s.re - L) ^ 2 + s.im ^ 2 < L ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [norm_nonneg (s - (L : ℂ)), hL_pos]) hs
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at h1
      have hnorm_sq : ‖s‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        have h2Ls : s.re ^ 2 + s.im ^ 2 < 2 * L * s.re := by linarith only [hsq]
        have h2L_le : 2 * L * s.re ≤ 1 / 32 := by
          have := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 2 * L)
          have hrew : 2 * L * (1 / (64 * L)) = 1 / 32 := by field_simp [hL_pos.ne']; norm_num
          rwa [hrew] at this
        linarith only [h2Ls, h2L_le]
      rw [mem_ball_zero_iff]
      have hlt14 : ‖s‖ < 1 / 4 := by nlinarith only [hnorm_sq, norm_nonneg s]
      linarith only [hlt14]
  have hD_cov : D ⊆ U₀ ∪ U₁ := Set.union_subset hBL_cov Set.subset_union_left
  refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΨ_on_U0 0 (mem_ball_self (by norm_num))]; simp [Φ, hfc_inv.2.2.1]
  · intro s hs
    rcases hD_cov hs with hs0 | hs1
    · have hev : Ψ =ᶠ[𝓝 s] f_c ∘ Φ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hs0) hΨ_on_U0
      have hd := ((hfc_inv.2.1.mono (Metric.ball_subset_ball (by norm_num))).comp hΦ_diff.differentiableOn hΦ_U0).differentiableAt
        (isOpen_ball.mem_nhds hs0)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : Ψ =ᶠ[𝓝 s] Ψ₁ := Filter.eventually_of_mem (hU₁_open.mem_nhds hs1) hΨ_on_U1
      exact ((hΨ₁_diff.differentiableAt (hU₁_open.mem_nhds hs1)).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro s hs
    rcases hD_cov hs with hs0 | hs1
    · rw [hΨ_on_U0 s hs0]; exact hfc_inv.2.2.2.1 _ (Metric.ball_subset_ball (by norm_num) (hΦ_U0 hs0))
    · rw [hΨ_on_U1 s hs1]; exact hΨ₁_P s hs1
  · intro t ht0 ht2L
    by_cases ht_sm : t < 7 / 16
    · have ht_U0 : (t : ℂ) ∈ U₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht_sm
      rw [hΨ_on_U0 (t : ℂ) ht_U0, hΦ_real t]
    · push Not at ht_sm
      have h1 : 1 / (64 * L) < t := by
        have : 1 / (64 * L) < 7 / 16 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hL]
        linarith only [this, ht_sm]
      have ht_U1 : (t : ℂ) ∈ U₁ := ⟨by simpa using h1, by simpa using lt_trans ht2L (by linarith only [hL]),
        by simp; linarith only [hL]⟩
      rw [hΨ_on_U1 (t : ℂ) ht_U1, hΨ₁_real t h1 (lt_trans ht2L (by linarith only [hL])), hΦ_real t]
  · intro s hs
    have hd_exp : 2 * Real.exp K_p < (d : ℝ) := by
      have h2 : (2 : ℝ) < Real.exp K_p := by linarith [Real.add_one_lt_exp (show K_p ≠ 0 by linarith only [hKp_ge10]), hKp_ge10]
      calc 2 * Real.exp K_p < Real.exp K_p * Real.exp K_p := mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
        _ = Real.exp (2 * K_p) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((10 : ℝ) ^ 8 * L ^ 2) := Real.exp_le_exp.mpr (by dsimp [K_p]; nlinarith only [hL])
        _ ≤ (d : ℝ) := hd_big
    rcases hBL_cov hs with hs0 | hs1
    · rw [hΨ_on_U0 s hs0]
      have hw : Φ s ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) (hΦ_U0 hs0)
      have hgr := (koebe_growth hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hw).2
      have hw_lt : ‖Φ s‖ < 7 / 8 := mem_ball_zero_iff.mp (hΦ_U0 hs0)
      have h56 : ‖Φ s‖ / (1 - ‖Φ s‖) ^ 2 ≤ 56 := by
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hw_lt]))]
        have hp : (1 / 8 : ℝ) ^ 2 ≤ (1 - ‖Φ s‖) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hw_lt]) 2
        nlinarith only [hp, hw_lt, norm_nonneg (Φ s)]
      have h56_lt : (56 : ℝ) < Real.exp K_p := by
        have : (56 : ℝ) < Real.exp 10 := by linarith [exp_ten_ge_20000]
        exact lt_of_lt_of_le this (Real.exp_le_exp.mpr (by linarith only [hKp_ge10]))
      linarith only [hgr, h56, h56_lt, hd_exp]
    · rw [hΨ_on_U1 s hs1]
      have h1 := hΨ₁_norm s hs1
      linarith only [h1, hd_exp]

end DualSmale.Step5a
end
