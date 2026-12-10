import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5bThreeCircles1

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

set_option maxHeartbeats 2400000 in
lemma microscopic_origin_bounds
    {d : ℕ} (hd2 : 2 ≤ d) {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    {f_c : ℂ → ℂ} {A_d : ℂ} (hA : ‖A_d‖ = 1)
    (hfc_inv : IsFirstInverseBranch (criticalPolynomial c) f_c 1) :
    let P := criticalPolynomial c
    (∀ w ∈ Metric.ball (0 : ℂ) (3 / 16), ‖P.eval w‖ < 3 / 4 ∧ 1 / 4 < ‖P.eval w - A_d‖ ∧ ‖P.eval w - A_d‖ < 7 / 4) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 8), ‖P.derivative.eval w‖ ≤ 24) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 10), ‖P.derivative.derivative.eval w‖ ≤ 960) := by
  intro P
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd2 c hc_ne
  have hfc_inj : InjOn f_c (Metric.ball (0 : ℂ) 1) := fun w₁ hw₁ w₂ hw₂ heq => by
    rw [← hfc_inv.2.2.2.1 w₁ hw₁, ← hfc_inv.2.2.2.1 w₂ hw₂, heq]
  have hdf0 : deriv f_c 0 = 1 := by
    have h0_in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h1 := (P.hasDerivAt (f_c 0)).comp (0 : ℂ) ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds h0_in)).hasDerivAt)
    have h2 : HasDerivAt (fun u => P.eval (f_c u)) 1 (0 : ℂ) :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_in) hfc_inv.2.2.2.1)
    have hmul : P.derivative.eval (f_c 0) * deriv f_c 0 = 1 := by simpa [Function.comp_def] using h1.unique h2
    rwa [hfc_inv.2.2.1, hP_norm.2.2, one_mul] at hmul
  have hsub34 : Metric.ball (0 : ℂ) (3 / 4) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hk4 := koebe_quarter_general (by norm_num : (0 : ℝ) < 3 / 4)
    (hfc_inv.2.1.mono hsub34) (hfc_inj.mono hsub34)
  rw [hfc_inv.2.2.1, hdf0, norm_one, mul_one, show (3 / 4 : ℝ) / 4 = 3 / 16 by norm_num] at hk4
  have hball_3_16 : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 16),
      ‖P.eval w‖ < 3 / 4 ∧ 1 / 4 < ‖P.eval w - A_d‖ ∧ ‖P.eval w - A_d‖ < 7 / 4 := by
    intro w hw
    obtain ⟨u, hu_34, rfl⟩ := hk4 hw
    rw [hfc_inv.2.2.2.1 u (hsub34 hu_34)]
    have hu_lt : ‖u‖ < 3 / 4 := mem_ball_zero_iff.mp hu_34
    have hlo : 1 / 4 < ‖u - A_d‖ := by
      have htri : ‖A_d‖ ≤ ‖u - A_d‖ + ‖u‖ := by
        calc ‖A_d‖ = ‖(A_d - u) + u‖ := by ring_nf
          _ ≤ ‖A_d - u‖ + ‖u‖ := norm_add_le _ _
          _ = ‖u - A_d‖ + ‖u‖ := by rw [norm_sub_rev]
      rw [hA] at htri; linarith only [htri, hu_lt]
    have hhi : ‖u - A_d‖ < 7 / 4 := by
      calc ‖u - A_d‖ ≤ ‖u‖ + ‖A_d‖ := norm_sub_le _ _
        _ < 3 / 4 + 1 := by rw [hA]; linarith only [hu_lt]
        _ = 7 / 4 := by norm_num
    exact ⟨hu_lt, hlo, hhi⟩
  have hP'_24 : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 8), ‖P.derivative.eval w‖ ≤ 24 := by
    intro w hw
    have hw_le : ‖w‖ ≤ 1 / 8 := mem_closedBall_zero_iff.mp hw
    have hdc : DiffContOnCl ℂ (fun u => P.eval u) (Metric.ball w (1 / 32)) :=
      P.differentiable.differentiableOn.diffContOnCl
    have hsph : ∀ u ∈ Metric.sphere w (1 / 32), ‖P.eval u‖ ≤ 3 / 4 := fun u hu => by
      have hur : ‖u - w‖ = 1 / 32 := by simpa [mem_sphere, dist_eq_norm] using hu
      have hu_in : u ∈ Metric.ball (0 : ℂ) (3 / 16) := by
        rw [mem_ball_zero_iff]
        calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
          _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
          _ < 3 / 16 := by linarith only [hur, hw_le]
      exact (hball_3_16 u hu_in).1.le
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 32) hdc hsph
    rw [(P.hasDerivAt w).deriv] at hc
    norm_num at hc
    exact hc
  have hP''_960 : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 10), ‖P.derivative.derivative.eval w‖ ≤ 960 := by
    intro w hw
    have hw_le : ‖w‖ ≤ 1 / 10 := mem_closedBall_zero_iff.mp hw
    have hdc : DiffContOnCl ℂ (fun u => P.derivative.eval u) (Metric.ball w (1 / 40)) :=
      P.derivative.differentiable.differentiableOn.diffContOnCl
    have hsph : ∀ u ∈ Metric.sphere w (1 / 40), ‖P.derivative.eval u‖ ≤ 24 := fun u hu => by
      have hur : ‖u - w‖ = 1 / 40 := by simpa [mem_sphere, dist_eq_norm] using hu
      apply hP'_24
      rw [mem_closedBall_zero_iff]
      calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 / 8 := by linarith only [hur, hw_le]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 40) hdc hsph
    rw [(P.derivative.hasDerivAt w).deriv] at hc
    norm_num at hc
    exact hc
  exact ⟨hball_3_16, hP'_24, hP''_960⟩

set_option maxHeartbeats 3200000 in
lemma microscopic_sixtieth_bound
    {d : ℕ} (hd2 : 2 ≤ d) {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    {f_c : ℂ → ℂ} {A_d : ℂ} (hA : ‖A_d‖ = 1)
    (hfc_inv : IsFirstInverseBranch (criticalPolynomial c) f_c 1)
    {S r_d : ℝ} (hS : (10 : ℝ) ^ 10 ≤ S)
    {b_d : ℂ} {w₁ w₂ : ℂ → ℝ}
    (hr_Ioo : r_d ∈ Set.Ioo (1 - 2 * Real.exp (-S)) (1 - Real.exp (-S)))
    (hbd_norm : ‖b_d‖ ≤ 4 * Real.exp (-S))
    (hP_bd : (criticalPolynomial c).eval b_d = ((1 - r_d : ℝ) : ℂ) * A_d)
    (hw₁_def : ∀ w : ℂ, w₁ w = logPos (‖(criticalPolynomial c).eval w - A_d‖ / r_d))
    (hw₁_ph : IsSubharmonicPhase w₁ b_d (1 / 9))
    (hw₂_ph : IsSubharmonicPhase w₂ b_d (1 / 9))
    (hdisj : ∀ w ∈ Metric.ball b_d (1 / 9), w₁ w * w₂ w = 0)
    (hJ_bounds : ∀ R : ℝ, 0 < R → R < 1 / 9 →
      ((Real.pi / 2) ^ 2 * (1 - 68 * Real.exp (-S))) * R ^ 4 ≤
        dirichletEnergy w₁ b_d R * dirichletEnergy w₂ b_d R ∧
      dirichletEnergy w₁ b_d R * dirichletEnergy w₂ b_d R ≤
        ((Real.pi / 2) ^ 2 * (1 + 10000 * Real.exp (-S / 36))) * R ^ 4) :
    (dirichletEnergy w₁ b_d (1 / 20) ≤ 300 ∧ (10 : ℝ)⁻¹ ^ 9 ≤ dirichletEnergy w₂ b_d (1 / 20)) ∧
    (∀ w : ℂ, ‖w‖ ≤ 1 / 60 →
      ‖(criticalPolynomial c).eval w - A_d * (1 - Complex.exp (-w / A_d))‖ ≤
        Real.exp (-S / 1000)) := by
  set P := criticalPolynomial c
  set δ := Real.exp (-S)
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd2 c hc_ne
  have hA_ne : A_d ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
  have hT36_small : Real.exp (-S / 36) ≤ 1 / 1000000 := by
    have h2 : (2 : ℝ) ≤ Real.exp (S / 720) := by linarith [Real.add_one_le_exp (S / 720)]
    have hpow := pow_le_pow_left₀ (by norm_num) h2 20
    have hexp20 : (Real.exp (S / 720)) ^ 20 = Real.exp (S / 36) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp20] at hpow
    have h10 : (1000000 : ℝ) ≤ Real.exp (S / 36) := by norm_num at hpow; linarith only [hpow]
    rw [show -S / 36 = -(S / 36) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h10)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le_T36 : δ ≤ Real.exp (-S / 36) := Real.exp_le_exp.mpr (by linarith only [hS])
  have hδ_lt : δ ≤ 1 / 1000000 := hδ_le_T36.trans hT36_small
  have hrd_pos : 0 < r_d := by linarith only [hr_Ioo.1, hδ_lt]
  have hrd_le1 : r_d ≤ 1 := by linarith only [hr_Ioo.2, hδ_pos]
  obtain ⟨hball_3_16, hP'_24, hP''_960⟩ := microscopic_origin_bounds hd2 hc_ne hA hfc_inv
  have hball_bd_sub : Metric.ball b_d (1 / 9) ⊆ Metric.closedBall (0 : ℂ) (1 / 8) := fun w hw => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖w - b_d‖ < 1 / 9 := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - b_d) + b_d‖ := by ring_nf
      _ ≤ ‖w - b_d‖ + ‖b_d‖ := norm_add_le _ _
      _ ≤ 1 / 8 := by linarith only [h1, hbd_norm, hδ_lt]
  have hball_bd_316 : Metric.ball b_d (1 / 9) ⊆ Metric.ball (0 : ℂ) (3 / 16) :=
    hball_bd_sub.trans (closedBall_subset_ball (by norm_num))
  have hneg_rdA_ne : -(r_d : ℂ) * A_d ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hrd_pos.ne')) hA_ne
  let g_log : ℂ → ℂ := fun w => (P.eval w - A_d) / (-(r_d : ℂ) * A_d)
  have hg_log_bd : g_log b_d = 1 := by
    dsimp [g_log]; rw [hP_bd]
    have : ((1 - r_d : ℝ) : ℂ) * A_d - A_d = -(r_d : ℂ) * A_d := by push_cast; ring
    rw [this, div_self hneg_rdA_ne]
  have hg_log_nz : ∀ w ∈ Metric.ball b_d (1 / 9), g_log w ≠ 0 := fun w hw => by
    dsimp [g_log]
    refine div_ne_zero (norm_ne_zero_iff.mp ?_) hneg_rdA_ne
    have hlo := (hball_3_16 w (hball_bd_316 hw)).2.1
    linarith only [hlo]
  obtain ⟨L₁, hL₁_d, hL₁_bd, hL₁_exp⟩ := exists_holomorphic_log_on_ball
    (by norm_num : (0 : ℝ) < 1 / 9) (mem_ball_self (by norm_num))
    (g := g_log)
    ((P.differentiable.differentiableOn.sub (differentiableOn_const A_d)).div_const _)
    hg_log_nz (by rw [Complex.exp_zero, hg_log_bd])
  have hL₁_re_eq : ∀ w ∈ Metric.ball b_d (1 / 9),
      (L₁ w).re = Real.log (‖P.eval w - A_d‖ / r_d) := fun w hw => by
    have h1 := congrArg norm (hL₁_exp w hw)
    rw [Complex.norm_exp] at h1
    dsimp [g_log] at h1
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le, hA, mul_one] at h1
    rw [← h1, Real.log_exp]
  have hw₁_eq_L₁ : ∀ w ∈ Metric.ball b_d (1 / 9), w₁ w = max (L₁ w).re 0 := fun w hw => by
    rw [hw₁_def w, hL₁_re_eq w hw]; unfold logPos; exact max_comm _ _
  have hdL₁_eq : ∀ w ∈ Metric.ball b_d (1 / 9), deriv L₁ w = P.derivative.eval w / (P.eval w - A_d) := by
    intro w hw
    have hL₁_at := (hL₁_d.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp_at : HasDerivAt (fun u => Complex.exp (L₁ u)) (Complex.exp (L₁ w) * deriv L₁ w) w := by
      simpa [mul_comm] using hL₁_at.cexp
    have hg_at : HasDerivAt g_log (P.derivative.eval w / (-(r_d : ℂ) * A_d)) w :=
      ((P.hasDerivAt w).sub_const A_d).div_const _
    have heq_d := (hexp_at.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu => (hL₁_exp u hu).symm)).unique hg_at
    rw [hL₁_exp w hw] at heq_d
    dsimp [g_log] at heq_d
    have hP_nz : P.eval w - A_d ≠ 0 := norm_ne_zero_iff.mp (by linarith only [(hball_3_16 w (hball_bd_316 hw)).2.1])
    exact mul_left_cancel₀ (div_ne_zero hP_nz hneg_rdA_ne) (heq_d.trans (by field_simp [hP_nz, hneg_rdA_ne]))
  have hdL₁_96 : ∀ w ∈ Metric.ball b_d (1 / 9), ‖deriv L₁ w‖ ≤ 96 := fun w hw => by
    rw [hdL₁_eq w hw, norm_div]
    have h1 := hP'_24 w (hball_bd_sub hw)
    have h2 := (hball_3_16 w (hball_bd_316 hw)).2.1
    rw [div_le_iff₀ (by linarith only [h2])]
    linarith only [h1, h2]
  have hde_w₁_le : ∀ r : ℝ, 0 < r → r ≤ 1 / 12 → dirichletEnergy w₁ b_d r ≤ 2 * Real.pi * 96 ^ 2 * r ^ 2 := by
    intro r hr0 hr_le
    have hpt_grad : ∀ w ∈ Metric.ball b_d (1 / 9), phaseGradSq w₁ w ≤ 96 ^ 2 := fun w hw => by
      unfold phaseGradSq
      split_ifs with hpos
      · have hpos' : 0 < (L₁ w).re := by
          rw [hw₁_eq_L₁ w hw] at hpos
          exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
        let U_p : Set ℂ := {u ∈ Metric.ball b_d (1 / 9) | 0 < (L₁ u).re}
        have hUp_open : IsOpen U_p := by
          have h1 : IsOpen (Metric.ball b_d (1 / 9) ∩ (fun u => (L₁ u).re) ⁻¹' Set.Ioi (0 : ℝ)) :=
            (Complex.continuous_re.comp_continuousOn hL₁_d.continuousOn).isOpen_inter_preimage isOpen_ball isOpen_Ioi
          convert h1 using 1; ext u; simp [U_p]
        have hev : w₁ =ᶠ[𝓝 w] fun u => (L₁ u).re :=
          Filter.eventually_of_mem (hUp_open.mem_nhds ⟨hw, hpos'⟩) fun u hu => by
            rw [hw₁_eq_L₁ u hu.1, max_eq_left hu.2.le]
        have hg_eq : gradSqReal w₁ w = gradSqReal (fun u => (L₁ u).re) w := by
          simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
        rw [hg_eq, ((re_holomorphic_grad_and_laplacian isOpen_ball hL₁_d).2 w hw).2.2.1]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdL₁_96 w hw) 2
      · norm_num
    have hced_le : ∀ ρ ∈ Set.Icc (0 : ℝ) r, circleEnergyDensity w₁ b_d ρ ≤ 2 * Real.pi * 96 ^ 2 * r := by
      intro ρ hρ
      unfold circleEnergyDensity
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hint_ρ : IntervalIntegrable (fun θ : ℝ => phaseGradSq w₁ (b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) := by
        rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
        · simp only [Complex.ofReal_zero, zero_mul, add_zero]; exact intervalIntegrable_const
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi_nn]
          let U_p : Set ℝ := {θ : ℝ | 0 < w₁ (b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))}
          have hUp_open : IsOpen U_p :=
            isOpen_lt continuous_const (hw₁_ph.continuousOn.comp_continuous (by fun_prop) fun θ => by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              linarith only [hρ.2, hr_le])
          have hg_c : Continuous (fun θ : ℝ => ‖deriv L₁ (b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
            have hd_c : ContinuousOn (deriv L₁) (Metric.ball b_d (1 / 9)) :=
              (hL₁_d.analyticOnNhd isOpen_ball).deriv.continuousOn
            exact (hd_c.comp_continuous (by fun_prop) fun θ => by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              linarith only [hρ.2, hr_le]).norm.pow 2
          have hind_eq : (fun θ : ℝ => phaseGradSq w₁ (b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
              U_p.indicator (fun θ => ‖deriv L₁ (b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
            ext θ
            set z := b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            have hz : z ∈ Metric.ball b_d (1 / 9) := by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              linarith only [hρ.2, hr_le]
            by_cases hθ : θ ∈ U_p
            · rw [Set.indicator_of_mem hθ]
              have hpos : 0 < w₁ z := hθ
              unfold phaseGradSq
              split_ifs
              have hpos' : 0 < (L₁ z).re := by
                rw [hw₁_eq_L₁ z hz] at hpos; exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
              let W_p : Set ℂ := {u ∈ Metric.ball b_d (1 / 9) | 0 < (L₁ u).re}
              have hWp_open : IsOpen W_p := by
                have h1 : IsOpen (Metric.ball b_d (1 / 9) ∩ (fun u => (L₁ u).re) ⁻¹' Set.Ioi (0 : ℝ)) :=
                  (Complex.continuous_re.comp_continuousOn hL₁_d.continuousOn).isOpen_inter_preimage isOpen_ball isOpen_Ioi
                convert h1 using 1; ext u; simp [W_p]
              have hev : w₁ =ᶠ[𝓝 z] fun u => (L₁ u).re :=
                Filter.eventually_of_mem (hWp_open.mem_nhds ⟨hz, hpos'⟩) fun u hu => by
                  rw [hw₁_eq_L₁ u hu.1, max_eq_left hu.2.le]
              have hg_eq : gradSqReal w₁ z = gradSqReal (fun u => (L₁ u).re) z := by
                simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
              rw [hg_eq, ((re_holomorphic_grad_and_laplacian isOpen_ball hL₁_d).2 z hz).2.2.1]
            · rw [Set.indicator_of_notMem hθ]
              unfold phaseGradSq
              split_ifs with hp
              · exact False.elim (hθ hp)
              · rfl
          rw [hind_eq]
          exact (hg_c.integrableOn_Ioc).indicator hUp_open.measurableSet
      have hm := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        hint_ρ (intervalIntegrable_const (μ := volume)) fun θ _ =>
          hpt_grad _ (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
            linarith only [hρ.2, hr_le])
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          phaseGradSq w₁ (b_d + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => phaseGradSq_nonneg _ _
      have hmul := mul_le_mul hρ.2 hm hnn hr0.le
      linarith only [hmul, show r * (2 * Real.pi * 96 ^ 2) = 2 * Real.pi * 96 ^ 2 * r by ring]
    unfold dirichletEnergy
    have hint_all := (hw₁_ph.reg_tendsto_all hr0 (by linarith only [hr_le] : r < 1 / 9)).2.2.2.2
    have hm := intervalIntegral.integral_mono_on hr0.le hint_all (intervalIntegrable_const (μ := volume)) hced_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    have hmr : r * (2 * Real.pi * 96 ^ 2 * r) = 2 * Real.pi * 96 ^ 2 * r ^ 2 := by ring
    rwa [hmr] at hm
  have hde_1_20 : dirichletEnergy w₁ b_d (1 / 20) ≤ 300 := by
    have h1 := hde_w₁_le (1 / 20) (by norm_num) (by norm_num)
    have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    nlinarith only [h1, hpi4]
  have hde_w₂_1_20 : (10 : ℝ)⁻¹ ^ 9 ≤ dirichletEnergy w₂ b_d (1 / 20) := by
    have hlo := (hJ_bounds (1 / 20) (by norm_num) (by norm_num)).1
    have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hpi_sq : (9 / 4 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith only [hpi3]
    have hprod_ge : (10 : ℝ)⁻¹ ^ 6 ≤ dirichletEnergy w₁ b_d (1 / 20) * dirichletEnergy w₂ b_d (1 / 20) := by
      have hm := mul_le_mul hpi_sq (by linarith only [hδ_lt] : (1 / 2 : ℝ) ≤ 1 - 68 * δ) (by norm_num) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ 4)
      exact (by norm_num : (10 : ℝ)⁻¹ ^ 6 ≤ (9 / 4) * (1 / 2) * (1 / 20 : ℝ) ^ 4).trans (hm2.trans hlo)
    have hw₂_nn : 0 ≤ dirichletEnergy w₂ b_d (1 / 20) := hw₂_ph.dirichletEnergy_nonneg (by norm_num)
    have hm3 := mul_le_mul_of_nonneg_right hde_1_20 hw₂_nn
    nlinarith only [hprod_ge, hm3]
  refine ⟨⟨hde_1_20, hde_w₂_1_20⟩, ?_⟩
  have hP'bd_near1 : ‖P.derivative.eval b_d - 1‖ ≤ 3840 * δ := by
    let g : ℝ → ℂ := fun t => P.derivative.eval ((t : ℂ) * b_d)
    have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (P.derivative.derivative.eval ((t : ℂ) * b_d) * b_d) (Set.Icc 0 1) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * b_d) b_d t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const b_d
      exact ((P.derivative.hasDerivAt _).comp t h1).hasDerivWithinAt
    have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖P.derivative.derivative.eval ((t : ℂ) * b_d) * b_d‖ ≤ 960 * ‖b_d‖ := by
      intro t ht
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right (hP''_960 _ ?_) (norm_nonneg b_d)
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖b_d‖ ≤ 1 * ‖b_d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg b_d)
        _ ≤ 1 / 10 := by linarith only [hbd_norm, hδ_lt]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t => P.derivative.derivative.eval ((t : ℂ) * b_d) * b_d)
      (s := Set.Icc 0 1) (C := 960 * ‖b_d‖)
      hg_d hg_bd (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hg0 : g 0 = 1 := by simp [g, hP_norm.2.2]
    have hg1 : g 1 = P.derivative.eval b_d := by simp [g]
    rw [hg1, hg0] at hmvt; norm_num at hmvt
    linarith only [hmvt, hbd_norm]
  have hdL₁_bd_near : ‖deriv L₁ b_d - (-1 / A_d)‖ ≤ 8000 * δ := by
    rw [hdL₁_eq b_d (mem_ball_self (by norm_num)), hP_bd]
    have hsub : ((1 - r_d : ℝ) : ℂ) * A_d - A_d = -(r_d : ℂ) * A_d := by push_cast; ring
    have halg : P.derivative.eval b_d / (-(r_d : ℂ) * A_d) - (-1 / A_d) =
        ((r_d : ℂ) - P.derivative.eval b_d) / ((r_d : ℂ) * A_d) := by
      field_simp [hA_ne, Complex.ofReal_ne_zero.mpr hrd_pos.ne']; ring
    rw [hsub, halg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le, hA, mul_one]
    have hrd_ge_half : (1 / 2 : ℝ) ≤ r_d := by linarith only [hr_Ioo.1, hδ_lt]
    have hnum : ‖(r_d : ℂ) - P.derivative.eval b_d‖ ≤ 4000 * δ := by
      calc ‖(r_d : ℂ) - P.derivative.eval b_d‖
          = ‖((r_d - 1 : ℝ) : ℂ) - (P.derivative.eval b_d - 1)‖ := by push_cast; ring_nf
        _ ≤ ‖((r_d - 1 : ℝ) : ℂ)‖ + ‖P.derivative.eval b_d - 1‖ := norm_sub_le _ _
        _ = |r_d - 1| + ‖P.derivative.eval b_d - 1‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * δ + 3840 * δ := by
            have habs : |r_d - 1| ≤ 2 * δ := abs_le.mpr ⟨by linarith only [hr_Ioo.1], by linarith only [hr_Ioo.2, hδ_pos]⟩
            linarith only [habs, hP'bd_near1]
        _ ≤ 4000 * δ := by linarith only [hδ_pos]
    rw [div_le_iff₀ hrd_pos]
    nlinarith only [hnum, hrd_ge_half, hδ_pos]
  have hL₁_an : AnalyticOnNhd ℂ L₁ (Metric.ball b_d (1 / 9)) := hL₁_d.analyticOnNhd isOpen_ball
  have hd2L₁_19200 : ∀ u ∈ Metric.closedBall b_d (1 / 15), ‖deriv (deriv L₁) u‖ ≤ 19200 := by
    intro u hu
    have hur : ‖u - b_d‖ ≤ 1 / 15 := by simpa [mem_closedBall, dist_eq_norm] using hu
    have hsub : Metric.closedBall u (1 / 200) ⊆ Metric.ball b_d (1 / 9) := fun v hv => by
      rw [mem_closedBall, dist_eq_norm] at hv
      rw [mem_ball, dist_eq_norm]
      calc ‖v - b_d‖ = ‖(v - u) + (u - b_d)‖ := by ring_nf
        _ ≤ ‖v - u‖ + ‖u - b_d‖ := norm_add_le _ _
        _ < 1 / 9 := by linarith only [hv, hur]
    have hd1_d : DifferentiableOn ℂ (deriv L₁) (Metric.ball b_d (1 / 9)) := hL₁_an.deriv.differentiableOn
    have hdc : DiffContOnCl ℂ (deriv L₁) (Metric.ball u (1 / 200)) :=
      ⟨hd1_d.mono (ball_subset_closedBall.trans hsub),
        (hd1_d.mono hsub).continuousOn.mono closure_ball_subset_closedBall⟩
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 200) hdc
      (fun v hv => hdL₁_96 v (hsub (sphere_subset_closedBall hv)))
    norm_num at hc; exact hc
  set s₁ : ℝ := 1 / 10000
  set s₂ : ℝ := 1 / 12
  set w_star : ℂ := b_d - ((1 / 3000 : ℝ) : ℂ) * A_d
  set r_star : ℝ := 1 / 12000
  have hwstar_dist : ‖w_star - b_d‖ = 1 / 3000 := by
    dsimp [w_star]
    rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hA, mul_one]
  have hcb_w_sub : Metric.closedBall w_star r_star ⊆ Metric.ball b_d s₂ := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - b_d‖ = ‖(w - w_star) + (w_star - b_d)‖ := by ring_nf
      _ ≤ ‖w - w_star‖ + ‖w_star - b_d‖ := norm_add_le _ _
      _ < s₂ := by dsimp [r_star, s₂] at hw ⊢; linarith only [hw, hwstar_dist]
  have hsub_ann : ∀ w ∈ Metric.ball w_star r_star, 2 * s₁ < ‖w - b_d‖ := by
    intro w hw
    have h1 : ‖w - w_star‖ < r_star := by simpa [mem_ball, dist_eq_norm] using hw
    have htri : ‖w_star - b_d‖ ≤ ‖w - b_d‖ + ‖w - w_star‖ := by
      calc ‖w_star - b_d‖ = ‖(w - b_d) - (w - w_star)‖ := by ring_nf
        _ ≤ ‖w - b_d‖ + ‖w - w_star‖ := norm_sub_le _ _
    dsimp [s₁, r_star] at h1 ⊢
    linarith only [h1, htri, hwstar_dist]
  have hL₁_pos_sub : ∀ w ∈ Metric.ball w_star r_star, (1 / 24000 : ℝ) ≤ (L₁ w).re := by
    intro w hw
    have hw_lt : ‖w - w_star‖ < 1 / 12000 := by simpa [mem_ball, dist_eq_norm, r_star] using hw
    have hwb_lt : ‖w - b_d‖ < 5 / 12000 := by
      calc ‖w - b_d‖ = ‖(w - w_star) + (w_star - b_d)‖ := by ring_nf
        _ ≤ ‖w - w_star‖ + ‖w_star - b_d‖ := norm_add_le _ _
        _ < 5 / 12000 := by linarith only [hw_lt, hwstar_dist]
    let Φ : ℝ → ℂ := fun t => L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d) * ((t : ℂ) * (w - b_d))
    have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, b_d + (t : ℂ) * (w - b_d) ∈ Metric.closedBall b_d (5 / 12000) := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hwb_lt.le
    have hΦ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt Φ ((deriv L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d)) * (w - b_d)) (Set.Icc 0 1) t := by
      intro t ht
      have hu_B : b_d + (t : ℂ) * (w - b_d) ∈ Metric.ball b_d (1 / 9) :=
        (closedBall_subset_ball (by norm_num : (5 / 12000 : ℝ) < 1 / 9)) (hseg_in t ht)
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (w - b_d)) (w - b_d) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - b_d)
      have h1 := ((hL₁_d.differentiableAt (isOpen_ball.mem_nhds hu_B)).hasDerivAt.comp t (hlin.const_add b_d))
      have h2 := hlin.const_mul (-1 / A_d)
      exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
    have hΦ'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(deriv L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d)) * (w - b_d)‖ ≤ 5 / 24000 := by
      intro t ht
      set u := b_d + (t : ℂ) * (w - b_d)
      have hur : ‖u - b_d‖ ≤ 5 / 12000 := by
        rw [← dist_eq_norm, ← mem_closedBall]
        exact hseg_in t ht
      let ψ : ℝ → ℂ := fun s => deriv L₁ (b_d + (s : ℂ) * (u - b_d))
      have hψ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt ψ (deriv (deriv L₁) (b_d + (s : ℂ) * (u - b_d)) * (u - b_d)) (Set.Icc 0 1) s := by
        intro s hs
        have hv_B : b_d + (s : ℂ) * (u - b_d) ∈ Metric.ball b_d (1 / 9) := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          have := mul_le_of_le_one_left (norm_nonneg (u - b_d)) hs.2
          linarith only [this, hur]
        have hlin : HasDerivAt (fun τ : ℝ => b_d + (τ : ℂ) * (u - b_d)) (u - b_d) s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (u - b_d)).const_add b_d
        exact (((hL₁_an.deriv _ hv_B).differentiableAt.hasDerivAt).comp s hlin).hasDerivWithinAt
      have hd2_960 : ∀ v ∈ Metric.closedBall b_d (5 / 12000), ‖deriv (deriv L₁) v‖ ≤ 960 := by
        intro v hv
        have hvr : ‖v - b_d‖ ≤ 5 / 12000 := by simpa [mem_closedBall, dist_eq_norm] using hv
        have hsub : Metric.closedBall v (1 / 10) ⊆ Metric.ball b_d (1 / 9) := fun y hy => by
          rw [mem_closedBall, dist_eq_norm] at hy; rw [mem_ball, dist_eq_norm]
          calc ‖y - b_d‖ = ‖(y - v) + (v - b_d)‖ := by ring_nf
            _ ≤ ‖y - v‖ + ‖v - b_d‖ := norm_add_le _ _
            _ < 1 / 9 := by linarith only [hy, hvr]
        have hd1_d : DifferentiableOn ℂ (deriv L₁) (Metric.ball b_d (1 / 9)) := hL₁_an.deriv.differentiableOn
        have hdc : DiffContOnCl ℂ (deriv L₁) (Metric.ball v (1 / 10)) :=
          ⟨hd1_d.mono (ball_subset_closedBall.trans hsub),
            (hd1_d.mono hsub).continuousOn.mono closure_ball_subset_closedBall⟩
        have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 10) hdc
          (fun y hy => hdL₁_96 y (hsub (sphere_subset_closedBall hy)))
        norm_num at hc; exact hc
      have hψ_bd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖deriv (deriv L₁) (b_d + (s : ℂ) * (u - b_d)) * (u - b_d)‖ ≤ 960 * (5 / 12000) := by
        intro s hs
        rw [norm_mul]
        refine mul_le_mul (hd2_960 _ ?_) hur (norm_nonneg _) (by norm_num)
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have := mul_le_of_le_one_left (norm_nonneg (u - b_d)) hs.2
        linarith only [this, hur]
      have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := fun s => deriv (deriv L₁) (b_d + (s : ℂ) * (u - b_d)) * (u - b_d))
        (s := Set.Icc 0 1) (C := 960 * (5 / 12000))
        hψ_d hψ_bd2 (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hψ0 : ψ 0 = deriv L₁ b_d := by simp [ψ]
      have hψ1 : ψ 1 = deriv L₁ u := by simp [ψ]
      rw [hψ1, hψ0] at hm2; norm_num at hm2
      have hdiff_half : ‖deriv L₁ u - (-1 / A_d)‖ ≤ 1 / 2 := by
        calc ‖deriv L₁ u - (-1 / A_d)‖
            = ‖(deriv L₁ u - deriv L₁ b_d) + (deriv L₁ b_d - (-1 / A_d))‖ := by ring_nf
          _ ≤ ‖deriv L₁ u - deriv L₁ b_d‖ + ‖deriv L₁ b_d - (-1 / A_d)‖ := norm_add_le _ _
          _ ≤ 1 / 2 := by linarith only [hm2, hdL₁_bd_near, hδ_lt]
      rw [norm_mul]
      calc ‖deriv L₁ u - (-1 / A_d)‖ * ‖w - b_d‖
          ≤ (1 / 2) * (5 / 12000) := mul_le_mul hdiff_half hwb_lt.le (norm_nonneg _) (by norm_num)
        _ = 5 / 24000 := by norm_num
    have hmΦ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Φ) (f' := fun t => (deriv L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d)) * (w - b_d))
      (s := Set.Icc 0 1) (C := 5 / 24000)
      hΦ_d hΦ'_bd (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hΦ0 : Φ 0 = 0 := by simp [Φ, hL₁_bd]
    have hΦ1 : Φ 1 = L₁ w - (-1 / A_d) * (w - b_d) := by simp [Φ]
    rw [hΦ1, hΦ0, sub_zero, sub_zero, norm_one, mul_one] at hmΦ
    have hre_lin : (6 / 24000 : ℝ) ≤ ((-1 / A_d) * (w - b_d)).re := by
      have hid : (-1 / A_d) * (w - b_d) = ((1 / 3000 : ℝ) : ℂ) - (w - w_star) / A_d := by
        dsimp [w_star]; field_simp [hA_ne]; ring
      rw [hid, Complex.sub_re, Complex.ofReal_re]
      have h1 : |((w - w_star) / A_d).re| ≤ 1 / 12000 := by
        calc |((w - w_star) / A_d).re| ≤ ‖(w - w_star) / A_d‖ := Complex.abs_re_le_norm _
          _ = ‖w - w_star‖ := by rw [norm_div, hA, div_one]
          _ ≤ 1 / 12000 := hw_lt.le
      linarith only [(abs_le.mp h1).2]
    have hre_err : |(L₁ w - (-1 / A_d) * (w - b_d)).re| ≤ 5 / 24000 :=
      (Complex.abs_re_le_norm _).trans hmΦ
    have hsub_re : (L₁ w - (-1 / A_d) * (w - b_d)).re = (L₁ w).re - ((-1 / A_d) * (w - b_d)).re :=
      Complex.sub_re _ _
    linarith only [(abs_le.mp hre_err).1, hre_lin, hsub_re]
  have h0_in_s₁ : (0 : ℂ) ∈ Metric.ball b_d s₁ := by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; dsimp [s₁]; linarith only [hbd_norm, hδ_lt]
  have hw₁_0_pos : 0 < w₁ 0 := by
    rw [hw₁_def 0, hP_norm.2.1, zero_sub, norm_neg, hA]
    unfold logPos
    exact lt_max_of_lt_right (Real.log_pos ((one_lt_div hrd_pos).mpr (by linarith only [hr_Ioo.2, hδ_pos])))
  have hI_prod_20000 : 0 < dirichletEnergy w₁ b_d (s₁ / 2) * dirichletEnergy w₂ b_d (s₁ / 2) := by
    have hlo := (hJ_bounds (s₁ / 2) (by dsimp [s₁]; norm_num) (by dsimp [s₁]; norm_num)).1
    have hpos_l : 0 < ((Real.pi / 2) ^ 2 * (1 - 68 * δ)) * (s₁ / 2) ^ 4 :=
      mul_pos (mul_pos (sq_pos_of_pos (half_pos Real.pi_pos)) (by linarith only [hδ_lt]))
        (pow_pos (by dsimp [s₁]; norm_num) 4)
    exact lt_of_lt_of_le hpos_l hlo
  have hI₁_s₁_half : 0 < dirichletEnergy w₁ b_d (s₁ / 2) := by
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (hw₁_ph.dirichletEnergy_nonneg (by dsimp [s₁]; norm_num))
    rw [h0, zero_mul] at hI_prod_20000; exact lt_irrefl 0 hI_prod_20000
  have hI₂_s₁_half : 0 < dirichletEnergy w₂ b_d (s₁ / 2) := by
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (hw₂_ph.dirichletEnergy_nonneg (by dsimp [s₁]; norm_num))
    rw [h0, mul_zero] at hI_prod_20000; exact lt_irrefl 0 hI_prod_20000
  have hI₁_s₁ : 0 < dirichletEnergy w₁ b_d s₁ :=
    lt_of_lt_of_le hI₁_s₁_half (hw₁_ph.dirichletEnergy_mono (by dsimp [s₁]; norm_num)
      (by dsimp [s₁]; norm_num) (by dsimp [s₁]; norm_num))
  have hI₂_s₁ : 0 < dirichletEnergy w₂ b_d s₁ :=
    lt_of_lt_of_le hI₂_s₁_half (hw₂_ph.dirichletEnergy_mono (by dsimp [s₁]; norm_num)
      (by dsimp [s₁]; norm_num) (by dsimp [s₁]; norm_num))
  have hpos₂_s₁ : ∃ y₂ ∈ Metric.ball b_d s₁, 0 < w₂ y₂ :=
    exists_pos_of_dirichletEnergy_pos (by dsimp [s₁]; norm_num) hI₂_s₁_half
  let G : ℂ → ℂ := fun w => (w - b_d) * deriv L₁ w - L₁ w
  have hG_d_R : DifferentiableOn ℂ G (Metric.ball b_d (1 / 9)) :=
    ((differentiableOn_id.sub (differentiableOn_const b_d)).mul hL₁_an.deriv.differentiableOn).sub hL₁_d
  have hL2_raw := radial_homogeneity_subball_L2 hw₁_ph hw₂_ph hdisj
    (by dsimp [s₁]; norm_num) (by dsimp [s₁, s₂]; norm_num) (by dsimp [s₂]; norm_num)
    (by dsimp [r_star]; norm_num) ⟨0, h0_in_s₁, hw₁_0_pos⟩ hpos₂_s₁ hI₁_s₁ hI₂_s₁
    hL₁_d hw₁_eq_L₁ hcb_w_sub hsub_ann hL₁_pos_sub
  have hL2_bd : (∫ w in Metric.ball w_star r_star, ((G w).re) ^ 2) ≤
      (10 : ℝ) ^ 6 * Real.exp (-S / 36) := by
    set Js₂ := dirichletEnergy w₁ b_d s₂ * dirichletEnergy w₂ b_d s₂ / s₂ ^ 4
    set Js₁ := dirichletEnergy w₁ b_d s₁ * dirichletEnergy w₂ b_d s₁ / s₁ ^ 4
    have hJs₂_hi : Js₂ ≤ (Real.pi / 2) ^ 2 * (1 + 10000 * Real.exp (-S / 36)) :=
      (div_le_iff₀ (pow_pos (by dsimp [s₂]; norm_num) 4)).mpr
        (hJ_bounds s₂ (by dsimp [s₂]; norm_num) (by dsimp [s₂]; norm_num)).2
    have hJs₂_lo : (Real.pi / 2) ^ 2 * (1 - 68 * δ) ≤ Js₂ :=
      (le_div_iff₀ (pow_pos (by dsimp [s₂]; norm_num) 4)).mpr
        (hJ_bounds s₂ (by dsimp [s₂]; norm_num) (by dsimp [s₂]; norm_num)).1
    have hJs₁_lo : (Real.pi / 2) ^ 2 * (1 - 68 * δ) ≤ Js₁ :=
      (le_div_iff₀ (pow_pos (by dsimp [s₁]; norm_num) 4)).mpr
        (hJ_bounds s₁ (by dsimp [s₁]; norm_num) (by dsimp [s₁]; norm_num)).1
    have hJs₁_pos : 0 < Js₁ :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos (half_pos Real.pi_pos)) (by linarith only [hδ_lt])) hJs₁_lo
    have hJs₂_pos : 0 < Js₂ :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos (half_pos Real.pi_pos)) (by linarith only [hδ_lt])) hJs₂_lo
    have hratio_le : Js₂ / Js₁ ≤ 1 + 10500 * Real.exp (-S / 36) := by
      rw [div_le_iff₀ hJs₁_pos]
      have hm := mul_le_mul_of_nonneg_left hJs₁_lo (by positivity : 0 ≤ 1 + 10500 * Real.exp (-S / 36))
      have hpoly : (1 + 10000 * Real.exp (-S / 36)) ≤
          (1 + 10500 * Real.exp (-S / 36)) * (1 - 68 * δ) := by
        nlinarith only [hδ_le_T36, hT36_small, Real.exp_pos (-S / 36)]
      have hm2 := mul_le_mul_of_nonneg_left hpoly (sq_nonneg (Real.pi / 2))
      linarith only [hJs₂_hi, hm, hm2,
        show (1 + 10500 * Real.exp (-S / 36)) * ((Real.pi / 2) ^ 2 * (1 - 68 * δ)) =
          (Real.pi / 2) ^ 2 * ((1 + 10500 * Real.exp (-S / 36)) * (1 - 68 * δ)) by ring]
    have hlog_le : Real.log (Js₂ / Js₁) ≤ 10500 * Real.exp (-S / 36) :=
      (Real.log_le_log (div_pos hJs₂_pos hJs₁_pos) hratio_le).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring))
    have hde_s₂ : dirichletEnergy w₁ b_d s₂ ≤ 405 := by
      have h1 := hde_w₁_le s₂ (by dsimp [s₂]; norm_num) le_rfl
      have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
      dsimp [s₂] at h1
      nlinarith only [h1, hpi_d2]
    have hI₁_s₂_nn : 0 ≤ dirichletEnergy w₁ b_d s₂ := hw₁_ph.dirichletEnergy_nonneg (by dsimp [s₂]; norm_num)
    by_cases hlg_nn : 0 ≤ Real.log (Js₂ / Js₁)
    · have hm1 : 32 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂ ≤ 32 * (1 / 12 : ℝ) ^ 2 * 405 := by
        dsimp [s₂]; linarith only [hde_s₂]
      have hm2 := mul_le_mul hm1 hlog_le hlg_nn (by norm_num)
      exact hL2_raw.trans (hm2.trans (by
        have := Real.exp_pos (-S / 36)
        nlinarith only [this]))
    · push Not at hlg_nn
      have hneg : (32 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂) * Real.log (Js₂ / Js₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlg_nn.le
      exact hL2_raw.trans (hneg.trans (by positivity))
  have hcb_w_R : Metric.closedBall w_star r_star ⊆ Metric.ball b_d (1 / 9) :=
    hcb_w_sub.trans (Metric.ball_subset_ball (by dsimp [s₂]; norm_num))
  have hLinf := harmonic_re_L2_to_Linfty (by dsimp [r_star]; norm_num) (by positivity)
    (hG_d_R.mono (ball_subset_closedBall.trans hcb_w_R))
    (hG_d_R.continuousOn.mono hcb_w_R) hL2_bd
  have hre_eta : ∀ w ∈ Metric.ball w_star (1 / 24000),
      |(G w).re| ≤ (10 : ℝ) ^ 8 * Real.exp (-S / 72) := by
    intro w hw
    have hr_eq : (1 / 24000 : ℝ) = r_star / 2 := by dsimp [r_star]; norm_num
    have h1 := hLinf w (hr_eq ▸ hw)
    have hrt : Real.sqrt ((10 : ℝ) ^ 6 * Real.exp (-S / 36)) = (10 : ℝ) ^ 3 * Real.exp (-S / 72) := by
      have hsq : ((10 : ℝ) ^ 6 * Real.exp (-S / 36)) = ((10 : ℝ) ^ 3 * Real.exp (-S / 72)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; congr 2; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [hrt] at h1
    dsimp [r_star] at h1
    have := Real.exp_pos (-S / 72)
    linarith only [h1, this]
  have hdG_bd := cayley_borel_caratheodory_deriv (by norm_num : (0 : ℝ) < 1 / 24000)
    (by positivity : 0 < (10 : ℝ) ^ 8 * Real.exp (-S / 72))
    (hG_d_R.mono ((Metric.ball_subset_ball (by dsimp [r_star]; norm_num : (1 / 24000 : ℝ) ≤ r_star)).trans
      (ball_subset_closedBall.trans hcb_w_R))) hre_eta
  have hd2L₁_small : ∀ w ∈ Metric.closedBall w_star (1 / 100000),
      ‖deriv (deriv L₁) w‖ ≤ (10 : ℝ) ^ 18 * Real.exp (-S / 72) := by
    intro w hw
    have hwr : ‖w - w_star‖ ≤ 1 / 100000 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hw_96 : w ∈ Metric.closedBall w_star ((1 / 24000 : ℝ) / 4) := by
      rw [mem_closedBall, dist_eq_norm]; linarith only [hwr]
    have hdG_w := hdG_bd w hw_96
    have hw_R : w ∈ Metric.ball b_d (1 / 9) :=
      hcb_w_R (by rw [mem_closedBall, dist_eq_norm]; dsimp [r_star]; linarith only [hwr])
    have hdG_eq : deriv G w = (w - b_d) * deriv (deriv L₁) w := by
      have hd1 := (hL₁_an w hw_R).differentiableAt.hasDerivAt
      have hd2 := (hL₁_an.deriv w hw_R).differentiableAt.hasDerivAt
      have hsub_d := (hasDerivAt_id w).sub_const b_d
      have htot := (hsub_d.mul hd2).sub hd1
      exact htot.deriv.trans (by dsimp; ring)
    rw [hdG_eq, norm_mul] at hdG_w
    have hwb_ge : (1 / 4000 : ℝ) ≤ ‖w - b_d‖ := by
      have htri : ‖w_star - b_d‖ ≤ ‖w - b_d‖ + ‖w - w_star‖ := by
        calc ‖w_star - b_d‖ = ‖(w - b_d) - (w - w_star)‖ := by ring_nf
          _ ≤ ‖w - b_d‖ + ‖w - w_star‖ := norm_sub_le _ _
      linarith only [htri, hwstar_dist, hwr]
    have hm := (mul_le_mul_of_nonneg_right hwb_ge (norm_nonneg _)).trans hdG_w
    have := Real.exp_pos (-S / 72)
    nlinarith only [hm, this]
  have hball_w_5_48 : Metric.ball w_star (5 / 48) ⊆ Metric.ball b_d (1 / 9) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - b_d‖ = ‖(w - w_star) + (w_star - b_d)‖ := by ring_nf
      _ ≤ ‖w - w_star‖ + ‖w_star - b_d‖ := norm_add_le _ _
      _ < 1 / 9 := by linarith only [hw, hwstar_dist]
  have hcb_w_1_16 : Metric.closedBall w_star (1 / 16) ⊆ Metric.closedBall b_d (1 / 15) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w - b_d‖ = ‖(w - w_star) + (w_star - b_d)‖ := by ring_nf
      _ ≤ ‖w - w_star‖ + ‖w_star - b_d‖ := norm_add_le _ _
      _ ≤ 1 / 15 := by linarith only [hw, hwstar_dist]
  set M₁_tc : ℝ := (10 : ℝ) ^ 18 * Real.exp (-S / 72)
  have hM₁_le_19200 : M₁_tc ≤ 19200 := by
    dsimp [M₁_tc]
    have h1 : (10 : ℝ) ^ 18 ≤ Real.exp (S / 72) := by
      have ha : (10 : ℝ) ^ 2 ≤ Real.exp (S / 720) := by
        have := Real.add_one_le_exp (S / 720)
        nlinarith only [this, hS]
      have hp := pow_le_pow_left₀ (by norm_num) ha 9
      have he9 : (Real.exp (S / 720)) ^ 9 ≤ Real.exp (S / 72) := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith only [hS])
      exact (by norm_num : (10 : ℝ) ^ 18 ≤ ((10 : ℝ) ^ 2) ^ 9).trans (hp.trans he9)
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-S / 72)).le
    have hc : Real.exp (S / 72) * Real.exp (-S / 72) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    rw [hc] at hm
    linarith only [hm]
  have htc1 := three_circles_closedBall
    (r₁ := 1 / 100000) (r₂ := 1 / 40) (r₃ := 1 / 16) (R := 5 / 48)
    (M₁ := M₁_tc) (M₃ := 19200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [M₁_tc]; positivity) hM₁_le_19200
    (hL₁_an.deriv.deriv.differentiableOn.mono hball_w_5_48)
    hd2L₁_small (fun w hw => hd2L₁_19200 w (hcb_w_1_16 hw))
  have hd2L₁_bd_50 : ∀ w ∈ Metric.closedBall b_d (1 / 50),
      ‖deriv (deriv L₁) w‖ ≤ Real.exp (-S / 800) := by
    intro w hw
    have hwr : ‖w - b_d‖ ≤ 1 / 50 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hw_40 : w ∈ Metric.closedBall w_star (1 / 40) := by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖w - w_star‖ = ‖(w - b_d) - (w_star - b_d)‖ := by ring_nf
        _ ≤ ‖w - b_d‖ + ‖w_star - b_d‖ := norm_sub_le _ _
        _ ≤ 1 / 40 := by linarith only [hwr, hwstar_dist]
    have h1 := htc1 w hw_40
    set θ_tc : ℝ := Real.log ((1 / 40 : ℝ) / (1 / 100000)) / Real.log ((1 / 16 : ℝ) / (1 / 100000))
    have hθ_nn : 0 ≤ θ_tc := by
      dsimp [θ_tc]; norm_num
      exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    have hθ_le : θ_tc ≤ 9 / 10 := by
      dsimp [θ_tc]
      rw [show (1 / 40 : ℝ) / (1 / 100000) = 2500 by norm_num,
          show (1 / 16 : ℝ) / (1 / 100000) = 6250 by norm_num,
          div_le_iff₀ (Real.log_pos (by norm_num))]
      have hp : (2500 : ℝ) ^ 10 ≤ (6250 : ℝ) ^ 9 := by norm_num
      have hlg := Real.log_le_log (by norm_num) hp
      rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg
      linarith only [hlg]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hlogM1 : Real.log M₁_tc ≤ 50 - S / 72 := by
      dsimp [M₁_tc]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have h10 : Real.log ((10 : ℝ) ^ 18) ≤ 50 := by
        rw [Real.log_pow]; norm_num
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
        have h3 : Real.log 10 ≤ 50 / 18 := by
          have hexp3 : (10 : ℝ) ≤ Real.exp (50 / 18) := by
            have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h27 : (10 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 50 := by
              have hbase : (10 : ℝ) ^ 9 ≤ (2.7 : ℝ) ^ 25 := by norm_num
              have hsq := pow_le_pow_left₀ (by norm_num) hbase 2
              have hr : ((2.7 : ℝ) ^ 25) ^ 2 = (2.7 : ℝ) ^ 50 := by ring
              rw [hr] at hsq
              exact (by norm_num : (10 : ℝ) ^ 18 = ((10 : ℝ) ^ 9) ^ 2).le.trans
                (hsq.trans (pow_le_pow_left₀ (by norm_num) he1 50))
            have he50 : (Real.exp 1) ^ 50 = (Real.exp (50 / 18)) ^ 18 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
            rw [he50] at h27
            by_contra hlt; push Not at hlt
            have := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 18 ≠ 0)
            linarith only [h27, this]
          exact (Real.log_le_log (by norm_num) hexp3).trans_eq (Real.log_exp _)
        linarith only [h3]
      rw [neg_div, ← sub_eq_add_neg]
      exact sub_le_sub_right h10 (S / 72)
    have hlog19200 : Real.log 19200 ≤ 19200 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogM1_neg : 50 - S / 72 ≤ 0 := by linarith only [hS]
    have hm1 : (1 - θ_tc) * Real.log M₁_tc ≤ (1 / 10) * (50 - S / 72) := by
      have ha : (1 - θ_tc) * Real.log M₁_tc ≤ (1 - θ_tc) * (50 - S / 72) :=
        mul_le_mul_of_nonneg_left hlogM1 (by linarith only [hθ_le])
      have hb : (1 - θ_tc) * (50 - S / 72) ≤ (1 / 10) * (50 - S / 72) :=
        mul_le_mul_of_nonpos_right (by linarith only [hθ_le]) hlogM1_neg
      exact ha.trans hb
    have hm2 : θ_tc * Real.log 19200 ≤ 19200 := by
      have hnn : 0 ≤ Real.log 19200 := Real.log_nonneg (by norm_num)
      calc θ_tc * Real.log 19200 ≤ 1 * 19200 := mul_le_mul (by linarith only [hθ_le]) hlog19200 hnn zero_le_one
        _ = 19200 := one_mul _
    linarith only [hm1, hm2, hS]
  intro w hw_60
  have hwb_50 : ‖w - b_d‖ ≤ 1 / 50 := by
    calc ‖w - b_d‖ ≤ ‖w‖ + ‖b_d‖ := norm_sub_le _ _
      _ ≤ 1 / 50 := by linarith only [hw_60, hbd_norm, hδ_lt]
  let Φ : ℝ → ℂ := fun t => L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d) * ((t : ℂ) * (w - b_d))
  have hΦ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ ((deriv L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d)) * (w - b_d)) (Set.Icc 0 1) t := by
    intro t ht
    have hu_B : b_d + (t : ℂ) * (w - b_d) ∈ Metric.ball b_d (1 / 9) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have := mul_le_of_le_one_left (norm_nonneg (w - b_d)) ht.2
      linarith only [this, hwb_50]
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (w - b_d)) (w - b_d) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - b_d)
    have h1 := ((hL₁_d.differentiableAt (isOpen_ball.mem_nhds hu_B)).hasDerivAt.comp t (hlin.const_add b_d))
    have h2 := hlin.const_mul (-1 / A_d)
    exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hδ_le_e800 : 8000 * δ ≤ Real.exp (-S / 800) := by
    dsimp [δ]
    have h1 : (8000 : ℝ) ≤ Real.exp (799 * S / 800) := by
      have := Real.add_one_le_exp (799 * S / 800)
      linarith only [this, hS]
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-S)).le
    rw [← Real.exp_add] at hm
    convert hm using 2; ring
  have hΦ'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(deriv L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d)) * (w - b_d)‖ ≤
        2 * Real.exp (-S / 800) * (1 / 50) := by
    intro t ht
    set u := b_d + (t : ℂ) * (w - b_d)
    have hur : ‖u - b_d‖ ≤ 1 / 50 := by
      dsimp [u]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hwb_50
    let ψ : ℝ → ℂ := fun s => deriv L₁ (b_d + (s : ℂ) * (u - b_d))
    have hψ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ (deriv (deriv L₁) (b_d + (s : ℂ) * (u - b_d)) * (u - b_d)) (Set.Icc 0 1) s := by
      intro s hs
      have hv_B : b_d + (s : ℂ) * (u - b_d) ∈ Metric.ball b_d (1 / 9) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have := mul_le_of_le_one_left (norm_nonneg (u - b_d)) hs.2
        linarith only [this, hur]
      have hlin : HasDerivAt (fun τ : ℝ => b_d + (τ : ℂ) * (u - b_d)) (u - b_d) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (u - b_d)).const_add b_d
      exact (((hL₁_an.deriv _ hv_B).differentiableAt.hasDerivAt).comp s hlin).hasDerivWithinAt
    have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖deriv (deriv L₁) (b_d + (s : ℂ) * (u - b_d)) * (u - b_d)‖ ≤ Real.exp (-S / 800) * (1 / 50) := by
      intro s hs
      rw [norm_mul]
      refine mul_le_mul (hd2L₁_bd_50 _ ?_) hur (norm_nonneg _) (Real.exp_pos _).le
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hur
    have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun s => deriv (deriv L₁) (b_d + (s : ℂ) * (u - b_d)) * (u - b_d))
      (s := Set.Icc 0 1) (C := Real.exp (-S / 800) * (1 / 50))
      hψ_d hψ_bd (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hψ0 : ψ 0 = deriv L₁ b_d := by simp [ψ]
    have hψ1 : ψ 1 = deriv L₁ u := by simp [ψ]
    rw [hψ1, hψ0] at hm1; norm_num at hm1
    have hdiff : ‖deriv L₁ u - (-1 / A_d)‖ ≤ 2 * Real.exp (-S / 800) := by
      calc ‖deriv L₁ u - (-1 / A_d)‖
          = ‖(deriv L₁ u - deriv L₁ b_d) + (deriv L₁ b_d - (-1 / A_d))‖ := by ring_nf
        _ ≤ ‖deriv L₁ u - deriv L₁ b_d‖ + ‖deriv L₁ b_d - (-1 / A_d)‖ := norm_add_le _ _
        _ ≤ 2 * Real.exp (-S / 800) := by
            have := Real.exp_pos (-S / 800)
            linarith only [hm1, hdL₁_bd_near, hδ_le_e800, this]
    rw [norm_mul]
    exact mul_le_mul hdiff hwb_50 (norm_nonneg _) (by positivity)
  have hmΦ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ) (f' := fun t => (deriv L₁ (b_d + (t : ℂ) * (w - b_d)) - (-1 / A_d)) * (w - b_d))
    (s := Set.Icc 0 1) (C := 2 * Real.exp (-S / 800) * (1 / 50))
    hΦ_d hΦ'_bd (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hL₁_bd]
  have hΦ1 : Φ 1 = L₁ w - (-1 / A_d) * (w - b_d) := by simp [Φ]
  rw [hΦ1, hΦ0, sub_zero] at hmΦ; norm_num at hmΦ
  have hL₁_near : ‖L₁ w - (-w / A_d)‖ ≤ 2 * Real.exp (-S / 800) := by
    have h1 : L₁ w - (-w / A_d) = (L₁ w - (-1 / A_d) * (w - b_d)) + b_d / A_d := by
      field_simp [hA_ne]; ring
    rw [h1]
    have hbd_A : ‖b_d / A_d‖ ≤ 4 * δ := by rw [norm_div, hA, div_one]; exact hbd_norm
    calc ‖(L₁ w - (-1 / A_d) * (w - b_d)) + b_d / A_d‖
        ≤ ‖L₁ w - (-1 / A_d) * (w - b_d)‖ + ‖b_d / A_d‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp (-S / 800) := by
          have := Real.exp_pos (-S / 800)
          linarith only [hmΦ, hbd_A, hδ_pos, hδ_le_e800, this]
  have hw_R : w ∈ Metric.ball b_d (1 / 9) := by
    rw [mem_ball, dist_eq_norm]; linarith only [hwb_50]
  have hPw_eq : P.eval w - A_d = -(r_d : ℂ) * A_d * Complex.exp (L₁ w) := by
    have h1 := (hL₁_exp w hw_R).symm
    dsimp [g_log] at h1
    rw [div_eq_iff hneg_rdA_ne] at h1
    rw [h1]; ring
  have hdiff_id : P.eval w - A_d * (1 - Complex.exp (-w / A_d)) =
      A_d * Complex.exp (-w / A_d) * (1 - Complex.exp (L₁ w - (-w / A_d))) +
      A_d * ((1 - r_d : ℝ) : ℂ) * Complex.exp (L₁ w) := by
    have hexp_split : Complex.exp (L₁ w) = Complex.exp (-w / A_d) * Complex.exp (L₁ w - (-w / A_d)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc P.eval w - A_d * (1 - Complex.exp (-w / A_d))
        = (P.eval w - A_d) + A_d * Complex.exp (-w / A_d) := by ring
      _ = -(r_d : ℂ) * A_d * Complex.exp (L₁ w) + A_d * Complex.exp (-w / A_d) := by rw [hPw_eq]
      _ = A_d * (Complex.exp (-w / A_d) - Complex.exp (L₁ w)) + A_d * ((1 - r_d : ℝ) : ℂ) * Complex.exp (L₁ w) := by
          push_cast; ring
      _ = A_d * Complex.exp (-w / A_d) * (1 - Complex.exp (L₁ w - (-w / A_d))) +
          A_d * ((1 - r_d : ℝ) : ℂ) * Complex.exp (L₁ w) := by
          rw [hexp_split]; ring
  have hexp_w_le : ‖Complex.exp (-w / A_d)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have hre : (-w / A_d).re ≤ 1 := by
      calc (-w / A_d).re ≤ ‖-w / A_d‖ := Complex.re_le_norm _
        _ = ‖w‖ := by rw [norm_div, norm_neg, hA, div_one]
        _ ≤ 1 := by linarith only [hw_60]
    exact (Real.exp_le_exp.mpr hre).trans (by linarith [Real.exp_one_lt_d9])
  have hexp_L₁_le : ‖Complex.exp (L₁ w)‖ ≤ 4 := by
    rw [hL₁_exp w hw_R]
    dsimp [g_log]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrd_pos.le, hA, mul_one]
    have h1 := (hball_3_16 w (hball_bd_316 hw_R)).2.2
    rw [div_le_iff₀ hrd_pos]
    linarith only [h1, hr_Ioo.1, hδ_lt]
  have he800_le : 2 * Real.exp (-S / 800) ≤ 1 := by
    have : Real.exp (-S / 800) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hS])
    have he1 : 2 * Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (mul_inv_le_iff₀ (Real.exp_pos 1)).mpr (by linarith only [this])
    linarith only [this, he1]
  have hsub_exp := norm_exp_sub_one_le_three (hL₁_near.trans he800_le)
  rw [norm_sub_rev] at hsub_exp
  have h1mrd : ‖((1 - r_d : ℝ) : ℂ)‖ ≤ 2 * δ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hr_Ioo.2, hδ_pos], by linarith only [hr_Ioo.1]⟩
  have h26_le : 26 * Real.exp (-S / 800) ≤ Real.exp (-S / 1000) := by
    have h26 : (26 : ℝ) ≤ Real.exp (S / 4000) := by
      have := Real.add_one_le_exp (S / 4000)
      linarith only [this, hS]
    have hm := mul_le_mul_of_nonneg_right h26 (Real.exp_pos (-S / 800)).le
    rw [← Real.exp_add] at hm
    convert hm using 2; ring
  rw [hdiff_id]
  calc ‖A_d * Complex.exp (-w / A_d) * (1 - Complex.exp (L₁ w - (-w / A_d))) +
        A_d * ((1 - r_d : ℝ) : ℂ) * Complex.exp (L₁ w)‖
      ≤ ‖A_d * Complex.exp (-w / A_d) * (1 - Complex.exp (L₁ w - (-w / A_d)))‖ +
        ‖A_d * ((1 - r_d : ℝ) : ℂ) * Complex.exp (L₁ w)‖ := norm_add_le _ _
    _ = ‖Complex.exp (-w / A_d)‖ * ‖1 - Complex.exp (L₁ w - (-w / A_d))‖ +
        ‖((1 - r_d : ℝ) : ℂ)‖ * ‖Complex.exp (L₁ w)‖ := by
        rw [norm_mul, norm_mul, hA, one_mul, norm_mul, norm_mul, hA, one_mul]
    _ ≤ 3 * (3 * (2 * Real.exp (-S / 800))) + (2 * δ) * 4 :=
        (add_le_add (mul_le_mul hexp_w_le (hsub_exp.trans (mul_le_mul_of_nonneg_left hL₁_near (by norm_num)))
            (norm_nonneg _) (by norm_num))
          (mul_le_mul h1mrd hexp_L₁_le (norm_nonneg _) (by positivity)))
    _ ≤ 26 * Real.exp (-S / 800) := by linarith only [hδ_le_e800, hδ_pos]
    _ ≤ Real.exp (-S / 1000) := h26_le

set_option maxHeartbeats 2400000 in
theorem step5b_happrox_and_hclear
    {d : ℕ} (hd : Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))) ≤ d)
    {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    (hweak : ∀ j, ‖(criticalPolynomial c).eval (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies (criticalPolynomial c)).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤
        14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch (criticalPolynomial c) f_c 1)
    (hfc_sing : IsFirstSingularTarget (criticalPolynomial c) f_c 1 A_d c₁) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      (Finset.sum (Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖))
        (fun j => ‖u₀ / (c j / ((d : ℕ) : ℂ)) - 1‖ ^ 2) ≤ ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * ((10 : ℝ) ^ 16))) →
        ‖(criticalPolynomial c).eval z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤
          (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * ((10 : ℝ) ^ 16))))) ∧
      (∀ j : Fin (d - 1), 2 * (4 * Real.exp (8 * ((10 : ℝ) ^ 16))) < ‖c j‖) := by
  set S : ℝ := Real.exp (1205 * (10 : ℝ) ^ 14)
  set S' : ℝ := 4 * Real.exp (8 * (10 : ℝ) ^ 16)
  have hS_ge10 : (10 : ℝ) ^ 16 ≤ S := by
    dsimp [S]
    have h1 : (10 : ℝ) ^ 16 ≤ 1205 * (10 : ℝ) ^ 14 := by norm_num
    exact h1.trans (by linarith [Real.add_one_le_exp (1205 * (10 : ℝ) ^ 14)])
  have hS'_ge : (100 : ℝ) ≤ S' := by
    dsimp [S']
    have := Real.add_one_le_exp (8 * (10 : ℝ) ^ 16)
    nlinarith only [this]
  have hd_ge_ceil : Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hd2 : 2 ≤ d := by
    have h1 : (2 : ℝ) ≤ Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))) := by
      have := Real.one_le_exp (Real.exp_pos (121 * (10 : ℝ) ^ 15)).le
      linarith [Real.add_one_le_exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))),
        Real.exp_pos (Real.exp (121 * (10 : ℝ) ^ 15))]
    exact_mod_cast h1.trans hd_ge_ceil
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_big : Real.exp ((10 : ℝ) ^ 8 * (Real.exp (3 * S)) ^ 2) ≤ (d : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans hd_ge_ceil
    rw [← Real.exp_nat_mul]
    have h10_8 : (10 : ℝ) ^ 8 ≤ Real.exp S := by
      have := Real.add_one_le_exp S
      linarith only [this, hS_ge10]
    have hm := mul_le_mul_of_nonneg_right h10_8 (Real.exp_pos (2 * (3 * S))).le
    rw [← Real.exp_add] at hm
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have h7S : S + 2 * (3 * S) = 7 * S := by ring
    rw [h7S]
    dsimp [S]
    have h7 : (7 : ℝ) ≤ Real.exp (5 * (10 : ℝ) ^ 14) := by
      linarith [Real.add_one_le_exp (5 * (10 : ℝ) ^ 14)]
    have hm2 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (1205 * (10 : ℝ) ^ 14)).le
    rw [← Real.exp_add] at hm2
    exact hm2.trans_eq (by congr 1; norm_num)
  obtain ⟨⟨u₀, hu₀_norm, hvarG_raw⟩, r_d, hr_Ioo, hbd_norm, hP'bd_lo, hP'bd_hi, hP_bd,
      w₁, w₂, hw₁_def, hw₁_ph_full, hw₂_ph_full, hdisj_full, hJ_full⟩ :=
    step5b_rigidity_and_unscaled_acf hd2 hc_ne hweak hcount hfc_inv hfc_sing
      (by linarith only [hS_ge10] : 1000 ≤ S) hd_big
  set P := criticalPolynomial c
  set b_d := f_c (((1 - r_d : ℝ) : ℂ) * A_d)
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd2 c hc_ne
  have hvarG : Finset.sum (Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖))
      (fun j => ‖u₀ / (c j / ((d : ℕ) : ℂ)) - 1‖ ^ 2) ≤ ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ) := by
    refine hvarG_raw.trans (mul_le_mul_of_nonneg_right ?_ hd_pos.le)
    have h1 : (9100 : ℝ) * (10 : ℝ) ^ 20 ≤ Real.exp (S / 18) := by
      have := Real.add_one_le_exp (S / 180)
      have ha : (10 : ℝ) ^ 3 ≤ Real.exp (S / 180) := by linarith only [this, hS_ge10]
      have hp := pow_le_pow_left₀ (by norm_num) ha 10
      rw [← Real.exp_nat_mul] at hp
      have heq : (10 : ℕ) * (S / 180) = S / 18 := by push_cast; ring
      rw [heq] at hp
      exact (by norm_num : (9100 : ℝ) * (10 : ℝ) ^ 20 ≤ ((10 : ℝ) ^ 3) ^ 10).trans hp
    rw [show (10 : ℝ)⁻¹ ^ 20 = 1 / (10 : ℝ) ^ 20 by norm_num, le_div_iff₀ (by norm_num)]
    have hm : (9100 : ℝ) * (10 : ℝ) ^ 20 * (Real.exp (S / 18))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos (S / 18))]
      exact h1
    rw [show -S / 18 = -(S / 18) by ring, Real.exp_neg]
    linarith only [hm, show (9100 : ℝ) * (10 : ℝ) ^ 20 * (Real.exp (S / 18))⁻¹ =
      9100 * (Real.exp (S / 18))⁻¹ * (10 : ℝ) ^ 20 by ring]
  have hsmac_d_gt : 200 * S' < Real.exp (-S / 18) * (d : ℝ) := by
    have hd_2S : Real.exp (2 * S) ≤ (d : ℝ) := by
      have h1 : 1 ≤ Real.exp (3 * S) := Real.one_le_exp (by positivity)
      have h2 : 2 * S ≤ (10 : ℝ) ^ 8 * (Real.exp (3 * S)) ^ 2 := by
        have := Real.add_one_le_exp (3 * S)
        nlinarith only [h1, this, hS_ge10]
      exact (Real.exp_le_exp.mpr h2).trans hd_big
    have hprod_ge : Real.exp S ≤ Real.exp (-S / 18) * (d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hd_2S (Real.exp_pos (-S / 18)).le
      rw [← Real.exp_add] at hm
      exact (Real.exp_le_exp.mpr (by linarith only [hS_ge10])).trans hm
    have h200S' : 200 * S' < S := by
      dsimp [S', S]
      have h800 : (800 : ℝ) ≤ Real.exp (5 * (10 : ℝ) ^ 14) := by
        linarith [Real.add_one_le_exp (5 * (10 : ℝ) ^ 14)]
      have hm := mul_le_mul_of_nonneg_left h800 (Real.exp_pos (8 * (10 : ℝ) ^ 16)).le
      rw [← Real.exp_add] at hm
      have hexp_lt : Real.exp (8 * (10 : ℝ) ^ 16 + 5 * (10 : ℝ) ^ 14) < Real.exp (1205 * (10 : ℝ) ^ 14) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith only [hm, hexp_lt, show Real.exp (8 * (10 : ℝ) ^ 16) * 800 = 200 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) by ring]
    exact lt_of_lt_of_le (lt_trans h200S' (by linarith [Real.add_one_lt_exp (by positivity : S ≠ 0)])) hprod_ge
  have h1_9_lt : (1 / 9 : ℝ) < Real.exp (-S / 18) * (d : ℝ) :=
    lt_trans (by linarith only [hS'_ge]) hsmac_d_gt
  obtain ⟨⟨hde_w₁_20, hde_w₂_20⟩, hmicro⟩ := microscopic_sixtieth_bound hd2 hc_ne hA hfc_inv
    (by linarith only [hS_ge10] : (10 : ℝ) ^ 10 ≤ S) hr_Ioo hbd_norm hP_bd hw₁_def
    (IsSubharmonicPhase.mono_radius hw₁_ph_full h1_9_lt.le)
    (IsSubharmonicPhase.mono_radius hw₂_ph_full h1_9_lt.le)
    (fun w hw => hdisj_full w (Metric.ball_subset_ball h1_9_lt.le hw))
    (fun R hR0 hR9 => hJ_full R hR0 (lt_trans hR9 h1_9_lt))
  have hmacro : ∀ w : ℂ, ‖w‖ ≤ 16 * S' →
      ‖P.eval w - A_d‖ ≤ Real.exp ((10 : ℝ) ^ 9 * S' * Real.sqrt S') := by
    have hR1_lt : 100 * S' < Real.exp (-S / 18) * (d : ℝ) := by linarith only [hS'_ge, hsmac_d_gt]
    have h0_in_20 : (0 : ℂ) ∈ Metric.ball b_d (1 / 20) := by
      rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]
      have hδ_lt : Real.exp (-S) ≤ 1 / 1000 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp S, hS_ge10])
      linarith only [hbd_norm, hδ_lt]
    have hrd_pos : 0 < r_d := by
      have hδ_lt : Real.exp (-S) ≤ 1 / 1000 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp S, hS_ge10])
      linarith only [hr_Ioo.1, hδ_lt]
    have hrd_lt1 : r_d < 1 := lt_trans hr_Ioo.2 (by linarith [Real.exp_pos (-S)])
    have hw₁_0_pos : 0 < w₁ 0 := by
      rw [hw₁_def 0, hP_norm.2.1, zero_sub, norm_neg, hA]
      unfold logPos
      exact lt_max_of_lt_right (Real.log_pos ((one_lt_div hrd_pos).mpr hrd_lt1))
    have hdisj_swap : ∀ z ∈ Metric.ball b_d (Real.exp (-S / 18) * (d : ℝ)), w₂ z * w₁ z = 0 :=
      fun z hz => by rw [mul_comm]; exact hdisj_full z hz
    have hgrow_w₂ := lemma_4_1_b_one_phase_growth hw₂_ph_full hw₁_ph_full hdisj_swap
      (by norm_num : (0 : ℝ) < 1 / 20) (by linarith only [hS'_ge] : (1 / 20 : ℝ) ≤ 100 * S') hR1_lt
      (lt_of_lt_of_le (by positivity) hde_w₂_20) ⟨0, h0_in_20, hw₁_0_pos⟩
    have hde_w₂_R1 : (10 : ℝ)⁻¹ ^ 6 * S' ≤ dirichletEnergy w₂ b_d (100 * S') := by
      have hm := mul_le_mul_of_nonneg_left hde_w₂_20 (by positivity : 0 ≤ (100 * S') / (1 / 20))
      exact (by linarith only [hS'_ge] : (10 : ℝ)⁻¹ ^ 6 * S' ≤ ((100 * S') / (1 / 20)) * (10 : ℝ)⁻¹ ^ 9).trans
        (hm.trans hgrow_w₂)
    have hde_w₁_R1 : dirichletEnergy w₁ b_d (100 * S') ≤ 3 * (10 : ℝ) ^ 14 * (S') ^ 3 := by
      have hhi := (hJ_full (100 * S') (by positivity) hR1_lt).2
      have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have hT_le : Real.exp (-S / 36) ≤ 1 / 100000 := by
        rw [show -S / 36 = -(S / 36) by ring, Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (S / 36), hS_ge10])
      have hcoef3 : (Real.pi / 2) ^ 2 * (1 + 10000 * Real.exp (-S / 36)) ≤ 3 := by
        have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
        nlinarith only [hpi_d2, Real.pi_pos, hT_le]
      have hprod_le : dirichletEnergy w₁ b_d (100 * S') * dirichletEnergy w₂ b_d (100 * S') ≤
          3 * (10 : ℝ) ^ 8 * (S') ^ 4 :=
        hhi.trans ((mul_le_mul_of_nonneg_right hcoef3 (by positivity)).trans_eq (by ring))
      have hm := mul_le_mul_of_nonneg_left hde_w₂_R1
        (hw₁_ph_full.dirichletEnergy_nonneg (by positivity : (0 : ℝ) ≤ 100 * S'))
      have hS'_pos : 0 < S' := by positivity
      have h1 : dirichletEnergy w₁ b_d (100 * S') * ((10 : ℝ)⁻¹ ^ 6 * S') ≤ 3 * (10 : ℝ) ^ 8 * (S') ^ 4 :=
        hm.trans hprod_le
      have h2 : dirichletEnergy w₁ b_d (100 * S') * S' ≤ (3 * (10 : ℝ) ^ 14 * (S') ^ 3) * S' := by
        linarith only [h1, show dirichletEnergy w₁ b_d (100 * S') * ((10 : ℝ)⁻¹ ^ 6 * S') * (10 : ℝ) ^ 6 =
          dirichletEnergy w₁ b_d (100 * S') * S' by ring,
          show (3 * (10 : ℝ) ^ 8 * (S') ^ 4) * (10 : ℝ) ^ 6 = (3 * (10 : ℝ) ^ 14 * (S') ^ 3) * S' by ring]
      exact le_of_mul_le_mul_right h2 hS'_pos
    have hI₂_40 : 0 < dirichletEnergy w₂ b_d ((1 / 20 : ℝ) / 2) := by
      have hlo := (hJ_full (1 / 40) (by norm_num) (by linarith only [h1_9_lt])).1
      have hδ_lt : Real.exp (-S) ≤ 1 / 1000 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp S, hS_ge10])
      have hpos : 0 < ((Real.pi / 2) ^ 2 * (1 - 68 * Real.exp (-S))) * (1 / 40 : ℝ) ^ 4 :=
        mul_pos (mul_pos (sq_pos_of_pos (half_pos Real.pi_pos)) (by linarith only [hδ_lt])) (by norm_num)
      have hp := lt_of_lt_of_le hpos hlo
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle (hw₂_ph_full.dirichletEnergy_nonneg (by norm_num))
      rw [show ((1 / 20 : ℝ) / 2) = 1 / 40 by norm_num] at h0
      rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
    obtain ⟨y₂, hy₂_20, hy₂_pos⟩ := exists_pos_of_dirichletEnergy_pos (by norm_num : (0 : ℝ) < 1 / 20) hI₂_40
    have hy₂_25 : y₂ ∈ Metric.ball b_d ((100 * S') / 4) :=
      Metric.ball_subset_ball (by linarith only [hS'_ge]) hy₂_20
    intro w hw_16
    have hw_25 : w ∈ Metric.ball b_d ((100 * S') / 4) := by
      rw [mem_ball, dist_eq_norm]
      have hδ_lt : Real.exp (-S) ≤ 1 / 1000 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp S, hS_ge10])
      calc ‖w - b_d‖ ≤ ‖w‖ + ‖b_d‖ := norm_sub_le _ _
        _ < (100 * S') / 4 := by linarith only [hw_16, hbd_norm, hδ_lt, hS'_ge]
    have hw₁_bd : w₁ w ≤ (10 : ℝ) ^ 9 * S' * Real.sqrt S' := by
      rcases eq_or_lt_of_le (hw₁_ph_full.nonneg w (Metric.ball_subset_ball (by linarith only [hS'_ge, hR1_lt]) hw_25)) with h0 | hpos
      · rw [← h0]; positivity
      · have hlow := lemma_4_1_a_pos_support_lower hw₁_ph_full hw₂_ph_full hdisj_full
          (by positivity : 0 < 100 * S') hR1_lt hw_25 hpos le_rfl hy₂_25 hy₂_pos
        have hcomb := hlow.trans hde_w₁_R1
        have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
        have hsq : (w₁ w) ^ 2 ≤ ((10 : ℝ) ^ 9 * S' * Real.sqrt S') ^ 2 := by
          have hm0 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 8 * Real.pi)
          have hml : (8 * Real.pi) * ((1 / (8 * Real.pi)) * (w₁ w) ^ 2) = (w₁ w) ^ 2 := by
            field_simp [Real.pi_pos.ne']
          rw [hml] at hm0
          have hr_sq : ((10 : ℝ) ^ 9 * S' * Real.sqrt S') ^ 2 = (10 : ℝ) ^ 18 * (S') ^ 3 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [hr_sq]
          have hS'3 : 0 ≤ (S') ^ 3 := by positivity
          nlinarith only [hm0, hpi4, Real.pi_pos, hS'3]
        have hnn_r : 0 ≤ (10 : ℝ) ^ 9 * S' * Real.sqrt S' := by positivity
        nlinarith only [hsq, hpos, hnn_r]
    rw [hw₁_def w] at hw₁_bd
    unfold logPos at hw₁_bd
    have hlog_le : Real.log (‖P.eval w - A_d‖ / r_d) ≤ (10 : ℝ) ^ 9 * S' * Real.sqrt S' :=
      (le_max_right _ _).trans hw₁_bd
    rcases eq_or_lt_of_le (norm_nonneg (P.eval w - A_d)) with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · have hexp_le := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos hpos hrd_pos)] at hexp_le
      have hm := (div_le_iff₀ hrd_pos).mp hexp_le
      exact hm.trans (mul_le_of_le_one_right (Real.exp_pos _).le hrd_lt1.le)
  let E_d : ℂ → ℂ := fun z => P.eval z - A_d * (1 - Complex.exp (-z / A_d))
  have hEd_entire : Differentiable ℂ E_d :=
    P.differentiable.sub ((differentiable_const A_d).mul
      ((differentiable_const 1).sub (Complex.differentiable_exp.comp (differentiable_id.neg.div_const A_d))))
  set M₁_2 : ℝ := Real.exp (-S / 1000)
  set M₃_2 : ℝ := Real.exp ((10 : ℝ) ^ 10 * S' * Real.sqrt S')
  have hM12_le : M₁_2 ≤ M₃_2 := Real.exp_le_exp.mpr (by
    have h1 : 0 ≤ (10 : ℝ) ^ 10 * S' * Real.sqrt S' := by positivity
    linarith only [hS_ge10, h1])
  have hEd_16 : ∀ w ∈ Metric.closedBall (0 : ℂ) (16 * S'), ‖E_d w‖ ≤ M₃_2 := by
    intro w hw
    have hw_le : ‖w‖ ≤ 16 * S' := mem_closedBall_zero_iff.mp hw
    have h1 := hmacro w hw_le
    have h2 : ‖A_d * Complex.exp (-w / A_d)‖ ≤ Real.exp (16 * S') := by
      rw [norm_mul, hA, one_mul, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (-w / A_d).re ≤ ‖-w / A_d‖ := Complex.re_le_norm _
        _ = ‖w‖ := by rw [norm_div, norm_neg, hA, div_one]
        _ ≤ 16 * S' := hw_le
    have hEd_split : E_d w = (P.eval w - A_d) + A_d * Complex.exp (-w / A_d) := by dsimp [E_d]; ring
    rw [hEd_split]
    have hrt_ge10 : (10 : ℝ) ≤ Real.sqrt S' := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hS'_ge]
    have h16_le : 16 * S' ≤ (10 : ℝ) ^ 9 * S' * Real.sqrt S' := by nlinarith only [hS'_ge, hrt_ge10]
    have hsum_le : Real.exp ((10 : ℝ) ^ 9 * S' * Real.sqrt S') + Real.exp (16 * S') ≤ M₃_2 := by
      dsimp [M₃_2]
      have ha : Real.exp (16 * S') ≤ Real.exp ((10 : ℝ) ^ 9 * S' * Real.sqrt S') := Real.exp_le_exp.mpr h16_le
      have h2_exp : (2 : ℝ) ≤ Real.exp (9 * (10 : ℝ) ^ 9 * S' * Real.sqrt S') := by
        have hnn : (1 : ℝ) ≤ 9 * (10 : ℝ) ^ 9 * S' * Real.sqrt S' := by nlinarith only [hS'_ge, hrt_ge10]
        linarith [Real.add_one_le_exp (9 * (10 : ℝ) ^ 9 * S' * Real.sqrt S')]
      have hm := mul_le_mul_of_nonneg_right h2_exp (Real.exp_pos ((10 : ℝ) ^ 9 * S' * Real.sqrt S')).le
      rw [← Real.exp_add] at hm
      have heq : 9 * (10 : ℝ) ^ 9 * S' * Real.sqrt S' + (10 : ℝ) ^ 9 * S' * Real.sqrt S' =
          (10 : ℝ) ^ 10 * S' * Real.sqrt S' := by ring
      rw [heq] at hm
      linarith only [ha, hm]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans hsum_le)
  have htc2 := three_circles_closedBall
    (r₁ := 1 / 60) (r₂ := 4 * S') (r₃ := 16 * S') (R := 17 * S')
    (M₁ := M₁_2) (M₃ := M₃_2)
    (by norm_num) (by linarith only [hS'_ge]) (by linarith only [hS'_ge]) (by linarith only [hS'_ge])
    (Real.exp_pos _) hM12_le
    hEd_entire.differentiableOn
    (fun w hw => hmicro w (mem_closedBall_zero_iff.mp hw)) hEd_16
  have happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * S' →
      ‖P.eval z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') := by
    intro z hz
    have h1 := htc2 z (mem_closedBall_zero_iff.mpr hz)
    set θ₂ : ℝ := Real.log ((4 * S') / (1 / 60)) / Real.log ((16 * S') / (1 / 60))
    have h960_gt1 : 1 < (16 * S') / (1 / 60) := by linarith only [hS'_ge]
    have hlog960_pos : 0 < Real.log ((16 * S') / (1 / 60)) := Real.log_pos h960_gt1
    have hθ₂_le1 : θ₂ ≤ 1 := by
      dsimp [θ₂]
      exact (div_le_one hlog960_pos).mpr
        (Real.log_le_log (by positivity) (by linarith only [hS'_ge]))
    have h1mθ₂_ge : (10 : ℝ)⁻¹ ^ 17 ≤ 1 - θ₂ := by
      have hdiff : 1 - θ₂ = Real.log 4 / Real.log (960 * S') := by
        dsimp [θ₂]
        have hr1 : (4 * S') / (1 / 60 : ℝ) = 240 * S' := by ring
        have hr2 : (16 * S') / (1 / 60 : ℝ) = 960 * S' := by ring
        rw [hr1, hr2]
        have h960 : (960 * S' : ℝ) = 4 * (240 * S') := by ring
        have hpos240 : 0 < 240 * S' := by positivity
        have hlg_pos : 0 < Real.log (960 * S') := Real.log_pos (by linarith only [hS'_ge])
        rw [one_sub_div hlg_pos.ne', h960, Real.log_mul (by norm_num) hpos240.ne']
        ring
      rw [hdiff]
      have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
        have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) this)
      have hlog960_le : Real.log (960 * S') ≤ (10 : ℝ) ^ 17 := by
        have h960_exp : 960 * S' ≤ Real.exp ((10 : ℝ) ^ 17) := by
          dsimp [S']
          have h3840 : (3840 : ℝ) ≤ Real.exp (2 * (10 : ℝ) ^ 16) := by
            linarith [Real.add_one_le_exp (2 * (10 : ℝ) ^ 16)]
          have hm := mul_le_mul_of_nonneg_left h3840 (Real.exp_pos (8 * (10 : ℝ) ^ 16)).le
          rw [← Real.exp_add] at hm
          exact (by ring_nf : 960 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) = Real.exp (8 * (10 : ℝ) ^ 16) * 3840).le.trans
            (hm.trans_eq (by congr 1; norm_num))
        exact (Real.log_le_log (by positivity) h960_exp).trans_eq (Real.log_exp _)
      have hlg960_pos : 0 < Real.log (960 * S') := Real.log_pos (by linarith only [hS'_ge])
      calc (10 : ℝ)⁻¹ ^ 17 = 1 / (10 : ℝ) ^ 17 := by norm_num
        _ ≤ 1 / Real.log (960 * S') := div_le_div_of_nonneg_left zero_le_one hlg960_pos hlog960_le
        _ ≤ Real.log 4 / Real.log (960 * S') := div_le_div_of_nonneg_right hlog4_ge1 hlg960_pos.le
    have hexp_10_6 : (10 : ℝ)⁻¹ ^ 6 = Real.exp (-Real.log ((10 : ℝ) ^ 6)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hexp_10_6, ← Real.exp_add]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hM12_def : M₁_2 = Real.exp (-S / 1000) := rfl
    have hM32_def : M₃_2 = Real.exp ((10 : ℝ) ^ 10 * S' * Real.sqrt S') := rfl
    rw [hM12_def, hM32_def, Real.log_exp, Real.log_exp]
    have hm1 : (1 - θ₂) * (-S / 1000) ≤ -((10 : ℝ)⁻¹ ^ 20 * S) := by
      have ha := mul_le_mul_of_nonneg_right h1mθ₂_ge (by positivity : 0 ≤ S / 1000)
      linarith only [ha, show (1 - θ₂) * (-S / 1000) = -((1 - θ₂) * (S / 1000)) by ring,
        show (10 : ℝ)⁻¹ ^ 17 * (S / 1000) = (10 : ℝ)⁻¹ ^ 20 * S by norm_num; ring]
    have hm2 : θ₂ * ((10 : ℝ) ^ 10 * S' * Real.sqrt S') ≤ (10 : ℝ) ^ 10 * S' * Real.sqrt S' :=
      mul_le_of_le_one_left (by positivity) hθ₂_le1
    have hS'_32 : S' * Real.sqrt S' = 8 * Real.exp (1200 * (10 : ℝ) ^ 14) := by
      dsimp [S']
      have hsq : 4 * Real.exp (8 * (10 : ℝ) ^ 16) = (2 * Real.exp (4 * (10 : ℝ) ^ 16)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      rw [hsq, Real.sqrt_sq (by positivity)]
      calc (2 * Real.exp (4 * (10 : ℝ) ^ 16)) ^ 2 * (2 * Real.exp (4 * (10 : ℝ) ^ 16))
          = 8 * ((Real.exp (4 * (10 : ℝ) ^ 16)) ^ 3) := by ring
        _ = 8 * Real.exp (1200 * (10 : ℝ) ^ 14) := by
            rw [← Real.exp_nat_mul]; congr 2; norm_num
    have hmargin1 : (10 : ℝ) ^ 10 * S' * Real.sqrt S' + 4 * S' + Real.log ((10 : ℝ) ^ 6) ≤
        Real.exp (1201 * (10 : ℝ) ^ 14) := by
      rw [mul_assoc ((10 : ℝ) ^ 10) S' (Real.sqrt S'), hS'_32]
      have h4S' : 4 * S' ≤ 16 * Real.exp (1200 * (10 : ℝ) ^ 14) := by
        dsimp [S']
        have : Real.exp (8 * (10 : ℝ) ^ 16) ≤ Real.exp (1200 * (10 : ℝ) ^ 14) :=
          Real.exp_le_exp.mpr (by norm_num)
        linarith only [this]
      have hlg10 : Real.log ((10 : ℝ) ^ 6) ≤ (10 : ℝ) ^ 6 * Real.exp (1200 * (10 : ℝ) ^ 14) := by
        have h1 : Real.log ((10 : ℝ) ^ 6) ≤ (10 : ℝ) ^ 6 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have h2 : (1 : ℝ) ≤ Real.exp (1200 * (10 : ℝ) ^ 14) := Real.one_le_exp (by norm_num)
        nlinarith only [h1, h2]
      have hbig : (9 * (10 : ℝ) ^ 10 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 14) := by
        have := Real.add_one_le_exp ((10 : ℝ) ^ 14)
        norm_num at this ⊢; linarith only [this]
      have hm := mul_le_mul_of_nonneg_left hbig (Real.exp_pos (1200 * (10 : ℝ) ^ 14)).le
      rw [← Real.exp_add] at hm
      have heq : 1200 * (10 : ℝ) ^ 14 + (10 : ℝ) ^ 14 = 1201 * (10 : ℝ) ^ 14 := by norm_num
      rw [heq] at hm
      have hpos_e := Real.exp_pos (1200 * (10 : ℝ) ^ 14)
      linarith only [h4S', hlg10, hm, hpos_e,
        show (10 : ℝ) ^ 10 * (8 * Real.exp (1200 * (10 : ℝ) ^ 14)) =
          8 * (10 : ℝ) ^ 10 * Real.exp (1200 * (10 : ℝ) ^ 14) by ring]
    have hmargin2 : Real.exp (1201 * (10 : ℝ) ^ 14) ≤ (10 : ℝ)⁻¹ ^ 20 * S := by
      dsimp [S]
      have h10_20 : (10 : ℝ) ^ 20 ≤ Real.exp (4 * (10 : ℝ) ^ 14) := by
        have ha : (10 : ℝ) ^ 10 ≤ Real.exp (2 * (10 : ℝ) ^ 14) := by
          have := Real.add_one_le_exp (2 * (10 : ℝ) ^ 14)
          norm_num at this ⊢; linarith only [this]
        have hp := pow_le_pow_left₀ (by norm_num) ha 2
        rw [← Real.exp_nat_mul] at hp
        exact (by norm_num : (10 : ℝ) ^ 20 ≤ ((10 : ℝ) ^ 10) ^ 2).trans
          (hp.trans_eq (by congr 1; norm_num))
      have hm := mul_le_mul_of_nonneg_right h10_20 (Real.exp_pos (1201 * (10 : ℝ) ^ 14)).le
      rw [← Real.exp_add] at hm
      have hm' : (10 : ℝ) ^ 20 * Real.exp (1201 * (10 : ℝ) ^ 14) ≤ Real.exp (1205 * (10 : ℝ) ^ 14) :=
        hm.trans_eq (by congr 1; norm_num)
      have hm'' := mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 20)
      have hl : (10 : ℝ)⁻¹ ^ 20 * ((10 : ℝ) ^ 20 * Real.exp (1201 * (10 : ℝ) ^ 14)) =
          Real.exp (1201 * (10 : ℝ) ^ 14) := by norm_num; ring
      rwa [hl] at hm''
    calc (1 - θ₂) * (-S / 1000) + θ₂ * ((10 : ℝ) ^ 10 * S' * Real.sqrt S')
        ≤ -((10 : ℝ)⁻¹ ^ 20 * S) + (10 : ℝ) ^ 10 * S' * Real.sqrt S' := add_le_add hm1 hm2
      _ ≤ -Real.exp (1201 * (10 : ℝ) ^ 14) +
            (Real.exp (1201 * (10 : ℝ) ^ 14) - 4 * S' - Real.log ((10 : ℝ) ^ 6)) :=
          (add_le_add (neg_le_neg hmargin2) (by linarith only [hmargin1]))
      _ = -Real.log ((10 : ℝ) ^ 6) + (-4 * S') := by ring
  have hclear : ∀ j : Fin (d - 1), 2 * S' < ‖c j‖ := by
    intro j
    by_contra hle; push Not at hle
    have hA_ne : A_d ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
    have hEd_deriv : deriv E_d (c j) = P.derivative.eval (c j) - Complex.exp (-c j / A_d) := by
      have h1 : HasDerivAt (fun w : ℂ => P.eval w) (P.derivative.eval (c j)) (c j) := P.hasDerivAt (c j)
      have h2 : HasDerivAt (fun w : ℂ => -w / A_d) (-(1 / A_d)) (c j) :=
        ((hasDerivAt_id (c j)).neg.div_const A_d).congr_deriv (by ring)
      have h3 : HasDerivAt (fun w : ℂ => A_d * (1 - Complex.exp (-w / A_d))) (Complex.exp (-c j / A_d)) (c j) := by
        have he := (Complex.hasDerivAt_exp (-c j / A_d)).comp (c j) h2
        exact (((hasDerivAt_const (c j) (1 : ℂ)).sub he).const_mul A_d).congr_deriv (by field_simp [hA_ne]; ring)
      exact (h1.sub h3).deriv
    have hP'_cj : P.derivative.eval (c j) = 0 := by
      dsimp [P]; rw [derivative_eval_criticalPolynomial]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [div_self (hc_ne j), sub_self])
    have hcauchy := DualSmale.Sec6.cauchy_deriv_bound_on_ball hEd_entire
      (R := 2 * S') (r := 2 * S') (M := (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S'))
      (by positivity) (by positivity)
      (fun z hz => happrox z (by linarith only [hz])) hle
    rw [hEd_deriv, hP'_cj, zero_sub, norm_neg, Complex.norm_exp] at hcauchy
    have hlo : Real.exp (-2 * S') ≤ Real.exp ((-c j / A_d).re) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : |(-c j / A_d).re| ≤ 2 * S' := by
        calc |(-c j / A_d).re| ≤ ‖-c j / A_d‖ := Complex.abs_re_le_norm _
          _ = ‖c j‖ := by rw [norm_div, norm_neg, hA, div_one]
          _ ≤ 2 * S' := hle
      linarith only [(abs_le.mp h1).1]
    have hhi : (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / (2 * S') < Real.exp (-2 * S') := by
      have h1 : (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * S') / (2 * S') ≤ Real.exp (-4 * S') := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * S')]
        have hpos := Real.exp_pos (-4 * S')
        nlinarith only [hS'_ge, hpos]
      have h2 : Real.exp (-4 * S') < Real.exp (-2 * S') :=
        Real.exp_lt_exp.mpr (by linarith only [hS'_ge])
      exact lt_of_le_of_lt h1 h2
    linarith only [hcauchy, hlo, hhi]
  exact ⟨u₀, hu₀_norm, hvarG, happrox, hclear⟩

end DualSmale.Step5a
end
