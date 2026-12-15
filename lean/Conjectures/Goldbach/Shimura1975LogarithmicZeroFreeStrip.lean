import Mathlib

open Filter Topology Complex
set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.Shimura1975LogarithmicZeroFreeStrip : (by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∃ C : ℝ, 0 < C ∧ ∀ t σ : ℝ, 4 ≤ |t| → 1 < σ → σ ≤ 9/8 →
        A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) ∧
        ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 → L ((β : ℂ) + t * Complex.I) = 0 →
          A ((σ : ℂ) + t * Complex.I) ≤ C * Real.log (12 * (1 + |t|)) - 1/(σ-β)) →
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
        1 - c / Real.log (12 * (1 + |s.im|)) ≤ s.re → L s ≠ 0)) := by
  intro L hL hn F A hp he
  obtain ⟨C,hC,H⟩ := he
  let G := Function.update (fun s : ℂ => (s-1)*F s) 1 (L 1)
  have dF (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ F s :=
    (differentiableAt_riemannZeta hs).mul (hL s)
  have eqG (s : ℂ) (hs : s ≠ 1) : G =ᶠ[𝓝 s] fun z => (z-1)*F z := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact Function.update_of_ne hz _ _
  have dG (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ G s :=
    (((differentiableAt_id.sub_const (1 : ℂ)).mul (dF s hs))).congr_of_eventuallyEq (eqG s hs)
  have ag : AnalyticAt ℂ G 1 := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using dG z hz
    · simpa only [G, continuousAt_update_same, F, mul_assoc, one_mul] using
        riemannZeta_residue_one.mul ((hL 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have gn : G 1 ≠ 0 := by simpa [G] using hn 1 (by simp)
  let R := fun x : ℝ => -(deriv G x / G x).re
  have cr : ContinuousAt R 1 := by
    have h := (continuous_re.continuousAt.comp (ag.deriv.continuousAt.div ag.continuousAt gn)).neg.tendsto
    exact h.comp (show Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 1) (𝓝 1) by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)))
  let B := |R 1| + 1
  have b : 0 < B := by unfold B; positivity
  obtain ⟨δ,hd,hd'⟩ := Metric.mem_nhds_iff.mp
    (cr.eventually (gt_mem_nhds (show R 1 < B by unfold B; linarith [le_abs_self (R 1)])))
  have pole (x : ℝ) (hx : 1 < x) (hδ : x-1 < δ) : A x ≤ 1/(x-1)+B := by
    have hR : R x < B := hd' (show x ∈ Metric.ball (1 : ℝ) δ by
      rwa [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx)])
    have ne : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
    have nz : F x ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hx.le) (hn _ hx.le)
    have e : deriv G x / G x = ((1/(x-1) : ℝ) : ℂ) + deriv F x / F x := by
      rw [(eqG x ne).deriv_eq, (eqG x ne).eq_of_nhds,
        deriv_fun_mul (c := fun z : ℂ => z-1) (by fun_prop) (dF x ne)]
      simp only [deriv_sub_const, deriv_id'', one_mul, ofReal_div, ofReal_one, ofReal_sub]
      field_simp [sub_ne_zero.mpr ne]
    unfold R at hR
    rw [e, add_re, ofReal_re] at hR
    unfold A
    linarith
  let U := {p : ℝ × ℝ | L (p.1 + p.2 * I) ≠ 0}
  have ou : IsOpen U := isOpen_ne_fun (hL.continuous.comp (by fun_prop)) continuous_const
  obtain ⟨u,v,hu,_,su,sv,uv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ))) (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) ou (by
      intro p h
      apply hn
      simp [show p.1 = 1 from h.1])
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (su (Set.mem_singleton (1 : ℝ))))
  let a := min (min (δ/2) (r/2)) (min (1/8) (1/(32*(B+C))))
  have ha : 0 < a := by unfold a; positivity
  have hab : a * (32*(B+C)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 32*(B+C))).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a/8, by positivity, ?_⟩
  intro s hs hz
  have lt : s.re < 1 := lt_of_not_ge fun h => hn s h hz
  let T := Real.log (12*(1+|s.im|))
  have ht : 1 ≤ T := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9, abs_nonneg s.im])
  have tp : 0 < T := by linarith
  let x := a/T
  have xp : 0 < x := by unfold x; positivity
  have xa : x ≤ a := div_le_self ha.le ht
  have xs : 1 - s.re ≤ x/8 := by
    change 1 - a/8/T ≤ s.re at hs
    unfold x
    rw [div_right_comm] at hs
    linarith
  have xd : x ≤ δ/2 := xa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have xr : x ≤ r/2 := xa.trans ((min_le_left _ _).trans (min_le_right _ _))
  have xm : x ≤ 1/8 := xa.trans ((min_le_right _ _).trans (min_le_left _ _))
  by_cases low : |s.im| ≤ 4
  · have hu' : s.re ∈ u := hr' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr lt)]
      linarith)
    have h : L (s.re + s.im * I) ≠ 0 := uv (a := (s.re,s.im)) ⟨hu', sv (abs_le.mp low)⟩
    exact h (by rwa [re_add_im])
  have hi : 4 ≤ |s.im| := le_of_not_ge low
  have j : 1 < 1+x := by linarith
  have k : 1+x ≤ 9/8 := by linarith
  have h1 := pole _ j (by linarith)
  rw [add_sub_cancel_left] at h1
  have h2 := (H _ _ hi j k).2 s.re (by linarith) lt.le (by rwa [re_add_im])
  have h3 := (H (2*s.im) _ (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith) j k).1
  rw [ofReal_mul, ofReal_ofNat] at h3
  have lg : Real.log (12*(1+|2*s.im|)) ≤ 2*T := by
    unfold T
    rw [two_mul (Real.log _), ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_nonneg s.im]
  have key : 4*(1/(1+x-s.re)) ≤ 3*(1/x)+3*B+6*(C*T) := by
    unfold T
    linarith only [hp _ s.im j,h1,h2,h3,mul_le_mul_of_nonneg_left lg hC.le]
  have cost : 8/9 ≤ 1/(1+x-s.re)*x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1+x-s.re)]
    linarith
  have bx := mul_le_mul_of_nonneg_left xa b.le
  have tx : T*x = a := by unfold x; field_simp
  have aux : C*T*x = C*a := by rw [mul_assoc, tx]
  have fin := mul_le_mul_of_nonneg_right key xp.le
  simp only [add_mul, mul_assoc (3 : ℝ) (1/x) x, one_div_mul_cancel xp.ne'] at fin
  nlinarith only [fin,cost,aux,bx,hab,mul_pos ha b]
