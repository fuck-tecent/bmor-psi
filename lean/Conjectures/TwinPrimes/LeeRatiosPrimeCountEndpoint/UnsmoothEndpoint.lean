import Mathlib
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.RatiosMoment

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! ### Unsmoothing and prime-pair endpoint limits (Sections 6–7 of Lee v2) -/

/-! #### Elementary helpers -/

lemma theta_lt_seven_eighths {θ : ℝ} (hθ : θ < (39 - Real.sqrt 177) / 32) : θ < 7 / 8 := by
  have h11 : (11 : ℝ) < Real.sqrt 177 := by
    have hsq : Real.sqrt 177 ^ 2 = 177 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 177 := Real.sqrt_nonneg 177
    nlinarith
  linarith

lemma norm_add_sq_ge_sub_two_mul (a b : ℂ) :
    ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) ≤ ‖a + b‖ ^ 2 := by
  have htri : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
    have h := norm_sub_le (a + b) b
    rw [add_sub_cancel_right] at h
    linarith
  rcases le_total ‖a‖ ‖b‖ with h | h
  · nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg ‖a + b‖]
  · nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg ‖b‖]

lemma abs_HFun_le_one (v : ℝ) : |HFun v| ≤ 1 := by
  by_cases hv : (1 : ℝ) / 4 ≤ |v|
  · rw [HFun_eq_zero_of_abs_ge hv, abs_zero]; norm_num
  · push Not at hv
    have h0 : HFun (1 / 4) = 0 := HFun_eq_zero_of_abs_ge (by norm_num)
    have hlip := HFun_lipschitz v (1 / 4)
    rw [h0, sub_zero] at hlip
    have hle : |v - 1 / 4| ≤ 1 / 2 := by
      rw [abs_lt] at hv; rw [abs_le]; constructor <;> linarith
    linarith

lemma abs_log_one_add_sub_le_sq {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have h1 : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
    linarith
  have h2 : u - u ^ 2 ≤ Real.log (1 + u) := by
    have hlb := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + u)
    have hpos : (0 : ℝ) < 1 + u := by linarith
    have halg : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [le_sub_iff_add_le, ← sub_nonneg]
      have heq : 1 - (u - u ^ 2 + (1 + u)⁻¹) = u ^ 3 / (1 + u) := by
        field_simp [hpos.ne']; ring
      rw [heq]; positivity
    linarith
  rw [abs_le]; constructor <;> linarith

lemma real_log_le_ten_rpow_tenth {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 10 * u ^ (1 / 10 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have h1 : Real.log (u ^ (1 / 10 : ℝ)) ≤ u ^ (1 / 10 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (1 / 10 : ℝ))
    linarith
  rw [Real.log_rpow hu0] at h1
  linarith

/-! #### Asymptotic for `Jfun` and replacement of the shifted weight -/

/-- Under `LeeMixed.H θ ν`, `Jfun h M lam x → S_even h * KWa h M lam` for sufficiently large `M`. -/
theorem Jfun_tendsto {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν)
    {h M : ℕ} (hh : 0 < h) (hM6 : 6 ≤ M) (hMν : (32 : ℝ) ≤ ((M - 5 : ℕ) : ℝ) * ν)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam < kappaH h) :
    Tendsto (fun x : ℝ => Jfun h M lam x) atTop (𝓝 (S_even h * KWa h M lam)) := by
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hM5 : 5 ≤ M := by omega
  have hθ78 : θ < 7 / 8 := theta_lt_seven_eighths hθ2
  set ε : ℝ := (7 / 8 - θ) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hθε : θ + ε < 1 := by dsimp only [ε]; linarith
  -- Auxiliary: for either sign `sgn ∈ {1, -1}`, `sgn * Jfun ≥ sgn * S_even h * KWa - O(x^{-ε})`
  have hsign (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
      ∃ C X₁ : ℝ, 0 < C ∧ 2 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
        sgn * (S_even h * KWa h M lam) - C * x ^ (-ε) ≤ sgn * Jfun h M lam x := by
    obtain ⟨X_sep, hXsep2, hsep⟩ := separate_gap hh hM1 hlam1 hlam2 hsgn
    obtain ⟨C_Q, X_Q, hCQ, hXQ2, hQ⟩ := Q_evaluation hθ1 hθ2 hν1 hν2 hH hh hM6 hMν hlam1 hlam2 hsgn hε hθε
    obtain ⟨C_mix, hCmix, hmix⟩ := mixed_pole_integral_le (h := h) hM5 hlam1 hsgn
    set C : ℝ := (C_Q + 2 * C_mix) / (2 * Real.pi)
    refine ⟨C, max X_sep X_Q, by positivity, hXsep2.trans (le_max_left _ _), fun x hx => ?_⟩
    have hx_sep : X_sep ≤ x := (le_max_left _ _).trans hx
    have hx_Q : X_Q ≤ x := (le_max_right _ _).trans hx
    have hx2 : 2 ≤ x := hXsep2.trans hx_sep
    have hx0 : 0 < x := by linarith
    set T : ℝ := 2 * Real.pi * x
    have hT0 : 0 < T := by positivity
    -- Lower bound `Ifun ≥ ∫ g ‖Q‖² - 2 ∫ g ‖Q‖ ‖R‖`
    have hIfun_lb : (∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2) -
          2 * (∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)) ≤
        Ifun h M lam sgn x := by
      have hint_Q := integrableOn_gFun_Qfun_sq (h := h) hM3 hlam1 hsgn hx0
      have hint_QR := integrableOn_gFun_Qfun_Rfun (h := h) hM5 hlam1 hsgn hx0
      have hint_P : IntegrableOn (fun t : ℝ => gFun h sgn (t / T) * ‖Pfun M lam x t‖ ^ 2) (Set.Ioi 0) volume := by
        have hP_bd : ∀ t : ℝ, ‖Pfun M lam x t‖ ^ 2 ≤
            2 * ‖Qfun M lam x t‖ ^ 2 + 2 * ‖Rfun M lam x t‖ ^ 2 := by
          intro t
          rw [Pfun_eq_Qfun_add_Rfun hM3 hlam1 hx0 t]
          have h1 := norm_add_le (Qfun M lam x t) (Rfun M lam x t)
          nlinarith [sq_nonneg (‖Qfun M lam x t‖ - ‖Rfun M lam x t‖), norm_nonneg (Qfun M lam x t + Rfun M lam x t)]
        have hint_R : IntegrableOn (fun t : ℝ => gFun h sgn (t / T) * ‖Rfun M lam x t‖ ^ 2) (Set.Ioi 0) volume := by
          obtain ⟨C_R, hCR, hR⟩ := norm_Rfun_le M hlam1
          have hhg : Integrable (fun t : ℝ => gFun h sgn (t / T)) volume := by
            have := (integrable_gFun (h := h) hsgn).comp_mul_left' (inv_ne_zero hT0.ne')
            simpa [div_eq_inv_mul] using this
          refine (hhg.const_mul ((C_R * x ^ (1 / 2 : ℝ)) ^ 2)).integrableOn.mono'
            (((continuous_gFun h sgn).comp (continuous_id.div_const T)).mul
              ((continuous_Rfun hM1 hlam1 hx0).norm.pow 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn _) (sq_nonneg _))]
          have hRt : ‖Rfun M lam x t‖ ≤ C_R * x ^ (1 / 2 : ℝ) := by
            have h1 := hR x hx0 t
            have hden : (1 : ℝ) ≤ (1 + |t|) ^ M := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t))
            calc ‖Rfun M lam x t‖ ≤ C_R * x ^ (1 / 2 : ℝ) / (1 + |t|) ^ M := h1
              _ ≤ C_R * x ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
              _ = C_R * x ^ (1 / 2 : ℝ) := div_one _
          have hsq : ‖Rfun M lam x t‖ ^ 2 ≤ (C_R * x ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hRt 2
          calc gFun h sgn (t / T) * ‖Rfun M lam x t‖ ^ 2
              ≤ gFun h sgn (t / T) * (C_R * x ^ (1 / 2 : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (gFun_nonneg hsgn _)
            _ = (C_R * x ^ (1 / 2 : ℝ)) ^ 2 * gFun h sgn (t / T) := by ring
        have hcont_P : Continuous (fun t : ℝ => gFun h sgn (t / T) * ‖Pfun M lam x t‖ ^ 2) := by
          refine ((continuous_gFun h sgn).comp (continuous_id.div_const T)).mul ?_
          have hP_eq : Pfun M lam x = fun t => Qfun M lam x t + Rfun M lam x t :=
            funext fun t => Pfun_eq_Qfun_add_Rfun hM3 hlam1 hx0 t
          rw [hP_eq]
          exact ((continuous_Qfun hM3 hlam1 hx0).add (continuous_Rfun hM1 hlam1 hx0)).norm.pow 2
        refine ((hint_Q.const_mul 2).add (hint_R.const_mul 2)).mono' hcont_P.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn _) (sq_nonneg _))]
        calc gFun h sgn (t / T) * ‖Pfun M lam x t‖ ^ 2
            ≤ gFun h sgn (t / T) * (2 * ‖Qfun M lam x t‖ ^ 2 + 2 * ‖Rfun M lam x t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hP_bd t) (gFun_nonneg hsgn _)
          _ = 2 * (gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2) + 2 * (gFun h sgn (t / T) * ‖Rfun M lam x t‖ ^ 2) := by ring
      rw [← integral_const_mul, ← integral_sub hint_Q (hint_QR.const_mul 2)]
      unfold Ifun
      refine MeasureTheory.setIntegral_mono_on (hint_Q.sub (hint_QR.const_mul 2)) hint_P measurableSet_Ioi fun t _ => ?_
      rw [Pfun_eq_Qfun_add_Rfun hM3 hlam1 hx0 t]
      have h1 := norm_add_sq_ge_sub_two_mul (Qfun M lam x t) (Rfun M lam x t)
      have h2 := mul_le_mul_of_nonneg_left h1 (gFun_nonneg (h := h) hsgn (t / T))
      linarith
    have hsep_x := hsep x hx_sep
    have hQ_x := (abs_le.mp (hQ x hx_Q)).1
    have hmix_x := hmix x hx2
    -- Combine: `T * sgn * Jfun ≥ T * sgn * S * KWa - C_Q * x^{θ+1/8+ε} - 2 * C_mix * x^{-23/16}`
    have hexp_le : x ^ (-(23 / 16 : ℝ)) ≤ x ^ (θ + 1 / 8 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hcomb : T * (sgn * (S_even h * KWa h M lam)) - (C_Q + 2 * C_mix) * x ^ (θ + 1 / 8 + ε) ≤
        T * (sgn * Jfun h M lam x) := by
      have h1 : Dfun M lam x + sgn * T * S_even h * KWa h M lam - C_Q * x ^ (θ + 1 / 8 + ε) -
            2 * (C_mix * x ^ (-(23 / 16 : ℝ))) ≤
          Dfun M lam x + sgn * T * Jfun h M lam x := by linarith
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hcomb hT0.le
    have hpow_div : x ^ (θ + 1 / 8 + ε) / x = x ^ (-ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx0]
      congr 1; dsimp only [ε]; ring
    have hLHS_eq : (T * (sgn * (S_even h * KWa h M lam)) - (C_Q + 2 * C_mix) * x ^ (θ + 1 / 8 + ε)) / T =
        sgn * (S_even h * KWa h M lam) - C * x ^ (-ε) := by
      rw [sub_div, mul_div_cancel_left₀ _ hT0.ne']
      congr 1
      dsimp only [C, T]
      calc (C_Q + 2 * C_mix) * x ^ (θ + 1 / 8 + ε) / (2 * Real.pi * x)
          = ((C_Q + 2 * C_mix) / (2 * Real.pi)) * (x ^ (θ + 1 / 8 + ε) / x) := by ring
        _ = ((C_Q + 2 * C_mix) / (2 * Real.pi)) * x ^ (-ε) := by rw [hpow_div]
    rw [hLHS_eq, mul_div_cancel_left₀ _ hT0.ne'] at hdiv
    exact hdiv
  obtain ⟨C₁, X₁, hC₁, hX₁2, hlo⟩ := hsign 1 (by norm_num)
  obtain ⟨C₂, X₂, hC₂, hX₂2, hhi⟩ := hsign (-1) (by norm_num)
  have hzero : Tendsto (fun x : ℝ => (max C₁ C₂) * x ^ (-ε)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hε).const_mul (max C₁ C₂)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp hzero) δ hδ
  refine ⟨max (max X₁ X₂) X₃, fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : X₃ ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith [hX₁2.trans hx1]
  have h1 := hlo x hx1
  have h2 := hhi x hx2
  simp only [one_mul, neg_one_mul] at h1 h2
  have h3 : max C₁ C₂ * x ^ (-ε) < δ := by
    have := hX₃ x hx3
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_trans hC₁.le (le_max_left _ _)) (Real.rpow_nonneg hx0.le _))] at this
  have h4 : C₁ * x ^ (-ε) ≤ max C₁ C₂ * x ^ (-ε) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _)
  have h5 : C₂ * x ^ (-ε) ≤ max C₁ C₂ * x ^ (-ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit positive smooth-like weight `w(u) = (polyW M lam u)² * aWeight h u`. -/
def wFun (h M : ℕ) (lam u : ℝ) : ℝ :=
  if 1 < u ∧ u < lam then (polyW M lam u) ^ 2 * aWeight h u else 0

lemma wFun_eq_zero_of_notMem {h M : ℕ} {lam u : ℝ} (hu : u ∉ Set.Ioo 1 lam) :
    wFun h M lam u = 0 := by
  unfold wFun
  rw [Set.mem_Ioo] at hu
  simp [hu]

lemma wFun_eq_mul_of_mem {h M : ℕ} {lam u : ℝ} (hu : u ∈ Set.Ioo 1 lam) :
    wFun h M lam u = (polyW M lam u) ^ 2 * aWeight h u := by
  unfold wFun
  simp [hu.1, hu.2]

lemma wFun_eq_mul_of_pos {h M : ℕ} (hM : 1 ≤ M) {lam u : ℝ} :
    wFun h M lam u = (polyW M lam u) ^ 2 * aWeight h u := by
  by_cases hu : u ∈ Set.Ioo 1 lam
  · exact wFun_eq_mul_of_mem hu
  · rw [wFun_eq_zero_of_notMem hu, polyW_eq_zero_of_notMem hM hu]; ring

lemma wFun_nonneg {h M : ℕ} (hh : 0 < h) {lam : ℝ} (hlam2 : lam < kappaH h) (u : ℝ) :
    0 ≤ wFun h M lam u := by
  unfold wFun
  split_ifs with hu
  · exact mul_nonneg (sq_nonneg _) (aWeight_nonneg_of_mem hh hu.1.le (hu.2.le.trans hlam2.le))
  · exact le_rfl

lemma wFun_pos_of_mem {h M : ℕ} (hh : 0 < h) {lam : ℝ} (hlam2 : lam < kappaH h) {u : ℝ}
    (hu1 : 1 < u) (hu2 : u < lam) : 0 < wFun h M lam u := by
  rw [wFun_eq_mul_of_mem ⟨hu1, hu2⟩]
  exact mul_pos (sq_pos_of_pos (polyW_pos_of_mem M hu1 hu2))
    (aWeight_pos_of_mem hh hu1 (hu2.trans hlam2))

lemma continuous_wFun {h M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 < lam) :
    Continuous (wFun h M lam) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u < 1
  · have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 u := isOpen_Iio.mem_nhds hu
    have heq : wFun h M lam =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with v hv
      exact wFun_eq_zero_of_notMem (fun h => lt_asymm hv h.1)
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) u).congr heq.symm
  · push Not at hu
    have hpos : 0 < u := by linarith
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 u := isOpen_Ioi.mem_nhds hpos
    have hc1 : ContinuousAt (fun v : ℝ => (polyW M lam v) ^ 2) u :=
      ((continuous_polyW hM hlam.le).pow 2).continuousAt
    have hc2 : ContinuousAt (aWeight h) u := (continuousOn_aWeight h).continuousAt hmem
    have heq : wFun h M lam =ᶠ[𝓝 u] fun v => (polyW M lam v) ^ 2 * aWeight h v :=
      Filter.Eventually.of_forall fun v => wFun_eq_mul_of_pos hM
    exact (hc1.mul hc2).congr heq.symm

/-- Replacing the shifted weight in `Jfun` by `wFun h M lam (n / x)` costs `O((log x)² / x) → 0`. -/
theorem weighted_vonMangoldt_tendsto {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν)
    {h M : ℕ} (hh : 0 < h) (hM6 : 6 ≤ M) (hMν : (32 : ℝ) ≤ ((M - 5 : ℕ) : ℝ) * ν)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam < kappaH h) :
    Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
        wFun h M lam ((n : ℝ) / x))
      atTop (𝓝 (S_even h * KWa h M lam)) := by
  have hM1 : 1 ≤ M := by omega
  have hJ := Jfun_tendsto hθ1 hθ2 hν1 hν2 hH hh hM6 hMν hlam1 hlam2
  obtain ⟨L_W, hLW, hlipW⟩ := polyW_lipschitz hM1 hlam1
  set P_max : ℝ := (lam - 1) ^ (2 * M)
  have hlam_sub : 0 < lam - 1 := by linarith
  have hPmax_pos : 0 < P_max := pow_pos hlam_sub _
  set C_rep : ℝ := lam * ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2)
  have hdiff_zero : Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
          wFun h M lam ((n : ℝ) / x)) - Jfun h M lam x) atTop (𝓝 0) := by
    have hbd : ∀ᶠ x : ℝ in atTop,
        |(∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
              wFun h M lam ((n : ℝ) / x)) - Jfun h M lam x| ≤
          C_rep * (Real.log (lam * x + (h : ℝ))) ^ 2 / x := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * (h : ℝ)))] with x hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hx0 : 0 < x := by linarith
      unfold Jfun
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
          |ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
              wFun h M lam ((n : ℝ) / x) -
            1 / 2 * (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) /
              Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) *
              polyW M lam ((n : ℝ) / x) * polyW M lam (((n + h : ℕ) : ℝ) / x) *
              HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ)))| ≤
          ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) *
            (Real.log (lam * x + (h : ℝ))) ^ 2 / x ^ 2 := by
        intro n hn
        rw [wFun_eq_mul_of_pos hM1]
        by_cases hwn : polyW M lam ((n : ℝ) / x) = 0
        · rw [hwn]; simp; positivity
        · have hn_mem : (n : ℝ) / x ∈ Set.Ioo 1 lam := by
            by_contra hnot; exact hwn (polyW_eq_zero_of_notMem hM1 hnot)
          have hxn : x < (n : ℝ) := (one_lt_div hx0).mp hn_mem.1
          have hnx : (n : ℝ) < lam * x := (div_lt_iff₀ hx0).mp hn_mem.2
          have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans hx0 hxn
          have hnh0 : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by positivity
          have hW1 : |polyW M lam ((n : ℝ) / x)| ≤ P_max := by
            rw [abs_of_nonneg (polyW_nonneg M lam _)]; exact polyW_le_pow M hlam1.le _
          have hW2 : |polyW M lam (((n + h : ℕ) : ℝ) / x)| ≤ P_max := by
            rw [abs_of_nonneg (polyW_nonneg M lam _)]; exact polyW_le_pow M hlam1.le _
          have hW_diff : |polyW M lam ((n : ℝ) / x) - polyW M lam (((n + h : ℕ) : ℝ) / x)| ≤ L_W * (h : ℝ) / x := by
            have h1 := hlipW ((n : ℝ) / x) (((n + h : ℕ) : ℝ) / x)
            have h2 : (n : ℝ) / x - ((n + h : ℕ) : ℝ) / x = -((h : ℝ) / x) := by push_cast; ring
            rw [h2, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg h) hx0.le)] at h1
            exact h1.trans_eq (by ring)
          have hsqrt_diff : |1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))| ≤ (h : ℝ) / x ^ 2 := by
            have hsq_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) := by
              rw [Real.le_sqrt hn0.le (by positivity)]
              push_cast; nlinarith
            have hsq_le : Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) ≤ (n : ℝ) + (h : ℝ) := by
              rw [Real.sqrt_le_left (by positivity)]
              push_cast; nlinarith
            have hs_pos : 0 < Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
            have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hn0 hsq_ge)
            rw [abs_of_nonneg hdiff_nn]
            have heq : 1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) =
                (Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) - (n : ℝ)) /
                  ((n : ℝ) * Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) := by
              field_simp [hn0.ne', hs_pos.ne']
            rw [heq]
            have hden : x ^ 2 ≤ (n : ℝ) * Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) := by
              calc x ^ 2 = x * x := sq x
                _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hxn.le hxn.le hx0.le hn0.le
                _ ≤ (n : ℝ) * Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hsq_ge hn0.le
            calc (Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) - (n : ℝ)) /
                    ((n : ℝ) * Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)))
                ≤ (h : ℝ) / ((n : ℝ) * Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ ≤ (h : ℝ) / x ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          have hH_diff : |HFun ((h : ℝ) / ((n : ℝ) / x) - (h : ℝ)) - HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))| ≤
              (h : ℝ) ^ 2 / x := by
            have h1 := HFun_lipschitz ((h : ℝ) / ((n : ℝ) / x) - (h : ℝ)) (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))
            have h2 : (h : ℝ) / ((n : ℝ) / x) - (h : ℝ) - (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ)) =
                -(x * (Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ) / (n : ℝ))) := by
              field_simp [hx0.ne', hn0.ne']; ring
            rw [h2, abs_neg, abs_mul, abs_of_pos hx0] at h1
            have hlog := abs_log_one_add_sub_le_sq (by positivity : (0 : ℝ) ≤ (h : ℝ) / (n : ℝ))
            have hdiv : ((h : ℝ) / (n : ℝ)) ^ 2 ≤ ((h : ℝ) / x) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hx0 hxn.le) 2
            calc |HFun _ - HFun _| ≤ x * |Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ) / (n : ℝ)| := h1
              _ ≤ x * ((h : ℝ) / x) ^ 2 := mul_le_mul_of_nonneg_left (hlog.trans hdiv) hx0.le
              _ = (h : ℝ) ^ 2 / x := by field_simp [hx0.ne']
          -- Combine three telescopic steps for the coefficient difference
          set w1 : ℝ := polyW M lam ((n : ℝ) / x)
          set w2 : ℝ := polyW M lam (((n + h : ℕ) : ℝ) / x)
          set H1 : ℝ := HFun ((h : ℝ) / ((n : ℝ) / x) - (h : ℝ))
          set H2 : ℝ := HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))
          have hcoeff_eq :
              ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
                (w1 ^ 2 * aWeight h ((n : ℝ) / x)) -
              1 / 2 * (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) /
                Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) * w1 * w2 * H2) =
              (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) * (1 / 2) *
                ((1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) * (w1 * w2 * H2) +
                  (1 / (n : ℝ)) * (w1 * (w1 - w2) * H2) +
                  (1 / (n : ℝ)) * (w1 * w1 * (H1 - H2))) := by
            unfold aWeight; dsimp only [w1, w2, H1, H2]; ring
          rw [hcoeff_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hLam : |ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)| ≤
              (Real.log (lam * x + (h : ℝ))) ^ 2 := by
            rw [abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
            have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (lam * x + (h : ℝ)) :=
              (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hn0 (by linarith))
            have h2 : ArithmeticFunction.vonMangoldt (n + h) ≤ Real.log (lam * x + (h : ℝ)) :=
              (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hnh0 (by push_cast; linarith))
            rw [sq]
            exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by linarith))
          have h1n_le : 1 / (n : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hxn.le
          have ht1 : |(1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) * (w1 * w2 * H2)| ≤
              (h : ℝ) * P_max ^ 2 / x ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul]
            have hprod : |w1| * |w2| * |H2| ≤ P_max ^ 2 := by
              rw [sq]
              calc |w1| * |w2| * |H2| ≤ P_max * P_max * 1 :=
                    mul_le_mul (mul_le_mul hW1 hW2 (abs_nonneg _) hPmax_pos.le) (abs_HFun_le_one _) (abs_nonneg _) (by positivity)
                _ = P_max * P_max := mul_one _
            calc |1 / (n : ℝ) - _| * (|w1| * |w2| * |H2|)
                ≤ ((h : ℝ) / x ^ 2) * P_max ^ 2 := mul_le_mul hsqrt_diff hprod (by positivity) (by positivity)
              _ = (h : ℝ) * P_max ^ 2 / x ^ 2 := by ring
          have ht2 : |(1 / (n : ℝ)) * (w1 * (w1 - w2) * H2)| ≤ P_max * (L_W * (h : ℝ)) / x ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hn0)]
            have hprod : |w1| * |w1 - w2| * |H2| ≤ P_max * (L_W * (h : ℝ) / x) := by
              calc |w1| * |w1 - w2| * |H2| ≤ P_max * (L_W * (h : ℝ) / x) * 1 :=
                    mul_le_mul (mul_le_mul hW1 hW_diff (abs_nonneg _) hPmax_pos.le) (abs_HFun_le_one _) (abs_nonneg _) (by positivity)
                _ = P_max * (L_W * (h : ℝ) / x) := mul_one _
            calc (1 / (n : ℝ)) * (|w1| * |w1 - w2| * |H2|)
                ≤ (1 / x) * (P_max * (L_W * (h : ℝ) / x)) := mul_le_mul h1n_le hprod (by positivity) (by positivity)
              _ = P_max * (L_W * (h : ℝ)) / x ^ 2 := by ring
          have ht3 : |(1 / (n : ℝ)) * (w1 * w1 * (H1 - H2))| ≤ P_max ^ 2 * (h : ℝ) ^ 2 / x ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hn0)]
            have hprod : |w1| * |w1| * |H1 - H2| ≤ P_max ^ 2 * ((h : ℝ) ^ 2 / x) := by
              rw [sq]
              exact mul_le_mul (mul_le_mul hW1 hW1 (abs_nonneg _) hPmax_pos.le) hH_diff (abs_nonneg _) (by positivity)
            calc (1 / (n : ℝ)) * (|w1| * |w1| * |H1 - H2|)
                ≤ (1 / x) * (P_max ^ 2 * ((h : ℝ) ^ 2 / x)) := mul_le_mul h1n_le hprod (by positivity) (by positivity)
              _ = P_max ^ 2 * (h : ℝ) ^ 2 / x ^ 2 := by ring
          have htri3 : |(1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) * (w1 * w2 * H2) +
                (1 / (n : ℝ)) * (w1 * (w1 - w2) * H2) +
                (1 / (n : ℝ)) * (w1 * w1 * (H1 - H2))| ≤
              ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2 := by
            have ha := abs_add_le
              ((1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) * (w1 * w2 * H2) +
                (1 / (n : ℝ)) * (w1 * (w1 - w2) * H2))
              ((1 / (n : ℝ)) * (w1 * w1 * (H1 - H2)))
            have hb := abs_add_le
              ((1 / (n : ℝ) - 1 / Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ))) * (w1 * w2 * H2))
              ((1 / (n : ℝ)) * (w1 * (w1 - w2) * H2))
            have hsum_eq : (h : ℝ) * P_max ^ 2 / x ^ 2 + P_max * (L_W * (h : ℝ)) / x ^ 2 +
                P_max ^ 2 * (h : ℝ) ^ 2 / x ^ 2 =
                ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2 := by ring
            linarith
          have hhalf_le : (1 / 2 : ℝ) * (((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2) ≤
              ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2 := by
            have : 0 ≤ ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2 := by positivity
            linarith
          calc |ArithmeticFunction.vonMangoldt n * _| * (1 / 2) * |_|
              ≤ (Real.log (lam * x + (h : ℝ))) ^ 2 * (1 / 2) *
                  (((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hLam (by norm_num)) htri3 (abs_nonneg _) (by positivity)
            _ = (Real.log (lam * x + (h : ℝ))) ^ 2 *
                  ((1 / 2) * (((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2)) := by ring
            _ ≤ (Real.log (lam * x + (h : ℝ))) ^ 2 *
                  (((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) / x ^ 2) :=
                mul_le_mul_of_nonneg_left hhalf_le (sq_nonneg _)
            _ = ((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) *
                  (Real.log (lam * x + (h : ℝ))) ^ 2 / x ^ 2 := by ring
      have hsum_bd := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_bd
      have hcard : ((Finset.Icc 1 ⌊lam * x⌋₊).card : ℝ) ≤ lam * x := by
        rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
        exact Nat.floor_le (by positivity)
      calc _ ≤ ((Finset.Icc 1 ⌊lam * x⌋₊).card : ℝ) *
            (((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) *
              (Real.log (lam * x + (h : ℝ))) ^ 2 / x ^ 2) := hsum_bd
        _ ≤ (lam * x) * (((h : ℝ) * P_max ^ 2 + P_max * (L_W * (h : ℝ)) + P_max ^ 2 * (h : ℝ) ^ 2) *
              (Real.log (lam * x + (h : ℝ))) ^ 2 / x ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C_rep * (Real.log (lam * x + (h : ℝ))) ^ 2 / x := by dsimp only [C_rep]; field_simp [hx0.ne']
    have hlim_zero : Tendsto (fun x : ℝ => C_rep * (Real.log (lam * x + (h : ℝ))) ^ 2 / x) atTop (𝓝 0) := by
      have hdom : ∀ᶠ x : ℝ in atTop,
          |C_rep * (Real.log (lam * x + (h : ℝ))) ^ 2 / x| ≤
            (C_rep * 100 * (lam + 1) ^ (1 / 5 : ℝ)) * x ^ (-(4 / 5 : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (max 2 (h : ℝ))] with x hx
        have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
        have hxh : (h : ℝ) ≤ x := (le_max_right _ _).trans hx
        have hx0 : 0 < x := by linarith
        have harg : 1 ≤ lam * x + (h : ℝ) := by nlinarith
        have harg_le : lam * x + (h : ℝ) ≤ (lam + 1) * x := by linarith
        rw [abs_of_nonneg (by positivity)]
        have hlog1 := real_log_le_ten_rpow_tenth harg
        have hlog2 : (Real.log (lam * x + (h : ℝ))) ^ 2 ≤ 100 * ((lam + 1) * x) ^ (1 / 5 : ℝ) := by
          have h1 : (Real.log (lam * x + (h : ℝ))) ^ 2 ≤ (10 * (lam * x + (h : ℝ)) ^ (1 / 10 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg harg) hlog1 2
          have h2 : ((lam * x + (h : ℝ)) ^ (1 / 10 : ℝ)) ^ 2 = (lam * x + (h : ℝ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity)]; norm_num
          have h3 : (lam * x + (h : ℝ)) ^ (1 / 5 : ℝ) ≤ ((lam + 1) * x) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) harg_le (by norm_num)
          calc (Real.log (lam * x + (h : ℝ))) ^ 2 ≤ 100 * ((lam * x + (h : ℝ)) ^ (1 / 10 : ℝ)) ^ 2 := by linarith
            _ = 100 * (lam * x + (h : ℝ)) ^ (1 / 5 : ℝ) := by rw [h2]
            _ ≤ 100 * ((lam + 1) * x) ^ (1 / 5 : ℝ) := by linarith
        rw [Real.mul_rpow (by positivity) hx0.le] at hlog2
        have hpow : x ^ (1 / 5 : ℝ) / x = x ^ (-(4 / 5 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx0]; norm_num
        calc C_rep * (Real.log (lam * x + (h : ℝ))) ^ 2 / x
            ≤ C_rep * (100 * ((lam + 1) ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ))) / x :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 (by positivity)) hx0.le
          _ = (C_rep * 100 * (lam + 1) ^ (1 / 5 : ℝ)) * (x ^ (1 / 5 : ℝ) / x) := by ring
          _ = (C_rep * 100 * (lam + 1) ^ (1 / 5 : ℝ)) * x ^ (-(4 / 5 : ℝ)) := by rw [hpow]
      exact squeeze_zero_norm' hdom (by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).const_mul
          (C_rep * 100 * (lam + 1) ^ (1 / 5 : ℝ)))
    exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbd) hlim_zero
  have hadd := hJ.add hdiff_zero
  rw [add_zero] at hadd
  exact hadd.congr (fun x => by ring)

/-! #### Lemma 7.1: Unsmoothing `∑_{n ≤ y} Λ(n) Λ(n+h) / y → S_even h` -/

/-- Elementary Cesàro averaging: if `f` is continuous on `[1, ∞)` and `f x → L`, then `(∫_1^y f) / y → L`. -/
private lemma tendsto_integral_div_atTop {f : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn f (Set.Ici 1)) (hlim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun y : ℝ => (∫ x in (1 : ℝ)..y, f x) / y) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  set T₀ : ℝ := max 2 M
  have hT₀1 : 1 ≤ T₀ := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)
  have hT₀0 : 0 < T₀ := by linarith
  set C₀ : ℝ := |∫ x in (1 : ℝ)..T₀, f x| + T₀ * |L|
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨max T₀ (4 * (C₀ + 1) / ε), fun y hy => ?_⟩
  have hyT : T₀ ≤ y := (le_max_left _ _).trans hy
  have hyC : 4 * (C₀ + 1) / ε ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := lt_of_lt_of_le hT₀0 hyT
  have hint1 : IntervalIntegrable f volume 1 T₀ :=
    (hcont.mono (by rw [Set.uIcc_of_le hT₀1]; exact fun x hx => hx.1)).intervalIntegrable
  have hint2 : IntervalIntegrable f volume T₀ y :=
    (hcont.mono (by rw [Set.uIcc_of_le hyT]; exact fun x hx => hT₀1.trans hx.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have htail : |∫ x in T₀..y, (f x - L)| ≤ (ε / 2) * (y - T₀) := by
    have hpt : ∀ x ∈ Set.uIoc T₀ y, ‖f x - L‖ ≤ ε / 2 := by
      intro x hx
      rw [Set.uIoc_of_le hyT] at hx
      have hMx : M ≤ x := (le_max_right _ _).trans hx.1.le
      have hMx' : |f x - L| < ε / 2 := by simpa [Real.dist_eq] using hM x hMx
      rw [Real.norm_eq_abs]; exact hMx'.le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyT)] at h1
  have hsub_eq : ∫ x in T₀..y, (f x - L) = (∫ x in T₀..y, f x) - (y - T₀) * L := by
    rw [intervalIntegral.integral_sub hint2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hsub_eq] at htail
  have hdiff : ((∫ x in (1 : ℝ)..T₀, f x) + ∫ x in T₀..y, f x) / y - L =
      ((∫ x in (1 : ℝ)..T₀, f x) - T₀ * L + ((∫ x in T₀..y, f x) - (y - T₀) * L)) / y := by
    field_simp [hy0.ne']; ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hy0]
  have hnum : |(∫ x in (1 : ℝ)..T₀, f x) - T₀ * L + ((∫ x in T₀..y, f x) - (y - T₀) * L)| ≤
      C₀ + (ε / 2) * y := by
    have h1 := abs_add_le ((∫ x in (1 : ℝ)..T₀, f x) - T₀ * L) ((∫ x in T₀..y, f x) - (y - T₀) * L)
    have h2 : |(∫ x in (1 : ℝ)..T₀, f x) - T₀ * L| ≤ C₀ := by
      have ha := abs_sub (∫ x in (1 : ℝ)..T₀, f x) (T₀ * L)
      rw [abs_mul, abs_of_pos hT₀0] at ha
      exact ha
    have h3 : (ε / 2) * (y - T₀) ≤ (ε / 2) * y := by nlinarith
    linarith
  have hC₀_lt : C₀ / y < ε / 2 := by
    rw [div_lt_iff₀ hy0]
    have h1 : 4 * (C₀ + 1) ≤ y * ε := (div_le_iff₀ hε).mp hyC
    linarith
  calc _ ≤ (C₀ + (ε / 2) * y) / y := div_le_div_of_nonneg_right hnum hy0.le
    _ = C₀ / y + ε / 2 := by field_simp [hy0.ne']
    _ < ε := by linarith

set_option maxHeartbeats 400000 in
/-- Lemma 7.1 applied directly to `Λ(n) Λ(n+h)`: `(∑_{n ∈ Icc 1 ⌊y⌋₊} Λ(n) Λ(n+h)) / y → S_even h`. -/
theorem unsmooth_vonMangoldt {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun y : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) / y)
      atTop (𝓝 (S_even h)) := by
  have hS_nn : 0 ≤ S_even h := by
    unfold S_even singularSeries twinConst
    split_ifs
    · refine mul_nonneg (mul_nonneg (by norm_num) ?_) (Finset.prod_nonneg fun p hp => ?_)
      · exact tprod_nonneg fun p => by
          split_ifs with hp
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
          · norm_num
      · have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  set M : ℕ := Nat.ceil (32 / ν) + 6
  have hM6 : 6 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hMν : (32 : ℝ) ≤ ((M - 5 : ℕ) : ℝ) * ν := by
    have h1 : (32 / ν) ≤ ((M - 5 : ℕ) : ℝ) := by
      have hceil : 32 / ν ≤ (Nat.ceil (32 / ν) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (32 / ν) ≤ M - 5 := by dsimp only [M]; omega
      exact hceil.trans (by exact_mod_cast hle)
    exact (div_le_iff₀ hν1).mp h1
  have hkap_gt1 : 1 < kappaH h := by
    unfold kappaH
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    linarith [show (0 : ℝ) < 1 / (25 * (h : ℝ)) by positivity]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose `1 < lam < min 2 (kappaH h)` close enough to `1` so `S(h) * lam < S(h) + δ/2` and `S(h) - δ/2 < S(h) / lam`
  set η : ℝ := min ((min 2 (kappaH h) - 1) / 2) (δ / (4 * (S_even h + 1)))
  have hη_pos : 0 < η := lt_min (by have := lt_min (by norm_num : (1 : ℝ) < 2) hkap_gt1; linarith) (by positivity)
  set lam : ℝ := 1 + η
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith
  have hlam_lt2 : lam < 2 := by
    have : η ≤ (min 2 (kappaH h) - 1) / 2 := min_le_left _ _
    have : min 2 (kappaH h) ≤ 2 := min_le_left _ _
    dsimp only [lam]; linarith
  have hlam2 : lam < kappaH h := by
    have : η ≤ (min 2 (kappaH h) - 1) / 2 := min_le_left _ _
    have : min 2 (kappaH h) ≤ kappaH h := min_le_right _ _
    dsimp only [lam]; linarith
  have hS_hi : S_even h * lam < S_even h + δ / 2 := by
    have hη_le : η ≤ δ / (4 * (S_even h + 1)) := min_le_right _ _
    have hmul : S_even h * η ≤ (S_even h + 1) * (δ / (4 * (S_even h + 1))) :=
      mul_le_mul (by linarith) hη_le hη_pos.le (by linarith)
    have hsimp : (S_even h + 1) * (δ / (4 * (S_even h + 1))) = δ / 4 := by
      have : S_even h + 1 ≠ 0 := by linarith
      field_simp [this]
    dsimp only [lam]; linarith
  have hS_lo : S_even h - δ / 2 < S_even h / lam := by
    rw [lt_div_iff₀ (by linarith : 0 < lam)]
    nlinarith [hS_hi, hlam1]
  -- Define `C_w`, `K_w = KWa`, `M_w = ∫_1^lam wFun u / u² du`
  let C_w (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
      wFun h M lam ((n : ℝ) / x)
  have hCw_lim : Tendsto C_w atTop (𝓝 (S_even h * KWa h M lam)) :=
    weighted_vonMangoldt_tendsto hθ1 hθ2 hν1 hν2 hH hh hM6 hMν hlam1 hlam2
  set M_w : ℝ := ∫ u in (1 : ℝ)..lam, wFun h M lam u / u ^ 2
  have hKw_eq : KWa h M lam = ∫ u in (1 : ℝ)..lam, wFun h M lam u / u := by
    unfold KWa
    rw [intervalIntegral.integral_of_le hlam1.le]
    have hsub : Set.Ioc (1 : ℝ) lam ⊆ Set.Ioi 0 := fun u hu => lt_trans zero_lt_one hu.1
    refine (MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (f := fun u : ℝ => (polyW M lam u) ^ 2 * aWeight h u / u)
      measurableSet_Ioi.nullMeasurableSet hsub (Filter.Eventually.of_forall fun u hu => ?_)).trans ?_
    · have hnot : u ∉ Set.Ioo 1 lam := fun hmem => hu.2 ⟨hmem.1, hmem.2.le⟩
      rw [polyW_eq_zero_of_notMem hM1 hnot]; simp
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      rw [wFun_eq_mul_of_pos hM1]
  have hMw_cont : ContinuousOn (fun u : ℝ => wFun h M lam u / u ^ 2) (Set.Icc 1 lam) :=
    (continuous_wFun hM1 hlam1).continuousOn.div (continuousOn_pow 2)
      (fun u hu => pow_ne_zero 2 (by linarith [hu.1]))
  have hKw_cont : ContinuousOn (fun u : ℝ => wFun h M lam u / u) (Set.Icc 1 lam) :=
    (continuous_wFun hM1 hlam1).continuousOn.div continuousOn_id (fun u hu => by linarith [hu.1])
  have hMw_int : IntervalIntegrable (fun u : ℝ => wFun h M lam u / u ^ 2) volume 1 lam :=
    (hMw_cont.mono (by rw [Set.uIcc_of_le hlam1.le])).intervalIntegrable
  have hKw_int : IntervalIntegrable (fun u : ℝ => wFun h M lam u / u) volume 1 lam :=
    (hKw_cont.mono (by rw [Set.uIcc_of_le hlam1.le])).intervalIntegrable
  have hMw_pos : 0 < M_w := by
    dsimp only [M_w]
    refine intervalIntegral.integral_pos hlam1 hMw_cont
      (fun u hu => div_nonneg (wFun_nonneg hh hlam2 u) (sq_nonneg u))
      ⟨(1 + lam) / 2, ⟨by linarith, by linarith⟩,
        div_pos (wFun_pos_of_mem hh hlam2 (by linarith) (by linarith)) (by positivity)⟩
  have hKw_ge_Mw : M_w ≤ KWa h M lam := by
    rw [hKw_eq]; dsimp only [M_w]
    refine intervalIntegral.integral_mono_on hlam1.le hMw_int hKw_int fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have hle : u ≤ u ^ 2 := by nlinarith [hu.1]
    exact div_le_div_of_nonneg_left (wFun_nonneg hh hlam2 u) hu0 hle
  have hKw_le_lam_Mw : KWa h M lam ≤ lam * M_w := by
    rw [hKw_eq]; dsimp only [M_w]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlam1.le hKw_int
      (hMw_int.const_mul lam) fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have heq : lam * (wFun h M lam u / u ^ 2) = (lam / u) * (wFun h M lam u / u) := by
      field_simp [hu0.ne']
    rw [heq]
    have h1 : (1 : ℝ) ≤ lam / u := (one_le_div hu0).mpr hu.2
    calc wFun h M lam u / u = 1 * (wFun h M lam u / u) := (one_mul _).symm
      _ ≤ (lam / u) * (wFun h M lam u / u) := mul_le_mul_of_nonneg_right h1 (div_nonneg (wFun_nonneg hh hlam2 u) hu0.le)
  -- Continuity of `C_w` on `[1, ∞)` (locally finite sum!)
  have hCw_eq_fixed : ∀ (Y : ℝ), 1 ≤ Y → ∀ x ∈ Set.Icc (1 : ℝ) Y,
      C_w x = ∑ n ∈ Finset.Icc 2 ⌊lam * Y⌋₊,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
          wFun h M lam ((n : ℝ) / x) := by
    intro Y hY1 x hx
    dsimp only [C_w]
    have hx0 : 0 < x := by linarith [hx.1]
    have hsub1 : Finset.Icc 2 ⌊lam * x⌋₊ ⊆ Finset.Icc 2 ⌊lam * Y⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 (by linarith)))
    have h1_zero : ArithmeticFunction.vonMangoldt 1 * ArithmeticFunction.vonMangoldt (1 + h) / (1 : ℝ) *
        wFun h M lam ((1 : ℝ) / x) = 0 := by
      rw [ArithmeticFunction.vonMangoldt_apply_one]; simp
    have hdrop1 : ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
            wFun h M lam ((n : ℝ) / x) =
        ∑ n ∈ Finset.Icc 2 ⌊lam * x⌋₊,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
            wFun h M lam ((n : ℝ) / x) := by
      by_cases hfl : 1 ≤ ⌊lam * x⌋₊
      · have hsplit : Finset.Icc 1 ⌊lam * x⌋₊ = insert 1 (Finset.Icc 2 ⌊lam * x⌋₊) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, h1_zero, zero_add]
      · have hfl0 : ⌊lam * x⌋₊ = 0 := by omega
        simp [hfl0]
    rw [hdrop1]
    refine Finset.sum_subset hsub1 fun n hn hnot => ?_
    have hgt : ⌊lam * x⌋₊ < n := by
      rw [Finset.mem_Icc] at hn hnot
      omega
    have hge_lam : lam ≤ (n : ℝ) / x := by
      rw [le_div_iff₀ hx0]
      exact (Nat.lt_of_floor_lt hgt).le
    rw [wFun_eq_zero_of_notMem (fun hm => not_lt.mpr hge_lam hm.2), mul_zero]
  have hCw_cont : ContinuousOn C_w (Set.Ici 1) := by
    intro x₀ hx₀
    have hmem : Set.Icc (1 : ℝ) (x₀ + 1) ∈ 𝓝[Set.Ici 1] x₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio (x₀ + 1), isOpen_Iio.mem_nhds (by linarith : x₀ < x₀ + 1), fun x ⟨h1, h2⟩ => ⟨h2, h1.le⟩⟩
    have hc : ContinuousOn (fun x : ℝ => ∑ n ∈ Finset.Icc 2 ⌊lam * (x₀ + 1)⌋₊,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
          wFun h M lam ((n : ℝ) / x)) (Set.Ici 1) := by
      refine Finset.induction_on (Finset.Icc 2 ⌊lam * (x₀ + 1)⌋₊) (by simpa using continuousOn_const) fun a s ha ih => ?_
      simp only [Finset.sum_insert ha]
      exact (continuousOn_const.mul ((continuous_wFun hM1 hlam1).comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)))).add ih
    refine (hc x₀ hx₀).congr_of_eventuallyEq ?_ (hCw_eq_fixed (x₀ + 1) (by linarith [show 1 ≤ x₀ from hx₀]) x₀ ⟨hx₀, by linarith⟩)
    filter_upwards [hmem] with x hx
    exact hCw_eq_fixed (x₀ + 1) (by linarith [show 1 ≤ x₀ from hx₀]) x hx
  -- Core integral-sandwich identity: `M_w * A_Λ(y) ≤ ∫_1^y C_w ≤ M_w * A_Λ(lam * y)` for `y ≥ 2`
  let A_Λ (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)
  have hJw_bounds (y : ℝ) (hy : 2 ≤ y) :
      M_w * A_Λ y ≤ (∫ x in (1 : ℝ)..y, C_w x) ∧ (∫ x in (1 : ℝ)..y, C_w x) ≤ M_w * A_Λ (lam * y) := by
    have hy1 : 1 ≤ y := by linarith
    have hcongr : ∫ x in (1 : ℝ)..y, C_w x =
        ∫ x in (1 : ℝ)..y, ∑ n ∈ Finset.Icc 2 ⌊lam * y⌋₊,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
            wFun h M lam ((n : ℝ) / x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hy1] at hx
      exact hCw_eq_fixed y hy1 x hx
    rw [hcongr, intervalIntegral.integral_finsetSum]
    swap
    · intro n _
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hy1]
      exact continuousOn_const.mul ((continuous_wFun hM1 hlam1).comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx => by linarith [hx.1]))
    -- Change of variable `u = n / x` for each `n ∈ Icc 2 ⌊lam * y⌋₊`!
    have hsub_n (n : ℕ) (hn2 : 2 ≤ n) :
        ∫ x in (1 : ℝ)..y, (1 / (n : ℝ)) * wFun h M lam ((n : ℝ) / x) =
          ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) y,
          HasDerivAt (fun t : ℝ => (n : ℝ) / t) (-(n : ℝ) / x ^ 2) x := by
        intro x hx
        rw [Set.uIcc_of_le hy1] at hx
        have hxne : x ≠ 0 := by linarith [hx.1]
        have h1 := (hasDerivAt_inv hxne).const_mul (n : ℝ)
        simpa [div_eq_mul_inv, mul_neg, neg_div] using h1
      have hderiv_cont : ContinuousOn (fun x : ℝ => -(n : ℝ) / x ^ 2) (Set.uIcc (1 : ℝ) y) := by
        rw [Set.uIcc_of_le hy1]
        exact continuousOn_const.div (continuousOn_pow 2) (fun x hx => pow_ne_zero 2 (by linarith [hx.1]))
      have hg_cont : ContinuousOn (fun u : ℝ => -(wFun h M lam u / u ^ 2))
          ((fun t : ℝ => (n : ℝ) / t) '' Set.uIcc (1 : ℝ) y) := by
        refine ((continuous_wFun hM1 hlam1).continuousOn.div (continuousOn_pow 2) ?_).neg
        rintro u ⟨x, hx, rfl⟩
        rw [Set.uIcc_of_le hy1] at hx
        exact pow_ne_zero 2 (div_pos hn0 (by linarith [hx.1])).ne'
      have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hderiv_cont hg_cont
      rw [div_one, intervalIntegral.integral_neg,
        intervalIntegral.integral_symm (a := (n : ℝ) / y) (b := (n : ℝ)), neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hy1] at hx
      have hxne : x ≠ 0 := by linarith [hx.1]
      dsimp only [Function.comp_def]
      field_simp [hn0.ne', hxne]
    have hterm_eq (n : ℕ) (hn : n ∈ Finset.Icc 2 ⌊lam * y⌋₊) :
        ∫ x in (1 : ℝ)..y,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
            wFun h M lam ((n : ℝ) / x) =
        (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) *
          ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 := by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hrew : (fun x : ℝ => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) / (n : ℝ) *
            wFun h M lam ((n : ℝ) / x)) =
          fun x => (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) *
            ((1 / (n : ℝ)) * wFun h M lam ((n : ℝ) / x)) := by ext x; ring
      rw [hrew, intervalIntegral.integral_const_mul, hsub_n n hn2]
    rw [Finset.sum_congr rfl hterm_eq]
    have hA_drop (z : ℝ) : A_Λ z = ∑ n ∈ Finset.Icc 2 ⌊z⌋₊,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) := by
      dsimp only [A_Λ]
      by_cases hz1 : 1 ≤ ⌊z⌋₊
      · have hsp : Finset.Icc 1 ⌊z⌋₊ = insert 1 (Finset.Icc 2 ⌊z⌋₊) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ArithmeticFunction.vonMangoldt_apply_one, zero_mul, zero_add]
      · have hz0 : ⌊z⌋₊ = 0 := by omega
        simp [hz0]
    have hweight_bounds (n : ℕ) (hn2 : 2 ≤ n) :
        0 ≤ (∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2) ∧
        (∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2) ≤ M_w := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hny_pos : 0 < (n : ℝ) / y := by positivity
      have hny_le_n : (n : ℝ) / y ≤ (n : ℝ) := div_le_self (by linarith) hy1
      have hIoc_nn : 0 ≤ ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 :=
        intervalIntegral.integral_nonneg hny_le_n fun u _ => div_nonneg (wFun_nonneg hh hlam2 u) (sq_nonneg u)
      have hIoc_le : ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 ≤ M_w := by
        dsimp only [M_w]
        rw [intervalIntegral.integral_of_le hny_le_n, intervalIntegral.integral_of_le hlam1.le]
        have hcont_full : ContinuousOn (fun u : ℝ => wFun h M lam u / u ^ 2) (Set.Icc (min ((n : ℝ) / y) 1) (n : ℝ)) :=
          (continuous_wFun hM1 hlam1).continuousOn.div (continuousOn_pow 2)
            (fun u hu => pow_ne_zero 2 (by have : 0 < min ((n : ℝ) / y) 1 := lt_min hny_pos zero_lt_one; linarith [hu.1]))
        have hint_big : IntegrableOn (fun u : ℝ => wFun h M lam u / u ^ 2) (Set.Ioc (min ((n : ℝ) / y) 1) (n : ℝ)) volume :=
          hcont_full.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hsub1 : Set.Ioc ((n : ℝ) / y) (n : ℝ) ⊆ Set.Ioc (min ((n : ℝ) / y) 1) (n : ℝ) :=
          Set.Ioc_subset_Ioc_left (min_le_left _ _)
        have hle1 : ∫ u in Set.Ioc ((n : ℝ) / y) (n : ℝ), wFun h M lam u / u ^ 2 ≤
            ∫ u in Set.Ioc (min ((n : ℝ) / y) 1) (n : ℝ), wFun h M lam u / u ^ 2 :=
          MeasureTheory.setIntegral_mono_set hint_big
            (Filter.Eventually.of_forall fun u => div_nonneg (wFun_nonneg hh hlam2 u) (sq_nonneg u))
            (Filter.Eventually.of_forall hsub1)
        have hsub2 : Set.Ioc (1 : ℝ) lam ⊆ Set.Ioc (min ((n : ℝ) / y) 1) (n : ℝ) :=
          Set.Ioc_subset_Ioc (min_le_right _ _) (by linarith)
        have heq2 : ∫ u in Set.Ioc (min ((n : ℝ) / y) 1) (n : ℝ), wFun h M lam u / u ^ 2 =
            ∫ u in Set.Ioc (1 : ℝ) lam, wFun h M lam u / u ^ 2 :=
          MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub2
            (Filter.Eventually.of_forall fun u hu => by
              have hnot : u ∉ Set.Ioo 1 lam := fun hmem => hu.2 ⟨hmem.1, hmem.2.le⟩
              rw [wFun_eq_zero_of_notMem hnot, zero_div])
        linarith
      exact ⟨hIoc_nn, hIoc_le⟩
    have hweight_eq (n : ℕ) (hn2 : 2 ≤ n) (hny : n ≤ ⌊y⌋₊) :
        ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 = M_w := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hny_le1 : (n : ℝ) / y ≤ 1 := (div_le_one (by linarith)).mpr ((Nat.le_floor_iff (by linarith)).mp hny)
      have hny_le_n : (n : ℝ) / y ≤ (n : ℝ) := by linarith
      dsimp only [M_w]
      rw [intervalIntegral.integral_of_le hny_le_n, intervalIntegral.integral_of_le hlam1.le]
      have hsub : Set.Ioc (1 : ℝ) lam ⊆ Set.Ioc ((n : ℝ) / y) (n : ℝ) :=
        Set.Ioc_subset_Ioc hny_le1 (by linarith)
      exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub
        (Filter.Eventually.of_forall fun u hu => by
          have hnot : u ∉ Set.Ioo 1 lam := fun hmem => hu.2 ⟨hmem.1, hmem.2.le⟩
          rw [wFun_eq_zero_of_notMem hnot, zero_div])
    constructor
    · rw [hA_drop y, Finset.mul_sum]
      have hsub : Finset.Icc 2 ⌊y⌋₊ ⊆ Finset.Icc 2 ⌊lam * y⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono (by nlinarith))
      calc ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, M_w * (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h))
          = ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) *
              ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hweight_eq n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2, mul_comm]
        _ ≤ ∑ n ∈ Finset.Icc 2 ⌊lam * y⌋₊, (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) *
              ∫ u in ((n : ℝ) / y)..(n : ℝ), wFun h M lam u / u ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
              mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
                (hweight_bounds n (Finset.mem_Icc.mp hn).1).1
    · rw [hA_drop (lam * y), Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [mul_comm M_w]
      exact mul_le_mul_of_nonneg_left (hweight_bounds n (Finset.mem_Icc.mp hn).1).2
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  -- Cesàro limit for `(∫_1^y C_w) / (M_w * y) → S(h) * (K_w / M_w)`
  have hCes : Tendsto (fun y : ℝ => (∫ x in (1 : ℝ)..y, C_w x) / y) atTop (𝓝 (S_even h * KWa h M lam)) :=
    tendsto_integral_div_atTop hCw_cont hCw_lim
  have hhi_lim : Tendsto (fun y : ℝ => (∫ x in (1 : ℝ)..y, C_w x) / (M_w * y)) atTop
      (𝓝 (S_even h * (KWa h M lam / M_w))) := by
    have h1 := hCes.div_const M_w
    rw [mul_div_assoc] at h1
    refine h1.congr fun y => ?_; ring
  have hlo_lim : Tendsto (fun y : ℝ => (∫ x in (1 : ℝ)..(y / lam), C_w x) / (M_w * y)) atTop
      (𝓝 (S_even h * (KWa h M lam / M_w) / lam)) := by
    have h1 : Tendsto (fun y : ℝ => y / lam) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by linarith : 0 < lam) tendsto_id
    have h2 := ((hCes.comp h1).div_const M_w).div_const lam
    have hlim_eq : S_even h * KWa h M lam / M_w / lam = S_even h * (KWa h M lam / M_w) / lam := by ring
    rw [hlim_eq] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : y ≠ 0 := by linarith
    have hl0 : lam ≠ 0 := by linarith
    dsimp only [Function.comp_def]
    field_simp [hy0, hl0, hMw_pos.ne']
  have hhi_lt : S_even h * (KWa h M lam / M_w) < S_even h + δ / 2 := by
    have hratio : KWa h M lam / M_w ≤ lam := (div_le_iff₀ hMw_pos).mpr (by linarith)
    calc S_even h * (KWa h M lam / M_w) ≤ S_even h * lam := mul_le_mul_of_nonneg_left hratio hS_nn
      _ < S_even h + δ / 2 := hS_hi
  have hlo_gt : S_even h - δ / 2 < S_even h * (KWa h M lam / M_w) / lam := by
    have hratio : 1 ≤ KWa h M lam / M_w := (one_le_div hMw_pos).mpr hKw_ge_Mw
    have h1 : S_even h / lam ≤ S_even h * (KWa h M lam / M_w) / lam :=
      div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    linarith
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.mp hhi_lim) (δ / 2) (half_pos hδ)
  obtain ⟨Y₂, hY₂⟩ := (Metric.tendsto_atTop.mp hlo_lim) (δ / 2) (half_pos hδ)
  refine ⟨max (max Y₁ Y₂) (2 * lam), fun y hy => ?_⟩
  have hy1 : Y₁ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hy2 : Y₂ ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hy2lam : 2 * lam ≤ y := (le_max_right _ _).trans hy
  have hy2' : 2 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hylam2 : 2 ≤ y / lam := (le_div_iff₀ (by linarith)).mpr hy2lam
  have hbd_hi := (hJw_bounds y hy2').1
  have hbd_lo := (hJw_bounds (y / lam) hylam2).2
  rw [mul_div_cancel₀ y (by linarith : lam ≠ 0)] at hbd_lo
  have hAy_hi : A_Λ y / y ≤ (∫ x in (1 : ℝ)..y, C_w x) / (M_w * y) := by
    rw [div_le_div_iff₀ hy0 (mul_pos hMw_pos hy0)]
    calc A_Λ y * (M_w * y) = (M_w * A_Λ y) * y := by ring
      _ ≤ (∫ x in (1 : ℝ)..y, C_w x) * y := mul_le_mul_of_nonneg_right hbd_hi hy0.le
  have hAy_lo : (∫ x in (1 : ℝ)..(y / lam), C_w x) / (M_w * y) ≤ A_Λ y / y := by
    rw [div_le_div_iff₀ (mul_pos hMw_pos hy0) hy0]
    calc (∫ x in (1 : ℝ)..(y / lam), C_w x) * y ≤ (M_w * A_Λ y) * y := mul_le_mul_of_nonneg_right hbd_lo hy0.le
      _ = A_Λ y * (M_w * y) := by ring
  have hv1 := (abs_lt.mp (by simpa [Real.dist_eq] using hY₁ y hy1)).2
  have hv2 := (abs_lt.mp (by simpa [Real.dist_eq] using hY₂ y hy2)).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! #### Removing proper prime powers -/

/-- Prime-pair set `ps h X = {p ∈ [1, ⌊X⌋₊] : Prime p ∧ Prime (p + h)}`. -/
def primePairSet (h : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + h))

/-- Prime-pair weighted sum `A_h(X) = ∑_{p ∈ ps h X} log p * log (p + h)`. -/
def primePairSum (h : ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ primePairSet h X, Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ)

open Classical in
private lemma proper_prime_powers_card_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k)).card ≤
      Nat.sqrt N * Nat.log 2 N := by
  let S : Finset ℕ := ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)
  have hsub : (Finset.Icc 1 N).filter (fun m => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k) ⊆ S := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨_, hmN⟩, p, k, hp, hk2, rfl⟩ := hm
    rw [Finset.mem_image]
    refine ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, ?_⟩, Finset.mem_Icc.mpr ⟨hk2, ?_⟩⟩, rfl⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := hmN
    · refine Nat.le_log_of_pow_le (by norm_num) ?_
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ N := hmN
  calc _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).card := Finset.card_image_le
    _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 2 (Nat.log 2 N)).card := Finset.card_product _ _
    _ ≤ Nat.sqrt N * Nat.log 2 N := by
        rw [Nat.card_Icc, Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)

/-- Removing proper prime powers: `primePairSum h y / y → S_even h`. -/
theorem primePairSum_tendsto {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun y : ℝ => primePairSum h y / y) atTop (𝓝 (S_even h)) := by
  classical
  have hLam := unsmooth_vonMangoldt hθ1 hθ2 hν1 hν2 hH hh
  have hdiff_zero : Tendsto (fun y : ℝ =>
      ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) - primePairSum h y) / y)
      atTop (𝓝 0) := by
    have hbd : ∀ᶠ y : ℝ in atTop,
        |((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) - primePairSum h y) / y| ≤
          (4000 * (2 : ℝ) ^ (4 / 5 : ℝ)) * y ^ (-(1 / 5 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (max 4 (h : ℝ))] with y hy
      have hy4 : 4 ≤ y := (le_max_left _ _).trans hy
      have hyh : (h : ℝ) ≤ y := (le_max_right _ _).trans hy
      have hy0 : 0 < y := by linarith
      set N : ℕ := ⌊y⌋₊ + h
      let PP : Finset ℕ := (Finset.Icc 1 N).filter (fun m => ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k)
      let bad : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬(Nat.Prime n ∧ Nat.Prime (n + h)))
      have hsplit : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) - primePairSum h y =
          ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) := by
        unfold primePairSum primePairSet
        have hprime_eq : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + h)),
              Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) =
            ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + h)),
              ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hpn := (Finset.mem_filter.mp hn).2
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpn.1,
            ArithmeticFunction.vonMangoldt_apply_prime hpn.2]
        rw [hprime_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊y⌋₊) (fun p => Nat.Prime p ∧ Nat.Prime (p + h))]
        ring
      rw [hsplit]
      have hsum_nn : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_of_nonneg (div_nonneg hsum_nn hy0.le)]
      -- Only `n ∈ PP ∪ PP.image (· - h)` have nonzero `Λ(n) Λ(n+h)` inside `bad`!
      let badNZ : Finset ℕ := bad.filter (fun n => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) ≠ 0)
      have hsum_nz : ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) =
          ∑ n ∈ badNZ, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) := by
        dsimp only [badNZ]
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h0
        · rfl
        · push Not at h0; exact h0.symm
      have hsub_PP : badNZ ⊆ PP ∪ PP.image (fun m => m - h) := by
        intro n hn
        simp only [badNZ, bad, Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨⟨hn1, hny⟩, hnotp⟩, hnz⟩ := hn
        have h1 : ArithmeticFunction.vonMangoldt n ≠ 0 := left_ne_zero_of_mul hnz
        have h2 : ArithmeticFunction.vonMangoldt (n + h) ≠ 0 := right_ne_zero_of_mul hnz
        have hpp1 : IsPrimePow n := by by_contra h'; exact h1 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h')
        have hpp2 : IsPrimePow (n + h) := by by_contra h'; exact h2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h')
        rw [not_and_or] at hnotp
        rw [Finset.mem_union]
        rcases hnotp with hnp | hnp
        · left
          rw [isPrimePow_nat_iff] at hpp1
          obtain ⟨p, k, hp, hk0, hpk⟩ := hpp1
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have hk1 : k = 1 := by omega
            subst hk1; rw [pow_one] at hpk; subst hpk; exact hnp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, by dsimp only [N]; omega⟩, p, k, hp, hk2, hpk.symm⟩
        · right
          rw [isPrimePow_nat_iff] at hpp2
          obtain ⟨p, k, hp, hk0, hpk⟩ := hpp2
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have hk1 : k = 1 := by omega
            subst hk1; rw [pow_one] at hpk; rw [← hpk] at hnp; exact hnp hp
          rw [Finset.mem_image]
          refine ⟨n + h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp only [N]; omega⟩, p, k, hp, hk2, hpk.symm⟩, Nat.add_sub_cancel n h⟩
      have hcard_bad : badNZ.card ≤ 2 * (Nat.sqrt N * Nat.log 2 N) := by
        calc badNZ.card ≤ (PP ∪ PP.image (fun m => m - h)).card := Finset.card_le_card hsub_PP
          _ ≤ PP.card + (PP.image (fun m => m - h)).card := Finset.card_union_le _ _
          _ ≤ PP.card + PP.card := Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * PP.card := by ring
          _ ≤ 2 * (Nat.sqrt N * Nat.log 2 N) := Nat.mul_le_mul_left 2 (proper_prime_powers_card_le N)
      have hNR : (N : ℝ) ≤ 2 * y := by
        dsimp only [N]; push_cast
        have := Nat.floor_le hy0.le; linarith
      have hterm_le : ∀ n ∈ badNZ,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) ≤ (Real.log (2 * y)) ^ 2 := by
        intro n hn
        simp only [badNZ, bad, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnh0 : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by positivity
        have hn_le : (n : ℝ) ≤ 2 * y := by
          have := Nat.floor_le hy0.le
          have : (n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hn.1.1.2
          linarith
        have hnh_le : ((n + h : ℕ) : ℝ) ≤ 2 * y := by
          have := Nat.floor_le hy0.le
          have : (n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hn.1.1.2
          push_cast; linarith
        have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * y) :=
          (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hn0 hn_le)
        have h2 : ArithmeticFunction.vonMangoldt (n + h) ≤ Real.log (2 * y) :=
          (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hnh0 hnh_le)
        rw [sq]
        exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by linarith))
      rw [hsum_nz]
      have hsum_le : ∑ n ∈ badNZ, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) ≤
          (2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ))) * (Real.log (2 * y)) ^ 2 := by
        calc _ ≤ ∑ _n ∈ badNZ, (Real.log (2 * y)) ^ 2 := Finset.sum_le_sum hterm_le
          _ = (badNZ.card : ℝ) * (Real.log (2 * y)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ))) * (Real.log (2 * y)) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact_mod_cast hcard_bad
      have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (2 * y) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
        have h1 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le N
        linarith
      have hlog2_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (2 * y) := by
        have hN_pos : 1 ≤ N := by
          dsimp only [N]
          have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_cast; linarith)
          omega
        have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (2 * y) := by
          have := Real.log_le_log (by positivity) (hpow.trans hNR)
          rwa [Real.log_pow] at this
        have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
          have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
            have := Real.exp_one_lt_d9
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have := Real.log_lt_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at this
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
      have hlog3 : (Real.log (2 * y)) ^ 3 ≤ 1000 * (2 * y) ^ (3 / 10 : ℝ) := by
        have h1 := real_log_le_ten_rpow_tenth (by linarith : (1 : ℝ) ≤ 2 * y)
        have h2 : (Real.log (2 * y)) ^ 3 ≤ (10 * (2 * y) ^ (1 / 10 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 3
        have h3 : ((2 * y) ^ (1 / 10 : ℝ)) ^ 3 = (2 * y) ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul (by positivity)]; norm_num
        calc (Real.log (2 * y)) ^ 3 ≤ 1000 * ((2 * y) ^ (1 / 10 : ℝ)) ^ 3 := by linarith
          _ = 1000 * (2 * y) ^ (3 / 10 : ℝ) := by rw [h3]
      have hprod_le : (2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ))) * (Real.log (2 * y)) ^ 2 ≤
          4000 * (2 * y) ^ (4 / 5 : ℝ) := by
        have hpow_comb : (2 * y) ^ (1 / 2 : ℝ) * (2 * y) ^ (3 / 10 : ℝ) = (2 * y) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        calc (2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ))) * (Real.log (2 * y)) ^ 2
            ≤ (2 * ((2 * y) ^ (1 / 2 : ℝ) * (2 * Real.log (2 * y)))) * (Real.log (2 * y)) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)) (by norm_num)) (sq_nonneg _)
          _ = 4 * (2 * y) ^ (1 / 2 : ℝ) * (Real.log (2 * y)) ^ 3 := by ring
          _ ≤ 4 * (2 * y) ^ (1 / 2 : ℝ) * (1000 * (2 * y) ^ (3 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog3 (by positivity)
          _ = 4000 * ((2 * y) ^ (1 / 2 : ℝ) * (2 * y) ^ (3 / 10 : ℝ)) := by ring
          _ = 4000 * (2 * y) ^ (4 / 5 : ℝ) := by rw [hpow_comb]
      have hdiv_pow : (2 * y) ^ (4 / 5 : ℝ) / y = (2 : ℝ) ^ (4 / 5 : ℝ) * y ^ (-(1 / 5 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hy0.le, mul_div_assoc]
        congr 1
        rw [show y ^ (4 / 5 : ℝ) / y = y ^ (4 / 5 : ℝ) * y⁻¹ by ring, ← Real.rpow_neg_one y, ← Real.rpow_add hy0]
        norm_num
      calc (∑ n ∈ badNZ, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) / y
          ≤ (4000 * (2 * y) ^ (4 / 5 : ℝ)) / y := div_le_div_of_nonneg_right (hsum_le.trans hprod_le) hy0.le
        _ = 4000 * ((2 * y) ^ (4 / 5 : ℝ) / y) := by ring
        _ = (4000 * (2 : ℝ) ^ (4 / 5 : ℝ)) * y ^ (-(1 / 5 : ℝ)) := by rw [hdiv_pow]; ring
    have hbd_norm : ∀ᶠ y : ℝ in atTop,
        ‖((∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)) - primePairSum h y) / y‖ ≤
          (4000 * (2 : ℝ) ^ (4 / 5 : ℝ)) * y ^ (-(1 / 5 : ℝ)) :=
      hbd.mono fun y hy => by rw [Real.norm_eq_abs]; exact hy
    have hzero : Tendsto (fun y : ℝ => (4000 * (2 : ℝ) ^ (4 / 5 : ℝ)) * y ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul
        (4000 * (2 : ℝ) ^ (4 / 5 : ℝ))
    exact squeeze_zero_norm' hbd_norm hzero
  have hsub := hLam.sub hdiff_zero
  rw [sub_zero] at hsub
  exact hsub.congr (fun y => by ring)

/-! #### Endpoint 1 (prime-pair count) and Endpoint 2 (logarithmically weighted sum) -/

/-- Endpoint 1: `((primePairSet h X).card : ℝ) * (Real.log X)² / X → S_even h`. -/
theorem endpoint_count_tendsto {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun X : ℝ => ((primePairSet h X).card : ℝ) * (Real.log X) ^ 2 / X)
      atTop (𝓝 (S_even h)) := by
  have hA := primePairSum_tendsto hθ1 hθ2 hν1 hν2 hH hh
  -- Lower bound: `(primePairSum h X / X) * (Real.log X / Real.log (X + h))² ≤ card * (log X)² / X`
  have hlo_lim : Tendsto (fun X : ℝ => (primePairSum h X / X) * (Real.log X / Real.log (X + (h : ℝ))) ^ 2)
      atTop (𝓝 (S_even h)) := by
    have hlog_ratio : Tendsto (fun X : ℝ => Real.log X / Real.log (X + (h : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun X : ℝ => Real.log (X + (h : ℝ)) / Real.log X) atTop (𝓝 1) := by
        have hdiff : Tendsto (fun X : ℝ => Real.log (1 + (h : ℝ) / X) / Real.log X) atTop (𝓝 0) := by
          have h1 : Tendsto (fun X : ℝ => Real.log (1 + (h : ℝ) / X)) atTop (𝓝 (Real.log 1)) := by
            have h0 : Tendsto (fun X : ℝ => (h : ℝ) / X) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_id
            have hadd : Tendsto (fun X : ℝ => 1 + (h : ℝ) / X) atTop (𝓝 1) := by
              simpa using tendsto_const_nhds.add h0
            exact (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
          rw [Real.log_one] at h1
          exact h1.div_atTop Real.tendsto_log_atTop
        have hsum : Tendsto (fun X : ℝ => 1 + Real.log (1 + (h : ℝ) / X) / Real.log X) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hdiff
        refine hsum.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with X hX
        have hX0 : 0 < X := by linarith
        have hlogX : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hsplit : X + (h : ℝ) = X * (1 + (h : ℝ) / X) := by field_simp [hX0.ne']
        rw [hsplit, Real.log_mul hX0.ne' (by positivity), add_div, div_self hlogX]
      simpa using (hinv.inv₀ one_ne_zero).congr fun X => by rw [inv_div]
    simpa using hA.mul (hlog_ratio.pow 2)
  -- Upper bound: `1 / Real.log X + (primePairSum h X / X) * (Real.log X / Real.log (X / (Real.log X)³))²`
  have hhi_lim : Tendsto (fun X : ℝ =>
      1 / Real.log X + (primePairSum h X / X) * (Real.log X / Real.log (X / (Real.log X) ^ 3)) ^ 2)
      atTop (𝓝 (S_even h)) := by
    have h1 : Tendsto (fun X : ℝ => 1 / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hlog_ratio : Tendsto (fun X : ℝ => Real.log X / Real.log (X / (Real.log X) ^ 3)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun X : ℝ => Real.log (X / (Real.log X) ^ 3) / Real.log X) atTop (𝓝 1) := by
        have hll : Tendsto (fun X : ℝ => 3 * Real.log (Real.log X) / Real.log X) atTop (𝓝 0) := by
          have hcore : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
            have hbd : ∀ᶠ u : ℝ in atTop, |Real.log u / u| ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
              filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
              have hu0 : 0 < u := by linarith
              rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hu) hu0.le)]
              have hls : Real.log u ≤ 2 * Real.sqrt u := by
                have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
                  calc Real.log u = Real.log (Real.sqrt u ^ 2) := by rw [Real.sq_sqrt hu0.le]
                    _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; norm_num
                rw [h2]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu0)]
              have hpow : Real.sqrt u / u = u ^ (-(1 / 2 : ℝ)) := by
                rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu0]; norm_num
              calc Real.log u / u ≤ (2 * Real.sqrt u) / u := div_le_div_of_nonneg_right hls hu0.le
                _ = 2 * (Real.sqrt u / u) := by ring
                _ = 2 * u ^ (-(1 / 2 : ℝ)) := by rw [hpow]
            have hbd_norm : ∀ᶠ u : ℝ in atTop, ‖Real.log u / u‖ ≤ 2 * u ^ (-(1 / 2 : ℝ)) :=
              hbd.mono fun u hu => by rw [Real.norm_eq_abs]; exact hu
            have hzero : Tendsto (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
              simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
            exact squeeze_zero_norm' hbd_norm hzero
          have := (hcore.comp Real.tendsto_log_atTop).const_mul 3
          simpa [mul_div_assoc] using this
        have hsub : Tendsto (fun X : ℝ => 1 - 3 * Real.log (Real.log X) / Real.log X) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hll
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Real.exp 2)] with X hX
        have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hX
        have hlogX_ge : 2 ≤ Real.log X := by
          have := Real.log_le_log (Real.exp_pos 2) hX; rwa [Real.log_exp] at this
        have hlogX0 : 0 < Real.log X := by linarith
        rw [Real.log_div hX0.ne' (pow_ne_zero 3 hlogX0.ne'), Real.log_pow, sub_div, div_self hlogX0.ne']
        norm_num
      simpa using (hinv.inv₀ one_ne_zero).congr fun X => by rw [inv_div]
    simpa using h1.add (hA.mul (hlog_ratio.pow 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with X hX
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hlogXh : 0 < Real.log (X + (h : ℝ)) := Real.log_pos (by linarith)
    have hA_le : primePairSum h X ≤ ((primePairSet h X).card : ℝ) * (Real.log (X + (h : ℝ))) ^ 2 := by
      unfold primePairSum
      calc ∑ p ∈ primePairSet h X, Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ)
          ≤ ∑ _p ∈ primePairSet h X, (Real.log (X + (h : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have hpX : p ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
            have hpR : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0.le).mp hpX
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
            have h1 : Real.log (p : ℝ) ≤ Real.log (X + (h : ℝ)) := Real.log_le_log hp0 (by linarith)
            have h2 : Real.log ((p + h : ℕ) : ℝ) ≤ Real.log (X + (h : ℝ)) :=
              Real.log_le_log (by positivity) (by push_cast; linarith)
            rw [sq]
            exact mul_le_mul h1 h2 (Real.log_nonneg (by push_cast; linarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp1])) hlogXh.le
        _ = ((primePairSet h X).card : ℝ) * (Real.log (X + (h : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (primePairSum h X / X) * (Real.log X / Real.log (X + (h : ℝ))) ^ 2
        ≤ (((primePairSet h X).card : ℝ) * (Real.log (X + (h : ℝ))) ^ 2 / X) *
            (Real.log X / Real.log (X + (h : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA_le hX0.le) (sq_nonneg _)
      _ = ((primePairSet h X).card : ℝ) * (Real.log X) ^ 2 / X := by field_simp [hX0.ne', hlogXh.ne']
  · -- Upper bound for `X ≥ exp 100` (so `Y := X / (log X)^3 ≥ 2`, `log Y > 0`)
    have hY_big : ∀ᶠ X : ℝ in atTop, 2 ≤ X / (Real.log X) ^ 3 := by
      have hlim : Tendsto (fun X : ℝ => X / (Real.log X) ^ 3) atTop atTop := by
        have hbd : ∀ᶠ X : ℝ in atTop, (1 / 1000 : ℝ) * X ^ (7 / 10 : ℝ) ≤ X / (Real.log X) ^ 3 := by
          filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with X hX
          have hX0 : 0 < X := by linarith
          have hlog3 : (Real.log X) ^ 3 ≤ 1000 * X ^ (3 / 10 : ℝ) := by
            have h1 := real_log_le_ten_rpow_tenth (by linarith)
            have h2 : (Real.log X) ^ 3 ≤ (10 * X ^ (1 / 10 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 3
            have h3 : (X ^ (1 / 10 : ℝ)) ^ 3 = X ^ (3 / 10 : ℝ) := by
              rw [← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul hX0.le]; norm_num
            linarith
          have hpow : X / X ^ (3 / 10 : ℝ) = X ^ (7 / 10 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hX0.le]
            nth_rw 1 [← Real.rpow_one X]; rw [← Real.rpow_add hX0]; norm_num
          calc (1 / 1000 : ℝ) * X ^ (7 / 10 : ℝ) = X / (1000 * X ^ (3 / 10 : ℝ)) := by rw [← hpow]; ring
            _ ≤ X / (Real.log X) ^ 3 := div_le_div_of_nonneg_left hX0.le (pow_pos (Real.log_pos (by linarith)) 3) hlog3
        exact Filter.tendsto_atTop_mono' atTop hbd
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).const_mul_atTop (by norm_num))
      exact hlim.eventually_ge_atTop 2
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hY_big] with X hX hY2
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    set Y : ℝ := X / (Real.log X) ^ 3
    have hY0 : 0 < Y := by linarith
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    -- Split `primePairSet h X` at `⌊Y⌋₊`
    let S_lo := (primePairSet h X).filter (fun p => p ≤ ⌊Y⌋₊)
    let S_hi := (primePairSet h X).filter (fun p => ¬(p ≤ ⌊Y⌋₊))
    have hcard_eq : ((primePairSet h X).card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := primePairSet h X) (p := fun p => p ≤ ⌊Y⌋₊)).symm
    have hlo_card : (S_lo.card : ℝ) ≤ Y := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊Y⌋₊ := fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
        exact Finset.mem_Icc.mpr ⟨h2.1, h1.2⟩
      have hle : S_lo.card ≤ ⌊Y⌋₊ := by
        calc S_lo.card ≤ (Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_le_card hsub
          _ = ⌊Y⌋₊ := by rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hY0.le)
    have hhi_card : (S_hi.card : ℝ) * (Real.log Y) ^ 2 ≤ primePairSum h X := by
      unfold primePairSum
      calc (S_hi.card : ℝ) * (Real.log Y) ^ 2 = ∑ _p ∈ S_hi, (Real.log Y) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpY : Y < (p : ℝ) := Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hp).2)
            have h1 : Real.log Y ≤ Real.log (p : ℝ) := Real.log_le_log hY0 hpY.le
            have h2 : Real.log Y ≤ Real.log ((p + h : ℕ) : ℝ) := Real.log_le_log hY0 (by push_cast; linarith)
            rw [sq]; exact mul_le_mul h1 h2 hlogY.le (hlogY.le.trans h1)
        _ ≤ ∑ p ∈ primePairSet h X, Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => by
              have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
              exact mul_nonneg (Real.log_nonneg hpR) (Real.log_nonneg (by push_cast; linarith))
    have hpiece1 : (S_lo.card : ℝ) * (Real.log X) ^ 2 / X ≤ 1 / Real.log X := by
      calc (S_lo.card : ℝ) * (Real.log X) ^ 2 / X
          ≤ Y * (Real.log X) ^ 2 / X := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlo_card (sq_nonneg _)) hX0.le
        _ = 1 / Real.log X := by dsimp only [Y]; field_simp [hX0.ne', hlogX.ne']
    have hpiece2 : (S_hi.card : ℝ) * (Real.log X) ^ 2 / X ≤
        (primePairSum h X / X) * (Real.log X / Real.log Y) ^ 2 := by
      have h1 : (S_hi.card : ℝ) ≤ primePairSum h X / (Real.log Y) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hlogY)).mpr hhi_card
      calc (S_hi.card : ℝ) * (Real.log X) ^ 2 / X
          ≤ (primePairSum h X / (Real.log Y) ^ 2) * (Real.log X) ^ 2 / X :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hX0.le
        _ = (primePairSum h X / X) * (Real.log X / Real.log Y) ^ 2 := by ring
    rw [hcard_eq, add_mul, add_div]
    exact add_le_add hpiece1 hpiece2

/-- Endpoint 2 (Corollary 1.3): logarithmically weighted prime-pair sum divided by `log X` tends to `S_even h`. -/
theorem endpoint_weighted_tendsto {θ ν : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < (39 - Real.sqrt 177) / 32)
    (hν1 : 0 < ν) (hν2 : ν ≤ 1 / 4) (hH : LeeMixed.H θ ν) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun X : ℝ =>
      (∑ p ∈ primePairSet h (X - (h : ℝ)),
        Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) *
          (1 / ((p + h : ℕ) : ℝ) - 1 / X)) / Real.log X)
      atTop (𝓝 (S_even h)) := by
  have hA := primePairSum_tendsto hθ1 hθ2 hν1 hν2 hH hh
  -- Step 1: Shifted asymptotic `primePairSum h (t - h) / t → S_even h`
  have hAt : Tendsto (fun t : ℝ => primePairSum h (t - (h : ℝ)) / t) atTop (𝓝 (S_even h)) := by
    have hshift : Tendsto (fun t : ℝ => t - (h : ℝ)) atTop atTop :=
      Filter.Tendsto.atTop_add tendsto_id tendsto_const_nhds
    have hratio : Tendsto (fun t : ℝ => (t - (h : ℝ)) / t) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => 1 - (h : ℝ) / t) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (h : ℝ))).div_atTop tendsto_id)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : t ≠ 0 := by linarith
      field_simp [ht0]
    have hmul := (hA.comp hshift).mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ((h : ℝ) + 1)] with t ht
    have hth : t - (h : ℝ) ≠ 0 := by linarith
    dsimp only [Function.comp_def]
    field_simp [hth]
  -- Step 2: Exact integral identity `B_h(X) = ∫ t in 2..X, primePairSum h (t - h) / t²` for `X ≥ h + 2`!
  have hB_eq (X : ℝ) (hX : (h : ℝ) + 2 ≤ X) :
      (∑ p ∈ primePairSet h (X - (h : ℝ)),
        Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) * (1 / ((p + h : ℕ) : ℝ) - 1 / X)) =
      ∫ t in (2 : ℝ)..X, primePairSum h (t - (h : ℝ)) / t ^ 2 := by
    have hX2 : 2 ≤ X := by linarith
    -- For each `p ∈ primePairSet h (X - h)`, express `1/(p+h) - 1/X = ∫_2^X indicator [p+h, ∞) t / t²`
    have hterm (p : ℕ) (hp : p ∈ primePairSet h (X - (h : ℝ))) :
        Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) * (1 / ((p + h : ℕ) : ℝ) - 1 / X) =
        ∫ t in (2 : ℝ)..X, (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2 := by
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime : Nat.Prime p := hp_mem.2.1
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hpX : p ≤ ⌊X - (h : ℝ)⌋₊ := (Finset.mem_Icc.mp hp_mem.1).2
      have hph_ge2 : (2 : ℝ) ≤ ((p + h : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p + h by omega)
      have hph_leX : ((p + h : ℕ) : ℝ) ≤ X := by
        have : (p : ℝ) ≤ X - (h : ℝ) := (Nat.le_floor_iff (by linarith)).mp hpX
        push_cast; linarith
      have hint_a : IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
          volume 2 ((p + h : ℕ) : ℝ) := by
        have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 2 ((p + h : ℕ) : ℝ) := intervalIntegrable_const
        refine hzero.congr_ae ?_
        have hcompl : ∀ t ∈ Set.Ioo (2 : ℝ) ((p + h : ℕ) : ℝ),
            (0 : ℝ) = (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2 := by
          intro t ht
          simp only [not_le.mpr ht.2, ↓reduceIte, zero_div]
        have hae : ∀ᵐ t ∂(volume.restrict (Set.uIoc (2 : ℝ) ((p + h : ℕ) : ℝ))), t ∈ Set.Ioo (2 : ℝ) ((p + h : ℕ) : ℝ) := by
          rw [Set.uIoc_of_le hph_ge2]
          have hne : ∀ᵐ t ∂volume, t ≠ ((p + h : ℕ) : ℝ) := by
            rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htn
          exact ⟨ht.1, lt_of_le_of_ne ht.2 htn⟩
        filter_upwards [hae] with t ht
        exact hcompl t ht
      have hint_b : IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
          volume ((p + h : ℕ) : ℝ) X := by
        have hc : ContinuousOn (fun t : ℝ => (Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ)) / t ^ 2)
            (Set.uIcc ((p + h : ℕ) : ℝ) X) := by
          rw [Set.uIcc_of_le hph_leX]
          exact continuousOn_const.div (continuousOn_pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
        refine hc.intervalIntegrable.congr fun t ht => ?_
        rw [Set.uIoc_of_le hph_leX] at ht
        simp only [ht.1.le, ↓reduceIte]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
      have hleft_zero : ∫ t in (2 : ℝ)..((p + h : ℕ) : ℝ),
            (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le hph_ge2]
        refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((p + h : ℕ) : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with t htn ht
        simp only [not_le.mpr (lt_of_le_of_ne ht.2 htn), ↓reduceIte, zero_div]
      have hright_eq : ∫ t in ((p + h : ℕ) : ℝ)..X,
            (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2 =
          (Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ)) * ∫ t in ((p + h : ℕ) : ℝ)..X, (t ^ 2)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hph_leX] at ht
        simp only [ht.1, ↓reduceIte, div_eq_mul_inv]
      have hftc : ∫ t in ((p + h : ℕ) : ℝ)..X, (t ^ 2)⁻¹ = 1 / ((p + h : ℕ) : ℝ) - 1 / X := by
        have hd : ∀ t ∈ Set.uIcc ((p + h : ℕ) : ℝ) X, HasDerivAt (fun u : ℝ => -u⁻¹) (t ^ 2)⁻¹ t := by
          intro t ht
          rw [Set.uIcc_of_le hph_leX] at ht
          have htne : t ≠ 0 := by linarith [ht.1]
          have hd1 : HasDerivAt (fun u : ℝ => -u⁻¹) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv htne).neg
          simpa only [neg_neg] using hd1
        have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc ((p + h : ℕ) : ℝ) X) := by
          rw [Set.uIcc_of_le hph_leX]
          exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
        ring
      rw [hleft_zero, zero_add, hright_eq, hftc]
    have hint_term (p : ℕ) (hp : p ∈ primePairSet h (X - (h : ℝ))) :
        IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
          volume 2 X := by
      have hp_mem := Finset.mem_filter.mp hp
      have hp2 : 2 ≤ p := hp_mem.2.1.two_le
      have hpX : p ≤ ⌊X - (h : ℝ)⌋₊ := (Finset.mem_Icc.mp hp_mem.1).2
      have hph_ge2 : (2 : ℝ) ≤ ((p + h : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p + h by omega)
      have hph_leX : ((p + h : ℕ) : ℝ) ≤ X := by
        have : (p : ℝ) ≤ X - (h : ℝ) := (Nat.le_floor_iff (by linarith)).mp hpX
        push_cast; linarith
      have hint_a : IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
          volume 2 ((p + h : ℕ) : ℝ) := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Set.uIoc_of_le hph_ge2]
        have hne : ∀ᵐ t ∂volume, t ≠ ((p + h : ℕ) : ℝ) := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htn
        simp only [not_le.mpr (lt_of_le_of_ne ht.2 htn), ↓reduceIte, zero_div]
      have hint_b : IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
          volume ((p + h : ℕ) : ℝ) X := by
        have hc : ContinuousOn (fun t : ℝ => (Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ)) / t ^ 2)
            (Set.uIcc ((p + h : ℕ) : ℝ) X) := by
          rw [Set.uIcc_of_le hph_leX]
          exact continuousOn_const.div (continuousOn_pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
        refine hc.intervalIntegrable.congr fun t ht => ?_
        rw [Set.uIoc_of_le hph_leX] at ht; simp only [ht.1.le, ↓reduceIte]
      exact hint_a.trans hint_b
    rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_term]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hX2] at ht
    rw [← Finset.sum_div]
    congr 1
    rw [← Finset.sum_filter]
    unfold primePairSum
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [primePairSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp1, _⟩, hpp⟩, hpht⟩
      have hp_le : p ≤ ⌊t - (h : ℝ)⌋₊ := Nat.le_floor (by push_cast at hpht; linarith)
      exact ⟨⟨hp1, hp_le⟩, hpp⟩
    · rintro ⟨⟨hp1, hpt⟩, hpp⟩
      have hth_nn : 0 ≤ t - (h : ℝ) := by
        by_contra hlt; push Not at hlt
        have hfl0 : ⌊t - (h : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have hp_le_th : (p : ℝ) ≤ t - (h : ℝ) := (Nat.le_floor_iff hth_nn).mp hpt
      have hp_le_Xh : p ≤ ⌊X - (h : ℝ)⌋₊ := Nat.le_floor (by linarith [ht.2])
      exact ⟨⟨⟨hp1, hp_le_Xh⟩, hpp⟩, by push_cast; linarith⟩
  -- Step 3: Interval integrability of `primePairSum h (t - h) / t²` on `[2, X]`
  have hB_int (X : ℝ) (hX : (h : ℝ) + 2 ≤ X) :
      IntervalIntegrable (fun t : ℝ => primePairSum h (t - (h : ℝ)) / t ^ 2) volume 2 X := by
    have hX2 : 2 ≤ X := by linarith
    have hfn : ∀ t ∈ Set.uIcc (2 : ℝ) X,
        primePairSum h (t - (h : ℝ)) / t ^ 2 =
        ∑ p ∈ primePairSet h (X - (h : ℝ)),
          (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2 := by
      intro t ht
      rw [Set.uIcc_of_le hX2] at ht
      rw [← Finset.sum_div]; congr 1
      rw [← Finset.sum_filter]; unfold primePairSum
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [primePairSet, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hpt⟩, hpp⟩
        have hth_nn : 0 ≤ t - (h : ℝ) := by
          by_contra hlt; push Not at hlt
          have hfl0 : ⌊t - (h : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have hp_le_th : (p : ℝ) ≤ t - (h : ℝ) := (Nat.le_floor_iff hth_nn).mp hpt
        have hp_le_Xh : p ≤ ⌊X - (h : ℝ)⌋₊ := Nat.le_floor (by linarith [ht.2])
        exact ⟨⟨⟨hp1, hp_le_Xh⟩, hpp⟩, by push_cast; linarith⟩
      · rintro ⟨⟨⟨hp1, _⟩, hpp⟩, hpht⟩
        exact ⟨⟨hp1, Nat.le_floor (by push_cast at hpht; linarith)⟩, hpp⟩
    have hsum_int : IntervalIntegrable (fun t : ℝ => ∑ p ∈ primePairSet h (X - (h : ℝ)),
          (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
        volume 2 X := by
      have hsi : IntervalIntegrable (∑ p ∈ primePairSet h (X - (h : ℝ)),
            fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
          volume 2 X := by
        refine IntervalIntegrable.sum _ fun p hp => ?_
        have hp_mem := Finset.mem_filter.mp hp
        have hp2 : 2 ≤ p := hp_mem.2.1.two_le
        have hpX : p ≤ ⌊X - (h : ℝ)⌋₊ := (Finset.mem_Icc.mp hp_mem.1).2
        have hph_ge2 : (2 : ℝ) ≤ ((p + h : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p + h by omega)
        have hph_leX : ((p + h : ℕ) : ℝ) ≤ X := by
          have : (p : ℝ) ≤ X - (h : ℝ) := (Nat.le_floor_iff (by linarith)).mp hpX
          push_cast; linarith
        have hint_a : IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
            volume 2 ((p + h : ℕ) : ℝ) := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          rw [Set.uIoc_of_le hph_ge2]
          have hne : ∀ᵐ t ∂volume, t ≠ ((p + h : ℕ) : ℝ) := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htn
          simp only [not_le.mpr (lt_of_le_of_ne ht.2 htn), ↓reduceIte, zero_div]
        have hint_b : IntervalIntegrable (fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2)
            volume ((p + h : ℕ) : ℝ) X := by
          have hc : ContinuousOn (fun t : ℝ => (Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ)) / t ^ 2)
              (Set.uIcc ((p + h : ℕ) : ℝ) X) := by
            rw [Set.uIcc_of_le hph_leX]
            exact continuousOn_const.div (continuousOn_pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
          refine hc.intervalIntegrable.congr fun t ht => ?_
          rw [Set.uIoc_of_le hph_leX] at ht; simp only [ht.1.le, ↓reduceIte]
        exact hint_a.trans hint_b
      have heq_sum : (∑ p ∈ primePairSet h (X - (h : ℝ)),
            fun t : ℝ => (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2) =
          fun t : ℝ => ∑ p ∈ primePairSet h (X - (h : ℝ)),
            (if ((p + h : ℕ) : ℝ) ≤ t then Real.log (p : ℝ) * Real.log ((p + h : ℕ) : ℝ) else 0) / t ^ 2 := by
        ext t; exact Finset.sum_apply t _ _
      rwa [heq_sum] at hsi
    exact hsum_int.congr fun t ht => (hfn t (Set.uIoc_subset_uIcc ht)).symm
  -- Step 4: Integrate `primePairSum h (t - h) / t → S_even h` against `dt / t`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hAt) (ε / 2) (half_pos hε)
  set T₀ : ℝ := max ((h : ℝ) + 2) T₁
  have hT₀2 : 2 ≤ T₀ := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg h)) (le_max_left _ _)
  have hT₀0 : 0 < T₀ := by linarith
  have hT₀h : (h : ℝ) + 2 ≤ T₀ := le_max_left _ _
  set C₀ : ℝ := |∫ t in (2 : ℝ)..T₀, primePairSum h (t - (h : ℝ)) / t ^ 2| + |S_even h| * |Real.log T₀|
  refine ⟨max T₀ (Real.exp (4 * (C₀ + 1) / ε)), fun X hX => ?_⟩
  have hXT₀ : T₀ ≤ X := (le_max_left _ _).trans hX
  have hXexp : Real.exp (4 * (C₀ + 1) / ε) ≤ X := (le_max_right _ _).trans hX
  have hXh2 : (h : ℝ) + 2 ≤ X := hT₀h.trans hXT₀
  have hX0 : 0 < X := by linarith
  have hlogX_ge : 4 * (C₀ + 1) / ε ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  rw [hB_eq X hXh2]
  have hint_full := hB_int X hXh2
  have hint_lo := hB_int T₀ hT₀h
  have hint_hi : IntervalIntegrable (fun t : ℝ => primePairSum h (t - (h : ℝ)) / t ^ 2) volume T₀ X :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ X)]; exact ⟨hT₀2, hXT₀⟩)
      Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_lo hint_hi]
  have hinv_int : IntervalIntegrable (fun t : ℝ => t⁻¹) volume T₀ X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hXT₀]
    exact continuousOn_inv₀.mono fun t ht => (by linarith [ht.1] : t ≠ 0)
  have hinv_eval : ∫ t in T₀..X, t⁻¹ = Real.log X - Real.log T₀ := by
    rw [integral_inv_of_pos hT₀0 hX0, Real.log_div hX0.ne' hT₀0.ne']
  have htail_hi : ∫ t in T₀..X, primePairSum h (t - (h : ℝ)) / t ^ 2 ≤ (S_even h + ε / 2) * (Real.log X - Real.log T₀) := by
    rw [← hinv_eval, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hXT₀ hint_hi (hinv_int.const_mul _) fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hT₀0 ht.1
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hT₁ t ((le_max_right _ _).trans ht.1))).2
    have h1' : primePairSum h (t - (h : ℝ)) / t ≤ S_even h + ε / 2 := by linarith
    have heq : primePairSum h (t - (h : ℝ)) / t ^ 2 = (primePairSum h (t - (h : ℝ)) / t) * t⁻¹ := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr ht0.le)
  have htail_lo : (S_even h - ε / 2) * (Real.log X - Real.log T₀) ≤ ∫ t in T₀..X, primePairSum h (t - (h : ℝ)) / t ^ 2 := by
    rw [← hinv_eval, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hXT₀ (hinv_int.const_mul _) hint_hi fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hT₀0 ht.1
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hT₁ t ((le_max_right _ _).trans ht.1))).1
    have h1' : S_even h - ε / 2 ≤ primePairSum h (t - (h : ℝ)) / t := by linarith
    have heq : primePairSum h (t - (h : ℝ)) / t ^ 2 = (primePairSum h (t - (h : ℝ)) / t) * t⁻¹ := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr ht0.le)
  have hlogT₀_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  have hlog_sub_nn : 0 ≤ Real.log X - Real.log T₀ := sub_nonneg.mpr (Real.log_le_log hT₀0 hXT₀)
  have hC₀_lt : C₀ / Real.log X < ε / 2 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : 4 * (C₀ + 1) ≤ Real.log X * ε := (div_le_iff₀ hε).mp hlogX_ge
    have hC₀_nn : 0 ≤ C₀ := by positivity
    linarith
  have hrem_abs : |(∫ t in (2 : ℝ)..T₀, primePairSum h (t - (h : ℝ)) / t ^ 2) - S_even h * Real.log T₀| ≤ C₀ := by
    calc |(∫ t in (2 : ℝ)..T₀, primePairSum h (t - (h : ℝ)) / t ^ 2) - S_even h * Real.log T₀|
        ≤ |∫ t in (2 : ℝ)..T₀, primePairSum h (t - (h : ℝ)) / t ^ 2| + |S_even h * Real.log T₀| := abs_sub _ _
      _ = C₀ := by rw [abs_mul]
  have hrem_lo := (abs_le.mp hrem_abs).1
  have hrem_hi := (abs_le.mp hrem_abs).2
  have hupper : ((∫ t in (2 : ℝ)..T₀, primePairSum h (t - (h : ℝ)) / t ^ 2) +
        ∫ t in T₀..X, primePairSum h (t - (h : ℝ)) / t ^ 2) / Real.log X < S_even h + ε := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 : (ε / 2) * (Real.log X - Real.log T₀) ≤ (ε / 2) * Real.log X := by nlinarith
    have h2 : C₀ < (ε / 2) * Real.log X := (div_lt_iff₀ hlogX_pos).mp hC₀_lt
    linarith
  have hlower : S_even h - ε < ((∫ t in (2 : ℝ)..T₀, primePairSum h (t - (h : ℝ)) / t ^ 2) +
        ∫ t in T₀..X, primePairSum h (t - (h : ℝ)) / t ^ 2) / Real.log X := by
    rw [lt_div_iff₀ hlogX_pos]
    have h1 : -(ε / 2) * Real.log X ≤ -(ε / 2) * (Real.log X - Real.log T₀) := by nlinarith
    have h2 : C₀ < (ε / 2) * Real.log X := (div_lt_iff₀ hlogX_pos).mp hC₀_lt
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LeeRatiosPrimeCountEndpoint
