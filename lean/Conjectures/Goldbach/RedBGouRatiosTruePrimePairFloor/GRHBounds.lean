import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.GRHBoundsAux2

/-!
Family GRH: bounds for Dirichlet L-functions in the half-plane to the right of the critical line,
paper Section 2.6 and the inputs of (3.25). Uniform in the conductor.
-/

namespace GouB2

/-- Polynomial bound `|L(s,χ)| ≤ C q (1+|s|)` for nonprincipal `χ` and `Re s ≥ 1/4` (unconditional).
Stands for the convexity bound used in (3.25). Proof: Abel summation `L(s,χ) = s ∫_1^∞ S(x) x^(-s-1) dx`
with `|S(x)| ≤ q` (Mathlib `LSeries_eq_mul_integral` for `Re s > 1`, then the identity theorem). -/
theorem LFunction_poly_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 / 4 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ C * (q : ℝ) * (1 + ‖s‖) := by
  refine ⟨8, by norm_num, fun q _ χ hχ s hs => ?_⟩
  refine (LFunction_poly_bound_aux χ hχ hs).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Polynomial bound for zeta away from its pole, `Re s ≥ 1/4` (unconditional).
Proof: `ζ(s) = s/(s-1) - s ∫_1^∞ {x} x^(-s-1) dx`, or the library bounds for zeta. -/
theorem zeta_poly_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) := by
  refine ⟨8, by norm_num, fun s hs h1 => ?_⟩
  refine (zeta_poly_bound_aux hs h1).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

/-- Paper (2.21): under GRH, `L'/L(s,χ) ≪_η log(q(2+|t|))` for primitive `χ` and `Re s ≥ 1/2 + η`
(for `q = 1` away from the pole). Proof: `landau_logDeriv_le_of_ne_zero` of the library file
`AnalyticToolsComplexAnalysisBorelCaratheodory` on the disc of centre `2 + it`, radius `3/2`,
with `LFunction_poly_bound` (for `q = 1`: applied to `(s-1) ζ(s)`); Dirichlet series for `Re s ≥ 3`. -/
theorem logDeriv_LFunction_bound (hGRH : GRH) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ s : ℂ, 1 / 2 + η ≤ s.re → (1 < q ∨ 1 / 4 ≤ ‖s - 1‖) →
          ‖LD χ s‖ ≤ C * Real.log ((q : ℝ) * (2 + |s.im|)) := by
  intro η hη
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = 3 / 2 + η / 2 := ⟨_, rfl⟩
  have hR : 3 / 2 < R := by rw [hR_def]; linarith
  have hd : 0 < R - 3 / 2 := by linarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 30 * (1 + R) ^ 2 := ⟨_, rfl⟩
  have hA : 1 ≤ A := by rw [hA_def]; nlinarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc5 : 0 < 2 * (R + 3 / 2) / (R - 3 / 2) ^ 2 :=
    div_pos (by linarith) (pow_pos hd 2)
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ,
      C₁ = 2 * (R + 3 / 2) / (R - 3 / 2) ^ 2 * (Real.log A / Real.log 2 + 2) := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ := by
    rw [hC₁_def]
    have h1 : 0 ≤ Real.log A / Real.log 2 := div_nonneg hlogA hlog2.le
    exact mul_pos hc5 (by linarith)
  have h4pos : 0 < 4 / Real.log 2 := div_pos (by norm_num) hlog2
  refine ⟨C₁ + 4 / Real.log 2, by linarith, ?_⟩
  intro q _ χ hχ s hs hcase
  have hχ1 := primitive_ne_one χ hχ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hQ : 2 ≤ (q : ℝ) * (2 + |s.im|) := by nlinarith [abs_nonneg s.im]
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Real.log ((q : ℝ) * (2 + |s.im|)) := ⟨_, rfl⟩
  have hLg2 : Real.log 2 ≤ Lg := by
    rw [hLg]
    exact Real.log_le_log (by norm_num) hQ
  have hLg0 : 0 ≤ Lg := le_trans hlog2.le hLg2
  rw [← hLg]
  have hmain : ‖logDeriv (Lreg χ) s‖ ≤ C₁ * Lg := by
    have hcre : (s + ((3 / 2 : ℝ) : ℂ)).re = s.re + 3 / 2 := by simp
    have hcim : (s + ((3 / 2 : ℝ) : ℂ)).im = s.im := by simp
    have hballre : ∀ w ∈ Metric.ball (s + ((3 / 2 : ℝ) : ℂ)) R, 1 / 2 + η / 2 < w.re := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 : |(w - (s + ((3 / 2 : ℝ) : ℂ))).re| ≤ ‖w - (s + ((3 / 2 : ℝ) : ℂ))‖ :=
        Complex.abs_re_le_norm _
      rw [Complex.sub_re, hcre] at h1
      have h2 := neg_abs_le (w.re - (s.re + 3 / 2))
      rw [hR_def] at hw
      linarith
    have hsmem : s ∈ Metric.closedBall (s + ((3 / 2 : ℝ) : ℂ)) (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hland := AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_logDeriv_le_of_ne_zero
      (f := Lreg χ) (z₀ := s + ((3 / 2 : ℝ) : ℂ)) (z := s) (r := 3 / 2) (R := R)
      (M := A * ((q : ℝ) * (2 + |s.im|)) ^ 2) (by norm_num) hR
      (differentiable_Lreg χ hχ1).differentiableOn
      (fun w hw => Lreg_ne_zero hGRH χ hχ1 (by have h0 := hballre w hw; linarith))
      (fun w hw => by
        have h1 := hballre w hw
        have h2 := Lreg_ratio' χ hχ1 (z₀ := s + ((3 / 2 : ℝ) : ℂ)) (w := w) (R := R)
          (by rw [hcre]; linarith) (by linarith)
          (by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le)
        rw [hcim] at h2
        rw [hA_def]
        exact h2)
      hsmem
    refine hland.trans ?_
    have hlogM : Real.log (A * ((q : ℝ) * (2 + |s.im|)) ^ 2) = Real.log A + 2 * Lg := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, hLg]
      norm_num
    rw [hlogM, hC₁_def]
    have h4 : Real.log A ≤ Real.log A / Real.log 2 * Lg := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hLg2 hlogA
    calc 2 * (R + 3 / 2) / (R - 3 / 2) ^ 2 * (Real.log A + 2 * Lg)
        ≤ 2 * (R + 3 / 2) / (R - 3 / 2) ^ 2 * ((Real.log A / Real.log 2 + 2) * Lg) :=
          mul_le_mul_of_nonneg_left (by linarith) hc5.le
      _ = 2 * (R + 3 / 2) / (R - 3 / 2) ^ 2 * (Real.log A / Real.log 2 + 2) * Lg := by ring
  have h7 : 0 ≤ 4 / Real.log 2 * Lg := mul_nonneg h4pos.le hLg0
  by_cases hq : q = 1
  · subst hq
    have hs1 : (1 : ℝ) / 4 ≤ ‖s - 1‖ := by
      rcases hcase with h | h
      · exact absurd h (lt_irrefl 1)
      · exact h
    have hsne : s ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hs1
      linarith
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hsne
    have hζ : riemannZeta s ≠ 0 := zeta_ne_zero_right_of_GRH hGRH (by linarith)
    rw [Lreg_of_eq χ rfl] at hmain
    have hLD : LD χ s = logDeriv Z1 s - 1 / (s - 1) := by
      unfold LD
      rw [DirichletCharacter.LFunction_modOne_eq, logDeriv_apply, Z1_of_ne_one hsne,
        deriv_Z1 hsne, eq_sub_iff_add_eq, div_add_div _ _ hζ hs1',
        div_eq_div_iff (mul_ne_zero hζ hs1') (mul_ne_zero hs1' hζ)]
      ring
    rw [hLD]
    have h6 : ‖(1 : ℂ) / (s - 1)‖ ≤ 4 := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
      linarith
    have h8 : 4 ≤ 4 / Real.log 2 * Lg := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    calc ‖logDeriv Z1 s - 1 / (s - 1)‖ ≤ ‖logDeriv Z1 s‖ + ‖(1 : ℂ) / (s - 1)‖ := norm_sub_le _ _
      _ ≤ C₁ * Lg + 4 / Real.log 2 * Lg := by linarith
      _ = (C₁ + 4 / Real.log 2) * Lg := by ring
  · rw [Lreg_of_ne χ hq] at hmain
    have hLD : LD χ s = logDeriv (DirichletCharacter.LFunction χ) s := by
      unfold LD
      rw [logDeriv_apply]
    rw [hLD]
    calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ C₁ * Lg := hmain
      _ ≤ C₁ * Lg + 4 / Real.log 2 * Lg := by linarith
      _ = (C₁ + 4 / Real.log 2) * Lg := by ring

/-- Under GRH, `1/L(s,χ) ≪_{η,ε} (q(2+|t|))^ε` for primitive `χ` and `Re s ≥ 1/2 + η`; this is the
bound quoted before (3.26) from [IK04, Ch. 5]. The exponent must be an arbitrary `ε` (a fixed power
depending on `η` would destroy the interpolation). Proof: Borel-Caratheodory for `log L` on discs
of centre `2 + it`, then Hadamard three circles (from the three lines theorem through `exp`)
between `Re = 1 + δ` and `Re = 1/2 + η/2`, giving `|log L| ≤ C (log q(2+|t|))^α` with `α < 1`. -/
theorem inv_LFunction_bound (hGRH : GRH) :
    ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ s : ℂ, 1 / 2 + η ≤ s.re →
          ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ C * ((q : ℝ) * (2 + |s.im|)) ^ ε := by
  intro η hη ε hε
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 30 * (1 + (3 + 3 * η / 4)) ^ 2 := ⟨_, rfl⟩
  have hA15 : 15 ≤ A := by rw [hA_def]; nlinarith
  have hA : 1 ≤ A := by linarith
  obtain ⟨K, hK, hKb⟩ := inv_bound_abstract η ε A hη hε hA
  have hz0 : 0 ≤ ‖(riemannZeta 1)⁻¹‖ := norm_nonneg _
  refine ⟨12 * K + ‖(riemannZeta 1)⁻¹‖, by linarith, ?_⟩
  intro q _ χ hχ s hs
  have hχ1 : q ≠ 1 → χ ≠ 1 := primitive_ne_one χ hχ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hQ : 2 ≤ (q : ℝ) * (2 + |s.im|) := by nlinarith [abs_nonneg s.im]
  have hcre : (s + 3).re = s.re + 3 := by simp
  have hcim : (s + 3).im = s.im := by simp
  have hc2 : 2 ≤ (s + 3).re := by rw [hcre]; linarith
  have hballre : ∀ (w : ℂ) (ρ : ℝ), w ∈ Metric.ball (s + 3) ρ → s.re + 3 - ρ < w.re := by
    intro w ρ hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : |(w - (s + 3)).re| ≤ ‖w - (s + 3)‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, hcre] at h1
    have h2 := neg_abs_le (w.re - (s.re + 3))
    linarith
  have hmain := hKb (Lreg χ) s ((q : ℝ) * (2 + |s.im|)) hQ
    (differentiable_Lreg χ hχ1).differentiableOn
    (fun w hw => Lreg_ne_zero hGRH χ hχ1 (by have h0 := hballre w _ hw; linarith))
    (fun w hw => by
      have h1 := hballre w _ hw
      have h2 := Lreg_ratio_far χ (z₀ := s + 3) (w := w) hc2 (by linarith)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith)
    (fun w hw => by
      have h1 := hballre w _ hw
      have h2 := Lreg_ratio' χ hχ1 (z₀ := s + 3) (w := w) (R := 3 + 3 * η / 4) hc2 (by linarith)
        (by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le)
      rw [hcim] at h2
      rw [hA_def]
      exact h2)
  obtain ⟨Qe, hQe⟩ : ∃ Qe : ℝ, Qe = ((q : ℝ) * (2 + |s.im|)) ^ ε := ⟨_, rfl⟩
  have hQe1 : 1 ≤ Qe := by
    rw [hQe]
    exact Real.one_le_rpow (by linarith) hε.le
  rw [← hQe] at hmain ⊢
  have hKQ : 0 ≤ K * Qe := by positivity
  by_cases hq : q = 1
  · subst hq
    rw [Lreg_of_eq χ rfl] at hmain
    rw [DirichletCharacter.LFunction_modOne_eq]
    by_cases hs1 : s = 1
    · rw [hs1]
      exact (show ‖(riemannZeta 1)⁻¹‖ ≤ 12 * K + ‖(riemannZeta 1)⁻¹‖ by linarith).trans
        (le_mul_of_one_le_right (by linarith) hQe1)
    · obtain ⟨h1, h2⟩ := Z1_lower hc2
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hζ : riemannZeta s ≠ 0 := zeta_ne_zero_right_of_GRH hGRH (by linarith)
      have hZc : Z1 (s + 3) ≠ 0 := norm_pos_iff.mp (by linarith)
      have heq : (riemannZeta s)⁻¹ = (s - 1) * (Z1 (s + 3) / Z1 s) / Z1 (s + 3) := by
        rw [Z1_of_ne_one hs1]
        field_simp
      rw [heq, norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hZc)]
      have h3 : ‖s - 1‖ ≤ 4 * ‖s + 3 - 1‖ := by
        have h0 := norm_sub_le (s + 3 - 1) 3
        have e : s + 3 - 1 - 3 = s - 1 := by ring
        rw [e] at h0
        have h3' : ‖(3 : ℂ)‖ = 3 := by simp
        linarith
      have h4 : ‖s - 1‖ * ‖Z1 (s + 3) / Z1 s‖ ≤ (4 * ‖s + 3 - 1‖) * (K * Qe) :=
        mul_le_mul h3 hmain (norm_nonneg _) (by positivity)
      have h5 : 12 * (K * Qe) * (‖s + 3 - 1‖ / 3) ≤ 12 * (K * Qe) * ‖Z1 (s + 3)‖ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h6 : 0 ≤ ‖(riemannZeta 1)⁻¹‖ * Qe * ‖Z1 (s + 3)‖ := by positivity
      nlinarith
  · rw [Lreg_of_ne χ hq] at hmain
    have h2 := LFunction_norm_ge χ hc2
    have hLc : DirichletCharacter.LFunction χ (s + 3) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hLs : DirichletCharacter.LFunction χ s ≠ 0 := by
      have h0 := Lreg_ne_zero hGRH χ hχ1 (w := s) (by linarith)
      rwa [Lreg_of_ne χ hq] at h0
    have heq : (DirichletCharacter.LFunction χ s)⁻¹ =
        (DirichletCharacter.LFunction χ (s + 3) / DirichletCharacter.LFunction χ s) /
          DirichletCharacter.LFunction χ (s + 3) := by
      field_simp
    rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hLc)]
    have h5 : 12 * (K * Qe) * (1 / 3) ≤
        12 * (K * Qe) * ‖DirichletCharacter.LFunction χ (s + 3)‖ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : 0 ≤ ‖(riemannZeta 1)⁻¹‖ * Qe * ‖DirichletCharacter.LFunction χ (s + 3)‖ := by
      positivity
    nlinarith

end GouB2
