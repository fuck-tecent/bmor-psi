import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.GRHBoundsAux1
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsComplexAnalysisBorelCaratheodory

/-!
Helper file 2 for GRHBounds: the entire function `Lreg` attached to a primitive character, its
size, a one-point three-circles lemma and the abstract inverse bound (Borel-Caratheodory twice,
three circles, then `u^θ ≤ ε u + K`).
-/

namespace GouB2

open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable section

/-! ### Size of `L` and of `Z1` in terms of the imaginary part -/

theorem LFunction_upper_im {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {w : ℂ}
    (hw : 1 / 4 ≤ w.re) : ‖DirichletCharacter.LFunction χ w‖ ≤ 8 * (q : ℝ) * (2 + |w.im|) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  rcases le_total w.re 2 with h | h
  · refine (LFunction_poly_bound_aux χ hχ hw).trans ?_
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    have h2 : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, h⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · refine (LFunction_norm_le_two χ h).trans ?_
    have h3 : 0 ≤ (q : ℝ) * |w.im| := by positivity
    nlinarith

theorem Z1_upper {w : ℂ} (hw : 1 / 4 ≤ w.re) :
    ‖Z1 w‖ ≤ 2 * ‖w - 1‖ + 5 * (2 + |w.im|) ^ 2 := by
  rcases le_total w.re 2 with h | h
  · have hw0 : 0 < w.re := by linarith
    have hJ : ‖tailJ fracN w‖ ≤ 4 := by
      refine (tailJ_norm_le norm_fracN_le hw0).trans ?_
      rw [div_le_iff₀ hw0]
      linarith
    have h1 : ‖w‖ ≤ 2 + |w.im| := by
      have h0 := Complex.norm_le_abs_re_add_abs_im w
      have h2 : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith, h⟩
      linarith
    have h3 : ‖w - 1‖ ≤ 1 + |w.im| := by
      have h0 := Complex.norm_le_abs_re_add_abs_im (w - 1)
      have h2 : |(w - 1).re| ≤ 1 := by
        rw [Complex.sub_re, Complex.one_re]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h4 : (w - 1).im = w.im := by simp
      rw [h4] at h0
      linarith
    rw [Z1_eq_tail hw0]
    have h5 : ‖w - w * (w - 1) * tailJ fracN w‖ ≤ ‖w‖ + ‖w‖ * ‖w - 1‖ * ‖tailJ fracN w‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
    have h6 : ‖w‖ * ‖w - 1‖ * ‖tailJ fracN w‖ ≤ (2 + |w.im|) * (1 + |w.im|) * 4 :=
      mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) hJ (norm_nonneg _)
        (by positivity)
    nlinarith [abs_nonneg w.im, norm_nonneg (w - 1), sq_nonneg |w.im|]
  · have hw1 : w ≠ 1 := by
      intro h'
      rw [h', Complex.one_re] at h
      norm_num at h
    rw [Z1_of_ne_one hw1, norm_mul]
    have h0 := zeta_norm_le_two h
    nlinarith [mul_le_mul_of_nonneg_left h0 (norm_nonneg (w - 1)), sq_nonneg (2 + |w.im|)]

theorem Z1_lower {z : ℂ} (hz : 2 ≤ z.re) : 1 ≤ ‖z - 1‖ ∧ ‖z - 1‖ / 3 ≤ ‖Z1 z‖ := by
  have h1 : 1 ≤ ‖z - 1‖ := by
    have h0 := Complex.re_le_norm (z - 1)
    rw [Complex.sub_re, Complex.one_re] at h0
    linarith
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h1
    linarith
  refine ⟨h1, ?_⟩
  rw [Z1_of_ne_one hz1, norm_mul]
  have h0 := zeta_norm_ge hz
  nlinarith [norm_nonneg (z - 1)]

theorem deriv_Z1 {s : ℂ} (hs : s ≠ 1) :
    deriv Z1 s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  have h := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at h
  exact h

/-! ### The regularised L-function -/

/-- `L(s,χ)` for `q ≠ 1`, and `(s-1) ζ(s)` for `q = 1`. Entire for primitive `χ`. -/
def Lreg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if q = 1 then Z1 else DirichletCharacter.LFunction χ

theorem Lreg_of_ne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q ≠ 1) :
    Lreg χ = DirichletCharacter.LFunction χ := by
  simp [Lreg, hq]

theorem Lreg_of_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q = 1) :
    Lreg χ = Z1 := by
  simp [Lreg, hq]

theorem primitive_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    q ≠ 1 → χ ≠ 1 := by
  intro hq h
  rw [h, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  exact hq hχ.symm

theorem differentiable_Lreg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : q ≠ 1 → χ ≠ 1) : Differentiable ℂ (Lreg χ) := by
  by_cases hq : q = 1
  · rw [Lreg_of_eq χ hq]
    exact differentiable_Z1
  · rw [Lreg_of_ne χ hq]
    exact DirichletCharacter.differentiable_LFunction (hχ hq)

theorem zeta_ne_zero_right_of_GRH (hGRH : GRH) {w : ℂ} (hw : 1 / 2 < w.re) : riemannZeta w ≠ 0 := by
  rcases le_or_gt 1 w.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · intro h0
    have h1 := hGRH 1 (1 : DirichletCharacter ℂ 1) w (by linarith) h
      (by rw [DirichletCharacter.LFunction_modOne_eq]; exact h0)
    linarith

theorem Lreg_ne_zero (hGRH : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : q ≠ 1 → χ ≠ 1) {w : ℂ} (hw : 1 / 2 < w.re) : Lreg χ w ≠ 0 := by
  by_cases hq : q = 1
  · rw [Lreg_of_eq χ hq]
    by_cases hw1 : w = 1
    · rw [hw1]
      exact Z1_one_ne_zero
    · rw [Z1_of_ne_one hw1]
      exact mul_ne_zero (sub_ne_zero.mpr hw1) (zeta_ne_zero_right_of_GRH hGRH hw)
  · rw [Lreg_of_ne χ hq]
    rcases le_or_gt 1 w.re with h | h
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl (hχ hq)) h
    · intro h0
      have h1 := hGRH q χ w (by linarith) h h0
      linarith

theorem Lreg_ratio_far {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z₀ w : ℂ}
    (hz : 2 ≤ z₀.re) (hw : 2 ≤ w.re) : ‖Lreg χ w / Lreg χ z₀‖ ≤ 6 * (1 + ‖w - z₀‖) := by
  rw [norm_div]
  by_cases hq : q = 1
  · rw [Lreg_of_eq χ hq]
    obtain ⟨h1, h2⟩ := Z1_lower hz
    obtain ⟨h3, _⟩ := Z1_lower hw
    have hw1 : w ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at h3
      linarith
    have h4 : ‖Z1 w‖ ≤ 2 * ‖w - 1‖ := by
      rw [Z1_of_ne_one hw1, norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left (zeta_norm_le_two hw) (norm_nonneg (w - 1))]
    have h5 : ‖w - 1‖ ≤ ‖w - z₀‖ + ‖z₀ - 1‖ := by
      have h0 := norm_add_le (w - z₀) (z₀ - 1)
      rwa [sub_add_sub_cancel] at h0
    have hpos : 0 < ‖Z1 z₀‖ := lt_of_lt_of_le (by positivity) h2
    rw [div_le_iff₀ hpos]
    have h6 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ 6 * (1 + ‖w - z₀‖) by positivity)
    have h7 := mul_nonneg (norm_nonneg (w - z₀)) (sub_nonneg.mpr h1)
    nlinarith
  · rw [Lreg_of_ne χ hq]
    have h1 := LFunction_norm_le_two χ hw
    have h2 := LFunction_norm_ge χ hz
    have hpos : 0 < ‖DirichletCharacter.LFunction χ z₀‖ := by linarith
    rw [div_le_iff₀ hpos]
    have h6 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ 6 * (1 + ‖w - z₀‖) by positivity)
    nlinarith [norm_nonneg (w - z₀)]

theorem Lreg_ratio {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : q ≠ 1 → χ ≠ 1)
    {z₀ w : ℂ} (hz : 2 ≤ z₀.re) (hw : 1 / 4 ≤ w.re) :
    ‖Lreg χ w / Lreg χ z₀‖ ≤ 6 * (1 + ‖w - z₀‖) + 24 * (q : ℝ) * (2 + |w.im|) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hnn : (0 : ℝ) ≤ 6 * (1 + ‖w - z₀‖) + 24 * (q : ℝ) * (2 + |w.im|) ^ 2 := by positivity
  rw [norm_div]
  by_cases hq : q = 1
  · rw [Lreg_of_eq χ hq]
    obtain ⟨h1, h2⟩ := Z1_lower hz
    have h3 := Z1_upper hw
    have h5 : ‖w - 1‖ ≤ ‖w - z₀‖ + ‖z₀ - 1‖ := by
      have h0 := norm_add_le (w - z₀) (z₀ - 1)
      rwa [sub_add_sub_cancel] at h0
    have hpos : 0 < ‖Z1 z₀‖ := lt_of_lt_of_le (by positivity) h2
    rw [div_le_iff₀ hpos]
    have h6 := mul_le_mul_of_nonneg_left h2 hnn
    have h7 := mul_nonneg (norm_nonneg (w - z₀)) (sub_nonneg.mpr h1)
    have h8 : 0 ≤ ((q : ℝ) - 1) * ((2 + |w.im|) ^ 2 * ‖z₀ - 1‖) :=
      mul_nonneg (sub_nonneg.mpr hq1) (by positivity)
    have h9 : 0 ≤ (2 + |w.im|) ^ 2 * (‖z₀ - 1‖ - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h1)
    nlinarith [sq_nonneg (2 + |w.im|)]
  · rw [Lreg_of_ne χ hq]
    have h1 := LFunction_upper_im χ (hχ hq) hw
    have h2 := LFunction_norm_ge χ hz
    have hpos : 0 < ‖DirichletCharacter.LFunction χ z₀‖ := by linarith
    rw [div_le_iff₀ hpos]
    have h6 := mul_le_mul_of_nonneg_left h2 hnn
    have h7 : 0 ≤ (q : ℝ) * ((2 + |w.im|) * (|w.im| + 1)) := by positivity
    nlinarith [norm_nonneg (w - z₀)]

theorem Lreg_ratio' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : q ≠ 1 → χ ≠ 1)
    {z₀ w : ℂ} {R : ℝ} (hz : 2 ≤ z₀.re) (hw : 1 / 4 ≤ w.re) (hR : ‖w - z₀‖ ≤ R) :
    ‖Lreg χ w / Lreg χ z₀‖ ≤ 30 * (1 + R) ^ 2 * ((q : ℝ) * (2 + |z₀.im|)) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have h0 := Lreg_ratio χ hχ hz hw
  have him : |w.im| ≤ |z₀.im| + R := by
    have h1 : |(w - z₀).im| ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at h1
    have h2 := abs_sub_abs_le_abs_sub w.im z₀.im
    linarith
  have hT : (2 : ℝ) ≤ 2 + |z₀.im| := by linarith [abs_nonneg z₀.im]
  have hqT : (1 : ℝ) ≤ (q : ℝ) * (2 + |z₀.im|) := by nlinarith
  have hsq1 : (1 : ℝ) ≤ ((q : ℝ) * (2 + |z₀.im|)) ^ 2 := one_le_pow₀ hqT
  have hX2 : 1 + R ≤ (1 + R) ^ 2 := by nlinarith
  have ha : 6 * (1 + ‖w - z₀‖) ≤ 6 * ((1 + R) ^ 2 * ((q : ℝ) * (2 + |z₀.im|)) ^ 2) := by
    have h1 : (1 + R) ^ 2 ≤ (1 + R) ^ 2 * ((q : ℝ) * (2 + |z₀.im|)) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq1
    linarith
  have hb : 24 * (q : ℝ) * (2 + |w.im|) ^ 2 ≤
      24 * ((1 + R) ^ 2 * ((q : ℝ) * (2 + |z₀.im|)) ^ 2) := by
    have h3 : 2 + |w.im| ≤ (1 + R) * (2 + |z₀.im|) := by
      nlinarith [mul_nonneg hR0 (abs_nonneg z₀.im)]
    have h4 : (2 + |w.im|) ^ 2 ≤ ((1 + R) * (2 + |z₀.im|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h6 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h5 : (q : ℝ) * (2 + |w.im|) ^ 2 ≤ (q : ℝ) ^ 2 * ((1 + R) * (2 + |z₀.im|)) ^ 2 :=
      mul_le_mul h6 h4 (by positivity) (by positivity)
    calc 24 * (q : ℝ) * (2 + |w.im|) ^ 2 = 24 * ((q : ℝ) * (2 + |w.im|) ^ 2) := by ring
      _ ≤ 24 * ((q : ℝ) ^ 2 * ((1 + R) * (2 + |z₀.im|)) ^ 2) := by linarith
      _ = 24 * ((1 + R) ^ 2 * ((q : ℝ) * (2 + |z₀.im|)) ^ 2) := by ring
  linarith

/-! ### Three circles at one point, and `u^θ ≤ ε u + K` -/

/-- Restated from the library file `Zeta/RiemannZetaRiemannHypothesis` (private there). -/
theorem rpow_le_eps_mul_add_const {θ ε C : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → C * u ^ θ ≤ ε * u + K := by
  let U : ℝ := (C / ε) ^ (1 / (1 - θ)) + 1
  have hU_nonneg : 0 ≤ U := by positivity
  let K : ℝ := C * U ^ θ
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K, hK_nonneg, fun u hu ↦ ?_⟩
  rcases le_total u U with hu_le | hu_ge
  · have hpow : u ^ θ ≤ U ^ θ := Real.rpow_le_rpow hu hu_le hθ0.le
    have h1 : C * u ^ θ ≤ K := mul_le_mul_of_nonneg_left hpow hC
    linarith [mul_nonneg hε.le hu]
  · have hU_pos : 0 < U := by positivity
    have hu_pos : 0 < u := lt_of_lt_of_le hU_pos hu_ge
    have h1_θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hC_div_le : C / ε ≤ u ^ (1 - θ) := by
      rcases eq_or_lt_of_le hC with rfl | _
      · simp only [zero_div]
        exact Real.rpow_nonneg hu _
      · have hle_u : (C / ε) ^ (1 / (1 - θ)) ≤ u := by linarith
        have hpow := Real.rpow_le_rpow (by positivity) hle_u h1_θ.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1_θ.ne', Real.rpow_one] at hpow
    have hCu : C ≤ ε * u ^ (1 - θ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp hC_div_le
    have hmul : C * u ^ θ ≤ (ε * u ^ (1 - θ)) * u ^ θ :=
      mul_le_mul_of_nonneg_right hCu (Real.rpow_nonneg hu θ)
    have hadd : u ^ (1 - θ) * u ^ θ = u := by
      rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
    rw [mul_assoc, hadd] at hmul
    linarith

/-- Hadamard three circles at a point of the middle circle, from the three lines theorem. -/
theorem three_circles_point {h : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R)
    (hh : DifferentiableOn ℂ h (Metric.ball c R))
    (hbd₁ : ∀ w ∈ Metric.sphere c r₁, ‖h w‖ ≤ M₁)
    (hbd₃ : ∀ w ∈ Metric.closedBall c r₃, ‖h w‖ ≤ M₃)
    {w : ℂ} (hw : ‖w - c‖ = r₂) :
    ‖h w‖ ≤ M₁ ^ (1 - (Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
      M₃ ^ ((Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hr₃ : 0 < r₃ := lt_trans hr₁ hr₁₃
  have hlu : Real.log r₁ < Real.log r₃ := Real.log_lt_log hr₁ hr₁₃
  have hnorm : ∀ z : ℂ, ‖c + Complex.exp z - c‖ = Real.exp z.re := by
    intro z
    rw [add_sub_cancel_left, Complex.norm_exp]
  have hexp_le : ∀ z : ℂ, z.re ≤ Real.log r₃ → Real.exp z.re ≤ r₃ := fun z hz =>
    (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log hr₃)
  have hfd : ∀ z : ℂ, z.re ≤ Real.log r₃ →
      DifferentiableAt ℂ (fun z => h (c + Complex.exp z)) z := by
    intro z hz
    have hmem : c + Complex.exp z ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm, hnorm]
      exact lt_of_le_of_lt (hexp_le z hz) hr₃R
    have h1 : DifferentiableAt ℂ h (c + Complex.exp z) :=
      hh.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => c + Complex.exp z) z :=
      (Complex.differentiable_exp z).const_add c
    exact DifferentiableAt.comp z h1 h2
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) ⊆
      {z : ℂ | z.re ≤ Real.log r₃} :=
    closure_minimal (fun z hz => le_of_lt hz.2) (isClosed_le Complex.continuous_re continuous_const)
  have hd : DiffContOnCl ℂ (fun z => h (c + Complex.exp z))
      (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) :=
    ⟨fun z hz => (hfd z (le_of_lt hz.2)).differentiableWithinAt,
      fun z hz => (hfd z (hcl hz)).continuousAt.continuousWithinAt⟩
  have hB : BddAbove ((norm ∘ fun z => h (c + Complex.exp z)) ''
      Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃)) := by
    refine ⟨M₃, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine hbd₃ _ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm]
    exact hexp_le z hz.2
  have ha : ∀ z ∈ Complex.re ⁻¹' ({Real.log r₁} : Set ℝ), ‖h (c + Complex.exp z)‖ ≤ M₁ := by
    intro z hz
    have hz' : z.re = Real.log r₁ := hz
    refine hbd₁ _ ?_
    rw [Metric.mem_sphere, dist_eq_norm, hnorm, hz', Real.exp_log hr₁]
  have hb : ∀ z ∈ Complex.re ⁻¹' ({Real.log r₃} : Set ℝ), ‖h (c + Complex.exp z)‖ ≤ M₃ := by
    intro z hz
    have hz' : z.re = Real.log r₃ := hz
    refine hbd₃ _ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm]
    exact hexp_le z hz'.le
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = (Real.log r₂ : ℂ) + ((w - c).arg : ℂ) * Complex.I := ⟨_, rfl⟩
  have hz₀re : z₀.re = Real.log r₂ := by
    rw [hz₀]
    simp
  have hz₀mem : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
    have h1 : Real.log r₁ ≤ z₀.re := by
      rw [hz₀re]
      exact Real.log_le_log hr₁ hr₁₂
    have h2 : z₀.re ≤ Real.log r₃ := by
      rw [hz₀re]
      exact Real.log_le_log hr₂ hr₂₃
    exact ⟨h1, h2⟩
  have hexp : c + Complex.exp z₀ = w := by
    rw [hz₀, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr₂, ← hw,
      Complex.norm_mul_exp_arg_mul_I]
    ring
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun z => h (c + Complex.exp z)) (z := z₀) (a := M₁) (b := M₃) hlu hz₀mem hd hB ha hb
  simp only [hexp, hz₀re] at key
  exact key

/-! ### The abstract inverse bound -/

set_option maxHeartbeats 1000000 in
/-- If `f` is holomorphic and zero-free on the ball of centre `s + 3` and radius `3 + 3η/4`,
bounded by `A |f(s+3)|` on the ball of radius `3/2` and by `A Q² |f(s+3)|` on the big ball, then
`|f(s+3)/f(s)| ≤ K Q^ε`, with `K` depending only on `η`, `ε`, `A`. -/
theorem inv_bound_abstract (η ε A : ℝ) (hη : 0 < η) (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℂ → ℂ) (s : ℂ) (Q : ℝ), 2 ≤ Q →
      DifferentiableOn ℂ f (Metric.ball (s + 3) (3 + 3 * η / 4)) →
      (∀ w ∈ Metric.ball (s + 3) (3 + 3 * η / 4), f w ≠ 0) →
      (∀ w ∈ Metric.ball (s + 3) (3 / 2), ‖f w / f (s + 3)‖ ≤ A) →
      (∀ w ∈ Metric.ball (s + 3) (3 + 3 * η / 4), ‖f w / f (s + 3)‖ ≤ A * Q ^ 2) →
      ‖f (s + 3) / f s‖ ≤ K * Q ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hA0 : 0 < A := by linarith
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ,
      θ = (Real.log 3 - Real.log 1) / (Real.log (3 + η / 2) - Real.log 1) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ_def, Real.log_one, sub_zero, sub_zero]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))
  have hθ1 : θ < 1 := by
    rw [hθ_def, Real.log_one, sub_zero, sub_zero, div_lt_one (Real.log_pos (by linarith))]
    exact Real.log_lt_log (by norm_num) (by linarith)
  obtain ⟨B₃, hB₃_def⟩ : ∃ B₃ : ℝ,
      B₃ = 2 * (3 + η / 2) / (3 + 3 * η / 4 - (3 + η / 2)) := ⟨_, rfl⟩
  have hB₃ : 0 < B₃ := by
    rw [hB₃_def]
    exact div_pos (by linarith) (by linarith)
  obtain ⟨M₁, hM₁_def⟩ : ∃ M₁ : ℝ, M₁ = 4 * Real.log A + 1 := ⟨_, rfl⟩
  have hM₁ : 0 < M₁ := by
    rw [hM₁_def]
    linarith
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = (B₃ * Real.log A + 1) / Real.log 2 + 2 * B₃ := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hD_def]
    have h1 : 0 < B₃ * Real.log A + 1 := by nlinarith [mul_nonneg hB₃.le hlogA]
    have h2 : 0 < (B₃ * Real.log A + 1) / Real.log 2 := div_pos h1 hlog2
    linarith
  have hC0 : 0 ≤ M₁ ^ (1 - θ) * D ^ θ :=
    mul_nonneg (Real.rpow_nonneg hM₁.le _) (Real.rpow_nonneg hD.le _)
  obtain ⟨K₀, _, hK₀b⟩ := rpow_le_eps_mul_add_const (C := M₁ ^ (1 - θ) * D ^ θ) hθ0 hθ1 hε hC0
  refine ⟨Real.exp K₀, Real.exp_pos _, ?_⟩
  intro f s Q hQ hf hne hsmall hbig
  have hRpos : (0 : ℝ) < 3 + 3 * η / 4 := by linarith
  obtain ⟨g, hg_diff, hg0, hg_exp, -⟩ := exists_holomorphic_log_on_ball hRpos hf hne
  have hQ0 : 0 < Q := by linarith
  have hu : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
  have hlogQ0 : 0 ≤ Real.log Q := le_trans hlog2.le hu
  have hAQ : 1 ≤ A * Q ^ 2 := by nlinarith
  have hre : ∀ (w : ℂ) (M : ℝ), 0 < M → w ∈ Metric.ball (s + 3) (3 + 3 * η / 4) →
      ‖f w / f (s + 3)‖ ≤ M → (g w).re ≤ Real.log M := by
    intro w M hM hw hb
    rw [Real.le_log_iff_exp_le hM, ← Complex.norm_exp, hg_exp w hw]
    exact hb
  have hsub : Metric.ball (s + 3) (3 / 2) ⊆ Metric.ball (s + 3) (3 + 3 * η / 4) :=
    Metric.ball_subset_ball (by linarith)
  have h1 : ∀ w ∈ Metric.sphere (s + 3) 1, ‖g w‖ ≤ M₁ := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (s + 3) 1 := Metric.sphere_subset_closedBall hw
    have hbc := borel_caratheodory_on_closedBall (f := g) (z₀ := s + 3) (z := w) (r := 1)
      (R := 3 / 2) (M := Real.log A) zero_le_one (by norm_num) hlogA (hg_diff.mono hsub)
      (fun v hv => hre v A hA0 (hsub hv) (hsmall v hv)) hw'
    rw [hg0, norm_zero, mul_zero, add_zero] at hbc
    have e : (2 : ℝ) * 1 / (3 / 2 - 1) = 4 := by norm_num
    rw [e] at hbc
    rw [hM₁_def]
    linarith
  have h3 : ∀ w ∈ Metric.closedBall (s + 3) (3 + η / 2), ‖g w‖ ≤ D * Real.log Q := by
    intro w hw
    have hbc := borel_caratheodory_on_closedBall (f := g) (z₀ := s + 3) (z := w)
      (r := 3 + η / 2) (R := 3 + 3 * η / 4) (M := Real.log (A * Q ^ 2))
      (by linarith) (by linarith) (Real.log_nonneg hAQ) hg_diff
      (fun v hv => hre v (A * Q ^ 2) (by linarith) hv (hbig v hv)) hw
    rw [hg0, norm_zero, mul_zero, add_zero, ← hB₃_def] at hbc
    refine hbc.trans ?_
    have hlogAQ : Real.log (A * Q ^ 2) = Real.log A + 2 * Real.log Q := by
      rw [Real.log_mul hA0.ne' (by positivity), Real.log_pow]
      norm_num
    rw [hlogAQ, hD_def]
    have h4 : B₃ * Real.log A + 1 ≤ (B₃ * Real.log A + 1) / Real.log 2 * Real.log Q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hu (by nlinarith [mul_nonneg hB₃.le hlogA])
    nlinarith
  have hsdist : ‖s - (s + 3)‖ = 3 := by simp
  have htc := three_circles_point (h := g) (c := s + 3) (r₁ := 1) (r₂ := 3) (r₃ := 3 + η / 2)
    (R := 3 + 3 * η / 4) (M₁ := M₁) (M₃ := D * Real.log Q) one_pos (by norm_num) (by linarith)
    (by linarith) (by linarith) hg_diff h1 h3 hsdist
  rw [← hθ_def] at htc
  have hgs : ‖g s‖ ≤ ε * Real.log Q + K₀ := by
    refine htc.trans ?_
    rw [Real.mul_rpow hD.le hlogQ0, ← mul_assoc]
    exact hK₀b (Real.log Q) hlogQ0
  have hs_mem : s ∈ Metric.ball (s + 3) (3 + 3 * η / 4) := by
    rw [Metric.mem_ball, dist_eq_norm, hsdist]
    linarith
  have hexp := hg_exp s hs_mem
  have hinv : f (s + 3) / f s = Complex.exp (-(g s)) := by
    rw [Complex.exp_neg, hexp, inv_div]
  rw [hinv, Complex.norm_exp]
  have h5 : (-(g s)).re ≤ ε * Real.log Q + K₀ := by
    rw [Complex.neg_re]
    have h6 := Complex.abs_re_le_norm (g s)
    have h7 := neg_abs_le (g s).re
    linarith
  calc Real.exp (-(g s)).re ≤ Real.exp (ε * Real.log Q + K₀) := Real.exp_le_exp.mpr h5
    _ = Real.exp K₀ * Q ^ ε := by
      rw [Real.exp_add, Real.rpow_def_of_pos hQ0, mul_comm (Real.exp _) (Real.exp K₀),
        mul_comm ε]

end

end GouB2
