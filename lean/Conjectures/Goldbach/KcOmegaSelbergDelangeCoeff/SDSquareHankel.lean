import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDZetaPow
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDHankelGamma

/-!
# Rectangle Cauchy Shift and Square Hankel Formula

Proves:
1. `five_rect_identity`: exact 5-rectangle keyhole decomposition of a holomorphic function
   on `{σ₁ < s.re} ∩ {s - 1 ∈ Complex.slitPlane}` using `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.
2. `tendsto_log_neg_add_mul_I` & `tendsto_log_neg_sub_mul_I`: branch-cut boundary values
   of `Complex.log (-u ± i δ)` as `δ → 0⁺` for `u > 0`.
3. `tendsto_integral_Ioc_left_zero` & `tendsto_integral_Ico_right_zero`: elementary
   convergence of truncated integrals `∫_{δ}^{R} g → ∫_0^R g` and `∫_{-R}^{-δ} g → ∫_{-R}^0 g`.
4. `squareHankelRecipGamma_eq_inv_Gamma`:
   `(hankelCut 1 ξ + squareHankelBox 1 ξ) / (2 * π * I) = (Complex.Gamma ξ)⁻¹` for all `ξ : ℂ`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-- Counter-clockwise boundary integral of `f` around the rectangle `[a, b] × [c, d]`. -/
def rectBdy (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
  (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
  Complex.I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I))

/-- Cauchy's theorem on a closed rectangle inside a domain of holomorphy. -/
lemma rectBdy_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Set.Icc a b ×ℂ Set.Icc c d ⊆ U) :
    rectBdy f a b c d = 0 := by
  have hdiff : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]
    exact hf.mono hsub
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ)
    (by simpa using hdiff)
  have heq : rectBdy f a b c d =
      ((∫ x in a..b, f (x + c * Complex.I)) - (∫ x in a..b, f (x + d * Complex.I)) +
        Complex.I • (∫ y in c..d, f (b + y * Complex.I))) -
        Complex.I • (∫ y in c..d, f (a + y * Complex.I)) := by
    unfold rectBdy
    simp only [smul_eq_mul]
  rw [heq]
  simpa using h

private lemma intervalIntegrable_horiz {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    {a b y : ℝ} (hab : a ≤ b) (hsub : ∀ x ∈ Set.Icc a b, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ U) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hf.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hsub
  exact hcont.intervalIntegrable

private lemma intervalIntegrable_vert {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    {x c d : ℝ} (hcd : c ≤ d) (hsub : ∀ y ∈ Set.Icc c d, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ U) :
    IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume c d := by
  have hcont : ContinuousOn (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc c d) := by
    rw [Set.uIcc_of_le hcd]
    exact hf.continuousOn.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hsub
  exact hcont.intervalIntegrable

/-- Exact 5-rectangle keyhole decomposition around `s = 1` for any holomorphic function
on `{σ₁ < s.re} ∩ {s - 1 ∈ Complex.slitPlane}`. -/
theorem five_rect_identity {f : ℂ → ℂ} {σ₁ σL σR r δ T : ℝ}
    (hσ₁ : σ₁ < σL) (hσL : σL < 1 - r) (hδ0 : 0 < δ) (hδr : δ < r)
    (hσR : 1 + r < σR) (hT : r < T)
    (hf : DifferentiableOn ℂ f ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane})) :
    Complex.I * (∫ y in (-T)..T, f ((σR : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I * (∫ y in δ..T, f ((σL : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-T)..(-δ), f ((σL : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ x in σL..σR, f ((x : ℂ) + (T : ℂ) * Complex.I)) -
      (∫ x in σL..σR, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
      (∫ x in σL..(1 - r), (f ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) - f ((x : ℂ) + (δ : ℂ) * Complex.I))) +
      (∫ x in (1 - r)..(1 + r), f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-r)..r, f (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (1 - r)..(1 + r), f ((x : ℂ) + (r : ℂ) * Complex.I)) -
      Complex.I * (∫ y in δ..r, f (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-r)..(-δ), f (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  have hr_pos : 0 < r := hδ0.trans hδr
  have hR1 : rectBdy f σL σR r T = 0 :=
    rectBdy_eq_zero hf (by linarith) (by linarith) fun z hz => by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, him⟩
      exact ⟨by change σ₁ < z.re; linarith [hre.1], Or.inr (by simp; linarith [him.1])⟩
  have hR2 : rectBdy f σL σR (-T) (-r) = 0 :=
    rectBdy_eq_zero hf (by linarith) (by linarith) fun z hz => by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, him⟩
      exact ⟨by change σ₁ < z.re; linarith [hre.1], Or.inr (by simp; linarith [him.2])⟩
  have hR3 : rectBdy f (1 + r) σR (-r) r = 0 :=
    rectBdy_eq_zero hf (by linarith) (by linarith) fun z hz => by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
      exact ⟨by change σ₁ < z.re; linarith [hre.1], Or.inl (by simp; linarith [hre.1])⟩
  have hR4 : rectBdy f σL (1 - r) δ r = 0 :=
    rectBdy_eq_zero hf (by linarith) (by linarith) fun z hz => by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, him⟩
      exact ⟨by change σ₁ < z.re; linarith [hre.1], Or.inr (by simp; linarith [him.1])⟩
  have hR5 : rectBdy f σL (1 - r) (-r) (-δ) = 0 :=
    rectBdy_eq_zero hf (by linarith) (by linarith) fun z hz => by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, him⟩
      exact ⟨by change σ₁ < z.re; linarith [hre.1], Or.inr (by simp; linarith [him.2])⟩
  have hsplit_R : (∫ y in (-T)..T, f ((σR : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (-T)..(-r), f ((σR : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in (-r)..r, f ((σR : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in r..T, f ((σR : ℂ) + (y : ℂ) * Complex.I)) := by
    have hi1 := intervalIntegrable_vert hf (x := σR) (c := -T) (d := -r) (by linarith) fun y _ =>
      ⟨by simp; linarith, Or.inl (by simp; linarith)⟩
    have hi2 := intervalIntegrable_vert hf (x := σR) (c := -r) (d := r) (by linarith) fun y _ =>
      ⟨by simp; linarith, Or.inl (by simp; linarith)⟩
    have hi3 := intervalIntegrable_vert hf (x := σR) (c := r) (d := T) (by linarith) fun y _ =>
      ⟨by simp; linarith, Or.inl (by simp; linarith)⟩
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    rw [← h123, ← h12]
  have hsplit_Lpos : (∫ y in δ..T, f ((σL : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in δ..r, f ((σL : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in r..T, f ((σL : ℂ) + (y : ℂ) * Complex.I)) := by
    have hi1 := intervalIntegrable_vert hf (x := σL) (c := δ) (d := r) (by linarith) fun y hy =>
      ⟨by simp; linarith, Or.inr (by simp; linarith [hy.1])⟩
    have hi2 := intervalIntegrable_vert hf (x := σL) (c := r) (d := T) (by linarith) fun y hy =>
      ⟨by simp; linarith, Or.inr (by simp; linarith [hy.1])⟩
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsplit_Lneg : (∫ y in (-T)..(-δ), f ((σL : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (-T)..(-r), f ((σL : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in (-r)..(-δ), f ((σL : ℂ) + (y : ℂ) * Complex.I)) := by
    have hi1 := intervalIntegrable_vert hf (x := σL) (c := -T) (d := -r) (by linarith) fun y hy =>
      ⟨by simp; linarith, Or.inr (by simp; linarith [hy.2])⟩
    have hi2 := intervalIntegrable_vert hf (x := σL) (c := -r) (d := -δ) (by linarith) fun y hy =>
      ⟨by simp; linarith, Or.inr (by simp; linarith [hy.2])⟩
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsplit_top : (∫ x in σL..σR, f ((x : ℂ) + (r : ℂ) * Complex.I)) =
      (∫ x in σL..(1 - r), f ((x : ℂ) + (r : ℂ) * Complex.I)) +
      (∫ x in (1 - r)..(1 + r), f ((x : ℂ) + (r : ℂ) * Complex.I)) +
      (∫ x in (1 + r)..σR, f ((x : ℂ) + (r : ℂ) * Complex.I)) := by
    have hi1 := intervalIntegrable_horiz hf (a := σL) (b := 1 - r) (y := r) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have hi2 := intervalIntegrable_horiz hf (a := 1 - r) (b := 1 + r) (y := r) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have hi3 := intervalIntegrable_horiz hf (a := 1 + r) (b := σR) (y := r) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    rw [← h123, ← h12]
  have hsplit_bot : (∫ x in σL..σR, f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) =
      (∫ x in σL..(1 - r), f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
      (∫ x in (1 - r)..(1 + r), f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
      (∫ x in (1 + r)..σR, f ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) := by
    have hi1 := intervalIntegrable_horiz hf (a := σL) (b := 1 - r) (y := -r) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have hi2 := intervalIntegrable_horiz hf (a := 1 - r) (b := 1 + r) (y := -r) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have hi3 := intervalIntegrable_horiz hf (a := 1 + r) (b := σR) (y := -r) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    rw [← h123, ← h12]
  have hsplit_cut : (∫ x in σL..(1 - r), (f ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) -
      f ((x : ℂ) + (δ : ℂ) * Complex.I))) =
      (∫ x in σL..(1 - r), f ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) -
      (∫ x in σL..(1 - r), f ((x : ℂ) + (δ : ℂ) * Complex.I)) := by
    have hi1 := intervalIntegrable_horiz hf (a := σL) (b := 1 - r) (y := -δ) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    have hi2 := intervalIntegrable_horiz hf (a := σL) (b := 1 - r) (y := δ) (by linarith) fun x hx =>
      ⟨by simp; linarith [hx.1], Or.inr (by simp; linarith)⟩
    exact intervalIntegral.integral_sub hi1 hi2
  unfold rectBdy at hR1 hR2 hR3 hR4 hR5
  rw [hsplit_R, hsplit_Lpos, hsplit_Lneg, hsplit_cut]
  rw [hsplit_top] at hR1
  rw [hsplit_bot] at hR2
  linear_combination hR1 + hR2 + hR3 + hR4 + hR5

/-! ### Part 2: Elementary Endpoint-Limit Helpers and Branch-Cut Values of `Complex.log` -/

/-- If `g` is continuous and uniformly bounded by `M₀` on `(0, R]`, then
`∫ y in δ_n..R, g y → ∫ y in 0..R, g y` whenever `0 < δ_n → 0`. -/
lemma tendsto_integral_Ioc_left_zero {g : ℝ → ℂ} {R M₀ : ℝ} (hR : 0 < R) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn g (Set.Ioc 0 R)) (hbd : ∀ y ∈ Set.Ioc 0 R, ‖g y‖ ≤ M₀)
    {δSeq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δSeq n) (hδ_lim : Filter.Tendsto δSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => ∫ y in (δSeq n)..R, g y) Filter.atTop (nhds (∫ y in (0 : ℝ)..R, g y)) := by
  have hint_full : IntegrableOn g (Set.Ioc 0 R) := by
    refine (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hbd y hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, δSeq n < R := hδ_lim.eventually (Iio_mem_nhds hR)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, δSeq n < ε / (M₀ + 1) :=
    hδ_lim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hev1, hev2] with n hnR hnε
  rw [dist_eq_norm]
  have hi1 : IntervalIntegrable g volume 0 (δSeq n) :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le (hδ_pos n).le |>.mpr
      (hint_full.mono_set (Set.Ioc_subset_Ioc_right hnR.le))
  have hi2 : IntervalIntegrable g volume (δSeq n) R :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hnR.le |>.mpr
      (hint_full.mono_set (Set.Ioc_subset_Ioc_left (hδ_pos n).le))
  have hsub : (∫ y in (δSeq n)..R, g y) - (∫ y in (0 : ℝ)..R, g y) = -(∫ y in (0 : ℝ)..(δSeq n), g y) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linear_combination hadd
  rw [hsub, norm_neg]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := 0) (b := δSeq n) (C := M₀)
    fun y hy => by
      rw [Set.uIoc_of_le (hδ_pos n).le] at hy
      exact hbd y ⟨hy.1, hy.2.trans hnR.le⟩
  rw [sub_zero, abs_of_pos (hδ_pos n)] at hle
  have hM1 : 0 < M₀ + 1 := by linarith
  calc ‖∫ y in (0 : ℝ)..(δSeq n), g y‖ ≤ M₀ * δSeq n := hle
    _ ≤ (M₀ + 1) * δSeq n := by nlinarith [hδ_pos n]
    _ < (M₀ + 1) * (ε / (M₀ + 1)) := mul_lt_mul_of_pos_left hnε hM1
    _ = ε := mul_div_cancel₀ ε hM1.ne'

/-- Symmetric version on `[-R, 0)`: `∫ y in (-R)..(-δ_n), g y → ∫ y in (-R)..0, g y`. -/
lemma tendsto_integral_Ico_right_zero {g : ℝ → ℂ} {R M₀ : ℝ} (hR : 0 < R) (hM₀ : 0 ≤ M₀)
    (hcont : ContinuousOn g (Set.Ico (-R) 0)) (hbd : ∀ y ∈ Set.Ico (-R) 0, ‖g y‖ ≤ M₀)
    {δSeq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δSeq n) (hδ_lim : Filter.Tendsto δSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => ∫ y in (-R)..(-δSeq n), g y) Filter.atTop
      (nhds (∫ y in (-R)..(0 : ℝ), g y)) := by
  have hcont' : ContinuousOn (fun u : ℝ => g (-u)) (Set.Ioc 0 R) :=
    hcont.comp continuous_neg.continuousOn fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hbd' : ∀ u ∈ Set.Ioc 0 R, ‖g (-u)‖ ≤ M₀ := fun u hu => hbd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hlim := tendsto_integral_Ioc_left_zero hR hM₀ hcont' hbd' hδ_pos hδ_lim
  have heq_lim : (∫ u in (0 : ℝ)..R, g (-u)) = ∫ y in (-R)..(0 : ℝ), g y := by
    simp [intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := R)]
  rw [heq_lim] at hlim
  refine hlim.congr fun n => ?_
  simp [intervalIntegral.integral_comp_neg (f := g) (a := δSeq n) (b := R)]

lemma log_eq_log_norm_add_arg (z : ℂ) :
    Complex.log z = (Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]

/-- For `u > 0`, as `δ → 0⁺`, `Complex.log (-u + δ * I) → Real.log u + π * I`. -/
lemma tendsto_log_neg_add_mul_I {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto (fun δ : ℝ => Complex.log (-(u : ℂ) + (δ : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (nhds ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
  have hnorm_raw : Filter.Tendsto (fun δ : ℝ => ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖) (𝓝[>] (0 : ℝ)) (nhds u) := by
    have hc : Continuous (fun δ : ℝ => ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖) :=
      continuous_norm.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have h0 : ‖-(u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ = u := by simp [abs_of_pos hu]
    have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hnorm_lim : Filter.Tendsto (fun δ : ℝ => Real.log ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖)
      (𝓝[>] (0 : ℝ)) (nhds (Real.log u)) :=
    (Real.continuousAt_log hu.ne').tendsto.comp hnorm_raw
  have harg_lim : Filter.Tendsto (fun δ : ℝ => Complex.arg (-(u : ℂ) + (δ : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (nhds Real.pi) := by
    have harg_eq : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        Complex.arg (-(u : ℂ) + (δ : ℂ) * Complex.I) =
          Real.arcsin ((-δ) / ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖) + Real.pi := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ_pos : 0 < δ := Set.mem_Ioi.mp hδ
      rw [Complex.arg]
      have hre : ¬ (0 : ℝ) ≤ (-(u : ℂ) + (δ : ℂ) * Complex.I).re := by simp; linarith
      have him : (0 : ℝ) ≤ (-(u : ℂ) + (δ : ℂ) * Complex.I).im := by simp; linarith
      simp only [hre, ↓reduceIte, him, neg_im]
      have : (-(u : ℂ) + (δ : ℂ) * Complex.I).im = δ := by simp
      rw [this]
    have hlim : Filter.Tendsto (fun δ : ℝ =>
        Real.arcsin ((-δ) / ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖) + Real.pi) (𝓝[>] (0 : ℝ)) (nhds Real.pi) := by
      have hnum : Filter.Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (nhds 0) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Filter.Tendsto (fun δ : ℝ => (-δ) / ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖)
          (𝓝[>] (0 : ℝ)) (nhds 0) := by
        have h := hnum.div hnorm_raw hu.ne'
        rw [zero_div] at h
        exact h
      have harc := (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv).add tendsto_const_nhds (b := Real.pi)
      simpa [Real.arcsin_zero] using harc
    exact hlim.congr' (harg_eq.mono fun _ h => h.symm)
  have hrew : (fun δ : ℝ => Complex.log (-(u : ℂ) + (δ : ℂ) * Complex.I)) =
      fun δ : ℝ => (Real.log ‖-(u : ℂ) + (δ : ℂ) * Complex.I‖ : ℂ) +
        (Complex.arg (-(u : ℂ) + (δ : ℂ) * Complex.I) : ℂ) * Complex.I := by
    funext δ; exact log_eq_log_norm_add_arg _
  rw [hrew]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg_lim).mul tendsto_const_nhds)

/-- For `u > 0`, as `δ → 0⁺`, `Complex.log (-u - δ * I) → Real.log u - π * I`. -/
lemma tendsto_log_neg_sub_mul_I {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto (fun δ : ℝ => Complex.log (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (nhds ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
  have hnorm_raw : Filter.Tendsto (fun δ : ℝ => ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖) (𝓝[>] (0 : ℝ)) (nhds u) := by
    have hc : Continuous (fun δ : ℝ => ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖) :=
      continuous_norm.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const))
    have h0 : ‖-(u : ℂ) + ((-(0 : ℝ) : ℝ) : ℂ) * Complex.I‖ = u := by simp [abs_of_pos hu]
    have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hnorm_lim : Filter.Tendsto (fun δ : ℝ => Real.log ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖)
      (𝓝[>] (0 : ℝ)) (nhds (Real.log u)) :=
    (Real.continuousAt_log hu.ne').tendsto.comp hnorm_raw
  have harg_lim : Filter.Tendsto (fun δ : ℝ => Complex.arg (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (nhds (-Real.pi)) := by
    have harg_eq : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        Complex.arg (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) =
          Real.arcsin (δ / ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖) - Real.pi := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ_pos : 0 < δ := Set.mem_Ioi.mp hδ
      rw [Complex.arg]
      have hre : ¬ (0 : ℝ) ≤ (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I).re := by simp; linarith
      have him : ¬ (0 : ℝ) ≤ (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I).im := by simp; linarith
      simp only [hre, ↓reduceIte, him, neg_im]
      have : (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I).im = -δ := by simp
      rw [this, neg_neg]
    have hlim : Filter.Tendsto (fun δ : ℝ =>
        Real.arcsin (δ / ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖) - Real.pi) (𝓝[>] (0 : ℝ)) (nhds (-Real.pi)) := by
      have hnum : Filter.Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (nhds 0) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Filter.Tendsto (fun δ : ℝ => δ / ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖)
          (𝓝[>] (0 : ℝ)) (nhds 0) := by
        have h := hnum.div hnorm_raw hu.ne'
        rw [zero_div] at h
        exact h
      have harc := (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv).sub tendsto_const_nhds (b := Real.pi)
      simpa [Real.arcsin_zero] using harc
    exact hlim.congr' (harg_eq.mono fun _ h => h.symm)
  have hrew : (fun δ : ℝ => Complex.log (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) =
      fun δ : ℝ => (Real.log ‖-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖ : ℂ) +
        (Complex.arg (-(u : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) : ℂ) * Complex.I := by
    funext δ; exact log_eq_log_norm_add_arg _
  rw [hrew]
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg_lim).mul (tendsto_const_nhds (x := Complex.I)))
  have hlim_eq : (Real.log u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I =
      (Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rwa [hlim_eq] at hcomb

/-- Scaling a nonzero complex number by a positive real leaves `arg` unchanged:
`Complex.log (w / (L : ℂ)) = Complex.log w - (Real.log L : ℂ)`. -/
lemma log_div_ofReal_pos {w : ℂ} (hw : w ≠ 0) {L : ℝ} (hL : 0 < L) :
    Complex.log (w / (L : ℂ)) = Complex.log w - (Real.log L : ℂ) := by
  rw [log_eq_log_norm_add_arg, log_eq_log_norm_add_arg]
  have hnorm : ‖w / (L : ℂ)‖ = ‖w‖ / L := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have harg : Complex.arg (w / (L : ℂ)) = Complex.arg w := by
    rw [div_eq_mul_inv, mul_comm, ← ofReal_inv, Complex.arg_real_mul _ (inv_pos.mpr hL)]
  rw [hnorm, harg, Real.log_div (norm_ne_zero_iff.mpr hw) hL.ne', ofReal_sub]
  ring

/-! ### Part 3: Square Hankel Formula `(hankelCut 1 ξ + squareHankelBox 1 ξ) / (2 π i) = (Γ ξ)⁻¹` -/

/-- Standard Hankel integrand `w^{-ξ} e^w`. -/
def wIntegrand (ξ w : ℂ) : ℂ :=
  Complex.exp (-ξ * Complex.log w) * Complex.exp w

/-- Counter-clockwise integral of `w^{-ξ} e^w` around the square box `[-r, r] × [-r, r]`,
with the left edge split at `y = 0` so every interior point lies in `Complex.slitPlane`. -/
def squareHankelBox (r : ℝ) (ξ : ℂ) : ℂ :=
  (∫ x in (-r)..r, wIntegrand ξ ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
  Complex.I * (∫ y in (-r)..r, wIntegrand ξ ((r : ℂ) + (y : ℂ) * Complex.I)) -
  (∫ x in (-r)..r, wIntegrand ξ ((x : ℂ) + (r : ℂ) * Complex.I)) -
  Complex.I * (∫ y in (0 : ℝ)..r, wIntegrand ξ ((-(r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y in (-r)..(0 : ℝ), wIntegrand ξ ((-(r : ℝ) : ℂ) + (y : ℂ) * Complex.I))

lemma norm_wIntegrand_le (ξ w : ℂ) (hw : w ≠ 0) :
    ‖wIntegrand ξ w‖ ≤ ‖w‖ ^ (-ξ.re) * Real.exp (‖ξ‖ * Real.pi + w.re) := by
  unfold wIntegrand
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre : (-ξ * Complex.log w).re = -ξ.re * Real.log ‖w‖ + ξ.im * Complex.arg w := by
    rw [mul_re, neg_re, neg_im, Complex.log_re, Complex.log_im]; ring
  rw [hre, Real.exp_add]
  have hpow : Real.exp (-ξ.re * Real.log ‖w‖) = ‖w‖ ^ (-ξ.re) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]
  have him : ξ.im * Complex.arg w ≤ ‖ξ‖ * Real.pi := by
    calc ξ.im * Complex.arg w ≤ |ξ.im * Complex.arg w| := le_abs_self _
      _ = |ξ.im| * |Complex.arg w| := abs_mul _ _
      _ ≤ ‖ξ‖ * Real.pi := mul_le_mul (Complex.abs_im_le_norm ξ) (Complex.abs_arg_le_pi w)
            (abs_nonneg _) (norm_nonneg _)
  rw [hpow, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (Real.rpow_nonneg (norm_nonneg w) _)

private lemma norm_wIntegrand_on_box_le (ξ : ℂ) {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw_ge : R ≤ ‖w‖) (hw_le : ‖w‖ ≤ 2 * R) (hw_re : w.re ≤ R) :
    ‖wIntegrand ξ w‖ ≤ max (R ^ (-ξ.re)) ((2 * R) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi + R) := by
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw_ge)
  have hpow : ‖w‖ ^ (-ξ.re) ≤ max (R ^ (-ξ.re)) ((2 * R) ^ (-ξ.re)) := by
    rcases le_total (-ξ.re) 0 with hle | hle
    · exact (Real.rpow_le_rpow_of_nonpos hR hw_ge hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by linarith) hw_le hle).trans (le_max_right _ _)
  calc ‖wIntegrand ξ w‖ ≤ ‖w‖ ^ (-ξ.re) * Real.exp (‖ξ‖ * Real.pi + w.re) :=
        norm_wIntegrand_le ξ w hw_ne
    _ ≤ max (R ^ (-ξ.re)) ((2 * R) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi + R) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (le_trans (Real.rpow_nonneg hR.le _) (le_max_left _ _))

/-- Constancy of `hankelCut r ξ + squareHankelBox r ξ` in `r > 0`, proved via `five_rect_identity`. -/
private lemma squareHankel_const (ξ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    hankelCut r₁ ξ + squareHankelBox r₁ ξ = hankelCut r₂ ξ + squareHankelBox r₂ ξ := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  let f : ℂ → ℂ := fun s => wIntegrand ξ (s - 1)
  have hf_diff : DifferentiableOn ℂ f ({s : ℂ | (1 - r₂ - 1 : ℝ) < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) := by
    intro s hs
    have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z - 1)) s := by
      have h := ((Complex.hasDerivAt_log hs.2).comp s ((hasDerivAt_id s).sub_const 1)).differentiableAt
      simpa only [Function.comp_def, id_eq] using h
    exact (((hlog.const_mul (-ξ)).cexp).mul
      (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).cexp).differentiableWithinAt
  let δSeq : ℕ → ℝ := fun n => r₁ / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δSeq n := fun n => by dsimp only [δSeq]; positivity
  have hδ_lt : ∀ n : ℕ, δSeq n < r₁ := fun n => by
    dsimp only [δSeq]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hδ_lim0 : Filter.Tendsto δSeq Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [δSeq] using (tendsto_const_nhds (x := r₁)).div_atTop h1
  have hδ_lim : Filter.Tendsto δSeq Filter.atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim0
      (Filter.Eventually.of_forall hδ_pos)
  -- Translate integrals on `f` (`s - 1`) to `wIntegrand ξ`
  have hshift_x : ∀ (a b y : ℝ),
      (∫ x in a..b, f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ u in (a - 1)..(b - 1), wIntegrand ξ ((u : ℂ) + (y : ℂ) * Complex.I) := by
    intro a b y
    have h1 := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => wIntegrand ξ ((u : ℂ) + (y : ℂ) * Complex.I)) (1 : ℝ) (a := a) (b := b)
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [f]; congr 1; push_cast; ring
  have h5 : ∀ n : ℕ,
      (∫ x in (-r₂)..r₂, wIntegrand ξ ((x : ℂ) + ((-r₂ : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-r₂)..r₂, wIntegrand ξ ((r₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-r₂)..r₂, wIntegrand ξ ((x : ℂ) + (r₂ : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (δSeq n)..r₂, wIntegrand ξ ((-(r₂ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-r₂)..(-δSeq n), wIntegrand ξ ((-(r₂ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ x in (-r₂)..(-r₁), (wIntegrand ξ ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
        wIntegrand ξ ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) +
      (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + ((-r₁ : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-r₁)..r₁, wIntegrand ξ ((r₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + (r₁ : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (δSeq n)..r₁, wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-r₁)..(-δSeq n), wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro n
    have h := five_rect_identity (f := f) (σ₁ := 1 - r₂ - 1) (σL := 1 - r₂) (σR := 1 + r₂)
      (r := r₁) (δ := δSeq n) (T := r₂) (by linarith) (by linarith) (hδ_pos n) (hδ_lt n)
      (by linarith) h12 hf_diff
    rw [hshift_x, hshift_x, hshift_x, hshift_x] at h
    have hcut_shift : (∫ x in (1 - r₂)..(1 - r₁),
        (f ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) - f ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) =
        ∫ u in (-r₂)..(-r₁), (wIntegrand ξ ((u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
          wIntegrand ξ ((u : ℂ) + (δSeq n : ℂ) * Complex.I)) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ => wIntegrand ξ ((u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
          wIntegrand ξ ((u : ℂ) + (δSeq n : ℂ) * Complex.I)) (1 : ℝ) (a := 1 - r₂) (b := 1 - r₁)
      have h2 : (1 - r₂) - 1 = -r₂ := by ring
      have h3 : (1 - r₁) - 1 = -r₁ := by ring
      rw [h2, h3] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [f]; congr 2 <;> (push_cast; ring)
    rw [hcut_shift] at h
    have hfv : ∀ (c d : ℝ) (R : ℝ),
        (∫ y in c..d, f (((1 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in c..d, wIntegrand ξ ((R : ℂ) + (y : ℂ) * Complex.I) := fun c d R =>
      intervalIntegral.integral_congr fun y _ => by dsimp only [f]; congr 1; push_cast; ring
    have hfv_neg : ∀ (c d : ℝ) (R : ℝ),
        (∫ y in c..d, f (((1 - R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in c..d, wIntegrand ξ ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I) := fun c d R =>
      intervalIntegral.integral_congr fun y _ => by dsimp only [f]; congr 1; push_cast; ring
    simp only [show (1 - r₂) - 1 = -r₂ by ring, show (1 + r₂) - 1 = r₂ by ring,
      show (1 - r₁) - 1 = -r₁ by ring, show (1 + r₁) - 1 = r₁ by ring, hfv, hfv_neg] at h
    linear_combination h
  -- Vertical edge limits at `R = r₁` and `R = r₂`
  have hvert_pos : ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun n : ℕ => ∫ y in (δSeq n)..R, wIntegrand ξ ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        Filter.atTop (nhds (∫ y in (0 : ℝ)..R, wIntegrand ξ ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    intro R hR
    let M₀ : ℝ := max (R ^ (-ξ.re)) ((2 * R) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi + R)
    refine tendsto_integral_Ioc_left_zero (M₀ := M₀) hR (by positivity) ?_ ?_ hδ_pos hδ_lim0
    · intro y hy
      have hd : DifferentiableAt ℂ (wIntegrand ξ) ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        unfold wIntegrand
        exact (((Complex.hasDerivAt_log (Or.inr (by simp; linarith [hy.1]))).differentiableAt.const_mul (-ξ)).cexp).mul
          differentiableAt_id.cexp
      exact (hd.continuousAt.comp (f := fun t : ℝ => (-(R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
    · intro y hy
      refine norm_wIntegrand_on_box_le ξ hR (w := (-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I) ?_ ?_ (by simp; linarith)
      · have h1 := Complex.abs_re_le_norm ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        have hre : ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -R := by simp
        rw [hre, abs_neg, abs_of_pos hR] at h1
        exact h1
      · calc ‖(-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(-(R : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = R + y := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1.le, Complex.norm_I, mul_one]
          _ ≤ 2 * R := by linarith [hy.2]
  have hvert_neg : ∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun n : ℕ => ∫ y in (-R)..(-δSeq n), wIntegrand ξ ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        Filter.atTop (nhds (∫ y in (-R)..(0 : ℝ), wIntegrand ξ ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    intro R hR
    let M₀ : ℝ := max (R ^ (-ξ.re)) ((2 * R) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi + R)
    refine tendsto_integral_Ico_right_zero (M₀ := M₀) hR (by positivity) ?_ ?_ hδ_pos hδ_lim0
    · intro y hy
      have hd : DifferentiableAt ℂ (wIntegrand ξ) ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        unfold wIntegrand
        exact (((Complex.hasDerivAt_log (Or.inr (by simp; linarith [hy.2]))).differentiableAt.const_mul (-ξ)).cexp).mul
          differentiableAt_id.cexp
      exact (hd.continuousAt.comp (f := fun t : ℝ => (-(R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
    · intro y hy
      refine norm_wIntegrand_on_box_le ξ hR (w := (-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I) ?_ ?_ (by simp; linarith)
      · have h1 := Complex.abs_re_le_norm ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        have hre : ((-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -R := by simp
        rw [hre, abs_neg, abs_of_pos hR] at h1
        exact h1
      · calc ‖(-(R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(-(R : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = R + |y| := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          _ ≤ 2 * R := by rw [abs_of_neg hy.2]; linarith [hy.1]
  -- Cut integral limit as `n → ∞`: equals `hankelCut r₁ ξ - hankelCut r₂ ξ`
  have hcut_lim : Filter.Tendsto
      (fun n : ℕ => ∫ x in (-r₂)..(-r₁),
        (wIntegrand ξ ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
          wIntegrand ξ ((x : ℂ) + (δSeq n : ℂ) * Complex.I)))
      Filter.atTop (nhds (hankelCut r₁ ξ - hankelCut r₂ ξ)) := by
    have hneg_rew : ∀ n : ℕ,
        (∫ x in (-r₂)..(-r₁),
          (wIntegrand ξ ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
            wIntegrand ξ ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) =
        ∫ u in Set.Ioc r₁ r₂,
          (wIntegrand ξ (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
            wIntegrand ξ (-(u : ℂ) + (δSeq n : ℂ) * Complex.I)) := by
      intro n
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => wIntegrand ξ ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
          wIntegrand ξ ((x : ℂ) + (δSeq n : ℂ) * Complex.I)) (a := r₁) (b := r₂)
      rw [← h1, intervalIntegral.integral_of_le h12.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by simp [ofReal_neg]
    have htarget : hankelCut r₁ ξ - hankelCut r₂ ξ =
        ∫ u in Set.Ioc r₁ r₂,
          (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
            (Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) := by
      unfold hankelCut
      rw [← mul_sub, integral_const_mul]
      congr 1
      have hsplit : Set.Ioi r₁ = Set.Ioc r₁ r₂ ∪ Set.Ioi r₂ := (Set.Ioc_union_Ioi_eq_Ioi h12.le).symm
      have hi_full := integrableOn_hankel_Ioi hr₁ ξ
      have hi1 : IntegrableOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)))
          (Set.Ioc r₁ r₂) := hi_full.mono_set (Set.Ioc_subset_Ioi_self)
      have hi2 := integrableOn_hankel_Ioi hr₂ ξ
      have hunion : (∫ u in Set.Ioi r₁, Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) =
          (∫ u in Set.Ioc r₁ r₂, Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) +
          ∫ u in Set.Ioi r₂, Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)) := by
        rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
      linear_combination hunion
    simp_rw [hneg_rew]
    rw [htarget]
    let M_cut : ℝ := 2 * max (r₁ ^ (-ξ.re)) ((2 * r₂) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi)
    refine tendsto_integral_of_dominated_convergence (fun _ => M_cut) ?_
      (integrableOn_const (C := M_cut) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hcont : ContinuousOn (fun u : ℝ =>
          wIntegrand ξ (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
            wIntegrand ξ (-(u : ℂ) + (δSeq n : ℂ) * Complex.I)) (Set.Ioc r₁ r₂) := by
        intro u _
        have hd1 : DifferentiableAt ℂ (wIntegrand ξ) (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) := by
          unfold wIntegrand
          exact (((Complex.hasDerivAt_log (Or.inr (by simp; linarith [hδ_pos n]))).differentiableAt.const_mul (-ξ)).cexp).mul
            differentiableAt_id.cexp
        have hd2 : DifferentiableAt ℂ (wIntegrand ξ) (-(u : ℂ) + (δSeq n : ℂ) * Complex.I) := by
          unfold wIntegrand
          exact (((Complex.hasDerivAt_log (Or.inr (by simp; linarith [hδ_pos n]))).differentiableAt.const_mul (-ξ)).cexp).mul
            differentiableAt_id.cexp
        have hc1 : ContinuousAt (fun t : ℝ => wIntegrand ξ (-(t : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)) u :=
          hd1.continuousAt.comp (f := fun t : ℝ => -(t : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)
            (Complex.continuous_ofReal.neg.add continuous_const).continuousAt
        have hc2 : ContinuousAt (fun t : ℝ => wIntegrand ξ (-(t : ℂ) + (δSeq n : ℂ) * Complex.I)) u :=
          hd2.continuousAt.comp (f := fun t : ℝ => -(t : ℂ) + (δSeq n : ℂ) * Complex.I)
            (Complex.continuous_ofReal.neg.add continuous_const).continuousAt
        exact (hc1.sub hc2).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hbd_pm : ∀ d : ℝ, |d| ≤ r₂ → ‖wIntegrand ξ (-(u : ℂ) + (d : ℂ) * Complex.I)‖ ≤
          max (r₁ ^ (-ξ.re)) ((2 * r₂) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi) := by
        intro d hd
        have hw_ge : r₁ ≤ ‖-(u : ℂ) + (d : ℂ) * Complex.I‖ := by
          have h1 := Complex.abs_re_le_norm (-(u : ℂ) + (d : ℂ) * Complex.I)
          simp [abs_of_pos (hr₁.trans hu.1)] at h1; linarith [hu.1]
        have hw_le : ‖-(u : ℂ) + (d : ℂ) * Complex.I‖ ≤ 2 * r₂ := by
          calc _ ≤ ‖-(u : ℂ)‖ + ‖(d : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = u + |d| := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hu.1).le,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
            _ ≤ 2 * r₂ := by linarith [hu.2]
        have hpow : ‖-(u : ℂ) + (d : ℂ) * Complex.I‖ ^ (-ξ.re) ≤ max (r₁ ^ (-ξ.re)) ((2 * r₂) ^ (-ξ.re)) := by
          rcases le_total (-ξ.re) 0 with hle | hle
          · exact (Real.rpow_le_rpow_of_nonpos hr₁ hw_ge hle).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (by linarith) hw_le hle).trans (le_max_right _ _)
        have hre : (-(u : ℂ) + (d : ℂ) * Complex.I).re ≤ 0 := by simp; linarith [hu.1]
        calc ‖wIntegrand ξ (-(u : ℂ) + (d : ℂ) * Complex.I)‖
            ≤ ‖-(u : ℂ) + (d : ℂ) * Complex.I‖ ^ (-ξ.re) *
                Real.exp (‖ξ‖ * Real.pi + (-(u : ℂ) + (d : ℂ) * Complex.I).re) :=
              norm_wIntegrand_le ξ _ (norm_pos_iff.mp (hr₁.trans_le hw_ge))
          _ ≤ max (r₁ ^ (-ξ.re)) ((2 * r₂) ^ (-ξ.re)) * Real.exp (‖ξ‖ * Real.pi) :=
              mul_le_mul hpow (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (le_trans (Real.rpow_nonneg hr₁.le _) (le_max_left _ _))
      have hd1 : |-δSeq n| ≤ r₂ := by rw [abs_neg, abs_of_pos (hδ_pos n)]; linarith [hδ_lt n]
      have hd2 : |δSeq n| ≤ r₂ := by rw [abs_of_pos (hδ_pos n)]; linarith [hδ_lt n]
      calc ‖wIntegrand ξ (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
              wIntegrand ξ (-(u : ℂ) + (δSeq n : ℂ) * Complex.I)‖
          ≤ ‖wIntegrand ξ (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)‖ +
            ‖wIntegrand ξ (-(u : ℂ) + (δSeq n : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ ≤ _ := by dsimp only [M_cut]; linarith [hbd_pm (-δSeq n) hd1, hbd_pm (δSeq n) hd2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hr₁.trans hu.1
      have hlog_p := (tendsto_log_neg_add_mul_I hu_pos).comp hδ_lim
      have hlog_m := (tendsto_log_neg_sub_mul_I hu_pos).comp hδ_lim
      have hexp_p : Filter.Tendsto (fun n : ℕ => Complex.exp (-(u : ℂ) + (δSeq n : ℂ) * Complex.I))
          Filter.atTop (nhds (Complex.exp (-(u : ℂ)))) := by
        have h1 : Filter.Tendsto (fun n : ℕ => -(u : ℂ) + (δSeq n : ℂ) * Complex.I)
            Filter.atTop (nhds (-(u : ℂ))) := by
          simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim0).mul
            tendsto_const_nhds)
        exact Complex.continuous_exp.continuousAt.tendsto.comp h1
      have hexp_m : Filter.Tendsto (fun n : ℕ => Complex.exp (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I))
          Filter.atTop (nhds (Complex.exp (-(u : ℂ)))) := by
        have h1 : Filter.Tendsto (fun n : ℕ => -(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)
            Filter.atTop (nhds (-(u : ℂ))) := by
          simpa using tendsto_const_nhds.add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim0.neg).mul tendsto_const_nhds)
        exact Complex.continuous_exp.continuousAt.tendsto.comp h1
      have hw_m : Filter.Tendsto (fun n : ℕ => wIntegrand ξ (-(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I))
          Filter.atTop (nhds (Complex.exp (-ξ * ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I)) *
            Complex.exp (-(u : ℂ)))) :=
        (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlog_m)).mul hexp_m
      have hw_p : Filter.Tendsto (fun n : ℕ => wIntegrand ξ (-(u : ℂ) + (δSeq n : ℂ) * Complex.I))
          Filter.atTop (nhds (Complex.exp (-ξ * ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I)) *
            Complex.exp (-(u : ℂ)))) :=
        (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlog_p)).mul hexp_p
      have hdiff := hw_m.sub hw_p
      have hsimp : Complex.exp (-ξ * ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I)) * Complex.exp (-(u : ℂ)) -
          Complex.exp (-ξ * ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I)) * Complex.exp (-(u : ℂ)) =
          (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
            (Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) := by
        rw [show -ξ * ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I) =
              -ξ * (Real.log u : ℂ) + ξ * ((Real.pi : ℂ) * Complex.I) by ring,
            show -ξ * ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I) =
              -ξ * (Real.log u : ℂ) + (-ξ * ((Real.pi : ℂ) * Complex.I)) by ring,
            Complex.exp_add, Complex.exp_add]
        ring
      rwa [hsimp] at hdiff
  -- Take `n → ∞` on both sides of `h5`
  have hlhs_lim : Filter.Tendsto (fun n : ℕ =>
      (∫ x in (-r₂)..r₂, wIntegrand ξ ((x : ℂ) + ((-r₂ : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-r₂)..r₂, wIntegrand ξ ((r₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-r₂)..r₂, wIntegrand ξ ((x : ℂ) + (r₂ : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (δSeq n)..r₂, wIntegrand ξ ((-(r₂ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-r₂)..(-δSeq n), wIntegrand ξ ((-(r₂ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      Filter.atTop (nhds (squareHankelBox r₂ ξ)) := by
    unfold squareHankelBox
    exact (((tendsto_const_nhds.add tendsto_const_nhds).sub tendsto_const_nhds).sub
      (tendsto_const_nhds.mul (hvert_pos r₂ hr₂))).sub (tendsto_const_nhds.mul (hvert_neg r₂ hr₂))
  have hrhs_lim : Filter.Tendsto (fun n : ℕ =>
      (∫ x in (-r₂)..(-r₁), (wIntegrand ξ ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
        wIntegrand ξ ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) +
      (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + ((-r₁ : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-r₁)..r₁, wIntegrand ξ ((r₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + (r₁ : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (δSeq n)..r₁, wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-r₁)..(-δSeq n), wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      Filter.atTop (nhds ((hankelCut r₁ ξ - hankelCut r₂ ξ) + squareHankelBox r₁ ξ)) := by
    have h1 : Filter.Tendsto (fun n : ℕ =>
        (∫ x in (-r₂)..(-r₁), (wIntegrand ξ ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
          wIntegrand ξ ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) +
        (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + ((-r₁ : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-r₁)..r₁, wIntegrand ξ ((r₁ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + (r₁ : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (δSeq n)..r₁, wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-r₁)..(-δSeq n), wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        Filter.atTop (nhds ((hankelCut r₁ ξ - hankelCut r₂ ξ) +
          (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + ((-r₁ : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-r₁)..r₁, wIntegrand ξ ((r₁ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + (r₁ : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..r₁, wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-r₁)..(0 : ℝ), wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) :=
      ((((hcut_lim.add tendsto_const_nhds).add tendsto_const_nhds).sub tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (hvert_pos r₁ hr₁))).sub (tendsto_const_nhds.mul (hvert_neg r₁ hr₁))
    have h2 : (hankelCut r₁ ξ - hankelCut r₂ ξ) +
        (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + ((-r₁ : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-r₁)..r₁, wIntegrand ξ ((r₁ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (-r₁)..r₁, wIntegrand ξ ((x : ℂ) + (r₁ : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..r₁, wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-r₁)..(0 : ℝ), wIntegrand ξ ((-(r₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        (hankelCut r₁ ξ - hankelCut r₂ ξ) + squareHankelBox r₁ ξ := by
      unfold squareHankelBox; ring
    rwa [h2] at h1
  have heq := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n => (h5 n).symm)
  linear_combination -heq

/-- Dominated differentiability in `ξ` for an integral of `wIntegrand ξ (γ t)` along a segment
bounded away from `0` in `Complex.slitPlane`. -/
private lemma differentiableAt_integral_wIntegrand {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Ioo a b))
    (hγ_slit : ∀ t ∈ Set.Ioo a b, γ t ∈ Complex.slitPlane)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hγ_bd : ∀ t ∈ Set.Ioo a b, r₁ ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ r₂)
    (ξ₀ : ℂ) :
    DifferentiableAt ℂ (fun ξ : ℂ => ∫ t in a..b, wIntegrand ξ (γ t)) ξ₀ := by
  let M : ℝ := ‖ξ₀‖ + 2
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  by_cases hlt : a < b
  · have hr₂_pos : 0 < r₂ := by
      obtain ⟨t, ht⟩ := Set.nonempty_Ioo.mpr hlt
      exact hr₁.trans_le ((hγ_bd t ht).1.trans (hγ_bd t ht).2)
    have hF_cont : ∀ ξ : ℂ, ContinuousOn (fun t : ℝ => wIntegrand ξ (γ t)) (Set.Ioo a b) := by
      intro ξ t ht
      have hd : DifferentiableAt ℂ (wIntegrand ξ) (γ t) := by
        unfold wIntegrand
        exact (((Complex.hasDerivAt_log (hγ_slit t ht)).differentiableAt.const_mul (-ξ)).cexp).mul
          differentiableAt_id.cexp
      exact (hd.continuousAt.comp_continuousWithinAt (hγ_cont t ht))
    let F' : ℂ → ℝ → ℂ := fun ξ t => (-Complex.log (γ t)) * wIntegrand ξ (γ t)
    have hlog_bd : ∀ t ∈ Set.Ioo a b, ‖Complex.log (γ t)‖ ≤ max (|Real.log r₁|) (|Real.log r₂|) + Real.pi := by
      intro t ht
      have hbd := hγ_bd t ht
      have hre : |Real.log ‖γ t‖| ≤ max (|Real.log r₁|) (|Real.log r₂|) := by
        rw [abs_le]
        have h1 : Real.log r₁ ≤ Real.log ‖γ t‖ := Real.log_le_log hr₁ hbd.1
        have h2 : Real.log ‖γ t‖ ≤ Real.log r₂ := Real.log_le_log (hr₁.trans_le hbd.1) hbd.2
        constructor
        · calc -(max |Real.log r₁| |Real.log r₂|) ≤ -|Real.log r₁| := neg_le_neg (le_max_left _ _)
            _ ≤ Real.log r₁ := neg_abs_le _
            _ ≤ Real.log ‖γ t‖ := h1
        · calc Real.log ‖γ t‖ ≤ Real.log r₂ := h2
            _ ≤ |Real.log r₂| := le_abs_self _
            _ ≤ max |Real.log r₁| |Real.log r₂| := le_max_right _ _
      calc ‖Complex.log (γ t)‖ ≤ |Real.log ‖γ t‖| + |Complex.arg (γ t)| := by
            simpa [Complex.log_re, Complex.log_im] using Complex.norm_le_abs_re_add_abs_im (Complex.log (γ t))
        _ ≤ max |Real.log r₁| |Real.log r₂| + Real.pi := add_le_add hre (Complex.abs_arg_le_pi _)
    let L₀ : ℝ := max |Real.log r₁| |Real.log r₂| + Real.pi
    let B₀ : ℝ := L₀ * Real.exp (M * L₀ + r₂)
    have hF_bd : ∀ ξ ∈ Metric.ball ξ₀ 1, ∀ t ∈ Set.Ioo a b, ‖wIntegrand ξ (γ t)‖ ≤ Real.exp (M * L₀ + r₂) := by
      intro ξ hξ t ht
      have hξM : ‖ξ‖ ≤ M := by
        have h1 : ‖ξ - ξ₀‖ < 1 := mem_ball_iff_norm.mp hξ
        have h2 : ‖ξ‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := by simpa using norm_add_le (ξ - ξ₀) ξ₀
        dsimp only [M]; linarith
      unfold wIntegrand
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (-ξ * Complex.log (γ t)).re ≤ M * L₀ := by
        calc _ ≤ ‖-ξ * Complex.log (γ t)‖ := Complex.re_le_norm _
          _ = ‖ξ‖ * ‖Complex.log (γ t)‖ := by rw [norm_mul, norm_neg]
          _ ≤ M * L₀ := mul_le_mul hξM (hlog_bd t ht) (norm_nonneg _) hM_nn
      have h2 : (γ t).re ≤ r₂ := (Complex.re_le_norm _).trans (hγ_bd t ht).2
      linarith
    have hF_meas : ∀ ξ : ℂ, AEStronglyMeasurable (fun t : ℝ => wIntegrand ξ (γ t))
        (volume.restrict (Set.uIoc a b)) := by
      intro ξ
      rw [Set.uIoc_of_le hab]
      have h1 : AEStronglyMeasurable (fun t : ℝ => wIntegrand ξ (γ t)) (volume.restrict (Set.Ioo a b)) :=
        (hF_cont ξ).aestronglyMeasurable measurableSet_Ioo
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
    have hF_int : IntervalIntegrable (fun t : ℝ => wIntegrand ξ₀ (γ t)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hmeas := hF_meas ξ₀
      rw [Set.uIoc_of_le hab] at hmeas
      refine (integrableOn_const (C := Real.exp (M * L₀ + r₂)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), t ∈ Set.Ioo a b := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae] with t ht
      exact hF_bd ξ₀ (Metric.mem_ball_self zero_lt_one) t ht
    have hF'_meas : AEStronglyMeasurable (F' ξ₀) (volume.restrict (Set.uIoc a b)) := by
      rw [Set.uIoc_of_le hab]
      have hcont' : ContinuousOn (F' ξ₀) (Set.Ioo a b) := by
        intro t ht
        have hdlog : ContinuousAt Complex.log (γ t) := (Complex.hasDerivAt_log (hγ_slit t ht)).continuousAt
        exact ((hdlog.comp_continuousWithinAt (hγ_cont t ht)).neg).mul (hF_cont ξ₀ t ht)
      have h1 : AEStronglyMeasurable (F' ξ₀) (volume.restrict (Set.Ioo a b)) :=
        hcont'.aestronglyMeasurable measurableSet_Ioo
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
    have hF'_bd : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ∀ ξ ∈ Metric.ball ξ₀ 1, ‖F' ξ t‖ ≤ B₀ := by
      have hne_b : ∀ᵐ t : ℝ ∂volume, t ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hne_b] with t htb ht ξ hξ
      rw [Set.uIoc_of_le hab] at ht
      have htoo : t ∈ Set.Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
      dsimp only [F', B₀]
      rw [norm_mul, norm_neg]
      exact mul_le_mul (hlog_bd t htoo) (hF_bd ξ hξ t htoo) (norm_nonneg _) (by positivity)
    have hF_deriv : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ∀ ξ ∈ Metric.ball ξ₀ 1,
        HasDerivAt (fun z : ℂ => wIntegrand z (γ t)) (F' ξ t) ξ := by
      filter_upwards with t _ ξ _
      unfold wIntegrand; dsimp only [F']
      have h1 : HasDerivAt (fun z : ℂ => -z * Complex.log (γ t)) (-Complex.log (γ t)) ξ := by
        have h0 := (hasDerivAt_id ξ).const_mul (-Complex.log (γ t))
        rw [mul_one] at h0
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by dsimp only [id_eq]; ring)
      exact (h1.cexp.mul_const _).congr_deriv (by unfold wIntegrand; ring)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds ξ₀ zero_lt_one) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
      hF'_bd (intervalIntegrable_const (μ := volume)) hF_deriv).2.differentiableAt
  · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
    subst heq
    simp [differentiableAt_const]

/-- `squareHankelBox 1` is entire on `ℂ`. -/
private lemma differentiable_squareHankelBox_one : Differentiable ℂ (squareHankelBox 1) := by
  intro ξ₀
  unfold squareHankelBox
  have hbot : DifferentiableAt ℂ (fun ξ : ℂ => ∫ x in (-1 : ℝ)..1,
      wIntegrand ξ ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)) ξ₀ :=
    differentiableAt_integral_wIntegrand (γ := fun x : ℝ => (x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)
      (a := -1) (b := 1) (by norm_num)
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x _ => Or.inr (by simp)) (r₁ := 1) (r₂ := 2) zero_lt_one
      (fun x hx => ⟨by
          have h := Complex.abs_im_le_norm ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)
          have him : ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I).im = -1 := by simp
          rw [him] at h; simpa using h,
        by
          have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
          calc ‖(x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖((-1 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
             _ = |x| + 1 := by simp
             _ ≤ 2 := by linarith⟩) ξ₀
  have hright : DifferentiableAt ℂ (fun ξ : ℂ => ∫ y in (-1 : ℝ)..1,
      wIntegrand ξ ((1 : ℂ) + (y : ℂ) * Complex.I)) ξ₀ :=
    differentiableAt_integral_wIntegrand (γ := fun y : ℝ => (1 : ℂ) + (y : ℂ) * Complex.I)
      (a := -1) (b := 1) (by norm_num)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y _ => Or.inl (by simp)) (r₁ := 1) (r₂ := 2) zero_lt_one
      (fun y hy => ⟨by
          have h := Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * Complex.I)
          have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
          rw [hre] at h; simpa using h,
        by
          have hyabs : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
          calc ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
             _ = 1 + |y| := by simp
             _ ≤ 2 := by linarith⟩) ξ₀
  have htop : DifferentiableAt ℂ (fun ξ : ℂ => ∫ x in (-1 : ℝ)..1,
      wIntegrand ξ ((x : ℂ) + (1 : ℂ) * Complex.I)) ξ₀ :=
    differentiableAt_integral_wIntegrand (γ := fun x : ℝ => (x : ℂ) + (1 : ℂ) * Complex.I)
      (a := -1) (b := 1) (by norm_num)
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x _ => Or.inr (by simp)) (r₁ := 1) (r₂ := 2) zero_lt_one
      (fun x hx => ⟨by
          have h := Complex.abs_im_le_norm ((x : ℂ) + (1 : ℂ) * Complex.I)
          have him : ((x : ℂ) + (1 : ℂ) * Complex.I).im = 1 := by simp
          rw [him] at h; simpa using h,
        by
          have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
          calc ‖(x : ℂ) + (1 : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(1 : ℂ) * Complex.I‖ := norm_add_le _ _
             _ = |x| + 1 := by simp
             _ ≤ 2 := by linarith⟩) ξ₀
  have hlp : DifferentiableAt ℂ (fun ξ : ℂ => ∫ y in (0 : ℝ)..1,
      wIntegrand ξ ((-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ξ₀ :=
    differentiableAt_integral_wIntegrand (γ := fun y : ℝ => (-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (a := 0) (b := 1) (by norm_num)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => Or.inr (by simp; linarith [hy.1])) (r₁ := 1) (r₂ := 2) zero_lt_one
      (fun y hy => ⟨by have h := Complex.abs_re_le_norm ((-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I); simp at h; exact h,
        by calc ‖(-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(-(1 : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
             _ = 1 + y := by simp [abs_of_pos hy.1]
             _ ≤ 2 := by linarith [hy.2]⟩) ξ₀
  have hln : DifferentiableAt ℂ (fun ξ : ℂ => ∫ y in (-1 : ℝ)..0,
      wIntegrand ξ ((-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ξ₀ :=
    differentiableAt_integral_wIntegrand (γ := fun y : ℝ => (-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (a := -1) (b := 0) (by norm_num)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => Or.inr (by simp; linarith [hy.2])) (r₁ := 1) (r₂ := 2) zero_lt_one
      (fun y hy => ⟨by have h := Complex.abs_re_le_norm ((-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I); simp at h; exact h,
        by calc ‖(-(1 : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(-(1 : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
             _ = 1 + |y| := by simp
             _ ≤ 2 := by rw [abs_of_neg hy.2]; linarith [hy.1]⟩) ξ₀
  exact (((hbot.add (hright.const_mul _)).sub htop).sub (hlp.const_mul _)).sub (hln.const_mul _)

private def arc1Integrand (w : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (-w * ((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)) *
    Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    ((1 : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

private def arc1Deriv (w : ℂ) (θ : ℝ) : ℂ :=
  (-((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)) * arc1Integrand w θ

private lemma differentiable_hankelArc_one : Differentiable ℂ (hankelArc 1) := by
  intro z
  let M : ℝ := ‖z‖ + 2
  have hHc : ∀ w : ℂ, ContinuousOn (fun θ : ℝ => arc1Integrand w θ) (Set.uIcc (-Real.pi) Real.pi) := fun w => by
    unfold arc1Integrand
    exact ((((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).cexp).mul
      ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).cexp)).mul
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp)).continuousOn
  have hH'c : ContinuousOn (fun θ : ℝ => arc1Deriv z θ) (Set.uIcc (-Real.pi) Real.pi) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.continuousOn.mul (hHc z)
  have hbd : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ∀ w ∈ Metric.ball z 1,
      ‖arc1Deriv w θ‖ ≤ Real.pi * Real.exp (M * Real.pi + 1) := by
    intro θ hθ w hw
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθa : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    have hwM : ‖w‖ ≤ M := by
      have h1' : ‖w - z‖ < 1 := mem_ball_iff_norm.mp hw
      have h2' : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      dsimp only [M]; linarith
    unfold arc1Deriv arc1Integrand
    simp only [Real.log_one, ofReal_zero, zero_add, one_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp]
    have hre0 : ((θ : ℂ) * Complex.I).re = 0 := by simp
    rw [hre0, Real.exp_zero, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, ← Real.exp_add]
    have h1' : (-w * ((θ : ℂ) * Complex.I)).re ≤ M * Real.pi := by
      calc _ ≤ ‖-w * ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
        _ = ‖w‖ * |θ| := by rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ ≤ M * Real.pi := mul_le_mul hwM hθa (abs_nonneg _) (by dsimp only [M]; positivity)
    have h2' : (Complex.exp ((θ : ℂ) * Complex.I)).re ≤ 1 := by
      calc _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
        _ = 1 := by rw [Complex.norm_exp, hre0, Real.exp_zero]
    exact mul_le_mul hθa (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le Real.pi_pos.le
  have hd : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun u : ℂ => arc1Integrand u θ) (arc1Deriv w θ) w := by
    intro θ _ w _
    unfold arc1Integrand arc1Deriv
    have h0 := (hasDerivAt_id w).const_mul (-((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I))
    rw [mul_one] at h0
    have h0' : HasDerivAt (fun u : ℂ => -u * ((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I))
        (-((Real.log 1 : ℂ) + (θ : ℂ) * Complex.I)) w :=
      h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by dsimp only [id_eq]; ring)
    exact ((h0'.cexp.mul_const _).mul_const _).congr_deriv (by unfold arc1Integrand; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := arc1Integrand) (F' := arc1Deriv) (bound := fun _ => Real.pi * Real.exp (M * Real.pi + 1))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun w => ((hHc w).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hHc z).intervalIntegrable ((hH'c.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall hbd) (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall hd)).2.differentiableAt

/-- Square Hankel formula for all `ξ : ℂ`:
`(hankelCut 1 ξ + squareHankelBox 1 ξ) / (2 * π * I) = (Complex.Gamma ξ)⁻¹`. -/
theorem squareHankelRecipGamma_eq_inv_Gamma (ξ : ℂ) :
    (hankelCut 1 ξ + squareHankelBox 1 ξ) / (2 * (Real.pi : ℂ) * Complex.I) = (Complex.Gamma ξ)⁻¹ := by
  let sqRecip : ℂ → ℂ := fun z => (hankelCut 1 z + squareHankelBox 1 z) / (2 * (Real.pi : ℂ) * Complex.I)
  have hsq_diff : Differentiable ℂ sqRecip := by
    intro z
    have hdiff_cut : DifferentiableAt ℂ (hankelCut 1) z := by
      have h1 : DifferentiableAt ℂ (fun w => hankelCut 1 w + hankelArc 1 w) z := by
        have hrew : (fun w => hankelCut 1 w + hankelArc 1 w) =
            fun w => (2 * (Real.pi : ℂ) * Complex.I) * hankelRecipGamma w := by
          funext w; unfold hankelRecipGamma
          have hne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
            exact_mod_cast Real.pi_ne_zero
          field_simp [hne]
        rw [hrew]
        exact (differentiable_hankelRecipGamma z).const_mul _
      have heq : hankelCut 1 = fun w => (hankelCut 1 w + hankelArc 1 w) - hankelArc 1 w := by
        funext w; ring
      rw [heq]
      exact h1.sub (differentiable_hankelArc_one z)
    exact (hdiff_cut.add (differentiable_squareHankelBox_one z)).div_const _
  -- Step 2: On `{z : ℂ | z.re < 0}`, show `sqRecip z = (Complex.Gamma z)⁻¹` by letting `r → 0⁺`!
  have hneg_eq : ∀ z : ℂ, z.re < 0 → sqRecip z = (Complex.Gamma z)⁻¹ := by
    intro z hz
    let rSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n : ℕ, 0 < rSeq n := fun n => by dsimp only [rSeq]; positivity
    have hr_lt1 : ∀ n : ℕ, rSeq n < 1 := fun n => by
      dsimp only [rSeq]; rw [div_lt_one (by positivity)]; linarith
    have hr_lim : Filter.Tendsto rSeq Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    -- `squareHankelBox (rSeq n) z → 0` since `1 - z.re > 1 > 0`
    have hbox_lim : Filter.Tendsto (fun n : ℕ => squareHankelBox (rSeq n) z) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let C_b : ℝ := 8 * (2 : ℝ) ^ (-z.re) * Real.exp (‖z‖ * Real.pi + 1)
      have hbd : ∀ n : ℕ, ‖squareHankelBox (rSeq n) z‖ ≤ C_b * (rSeq n) ^ (1 - z.re) := by
        intro n
        have hrp := hr_pos n
        have hrl := hr_lt1 n
        have hneg_pos : 0 < -z.re := by linarith
        have hbox_pt : ∀ w : ℂ, rSeq n ≤ ‖w‖ → ‖w‖ ≤ 2 * rSeq n → w.re ≤ rSeq n →
            ‖wIntegrand z w‖ ≤ (2 : ℝ) ^ (-z.re) * Real.exp (‖z‖ * Real.pi + 1) * (rSeq n) ^ (-z.re) := by
          intro w hw1 hw2 hre
          have h1 := norm_wIntegrand_on_box_le z hrp hw1 hw2 hre
          have hmax : max ((rSeq n) ^ (-z.re)) ((2 * rSeq n) ^ (-z.re)) = (2 * rSeq n) ^ (-z.re) :=
            max_eq_right (Real.rpow_le_rpow hrp.le (by linarith) hneg_pos.le)
          rw [hmax, Real.mul_rpow (by norm_num) hrp.le] at h1
          have hexp : Real.exp (‖z‖ * Real.pi + rSeq n) ≤ Real.exp (‖z‖ * Real.pi + 1) :=
            Real.exp_le_exp.mpr (by linarith)
          calc ‖wIntegrand z w‖
              ≤ ((2 : ℝ) ^ (-z.re) * (rSeq n) ^ (-z.re)) * Real.exp (‖z‖ * Real.pi + rSeq n) := h1
            _ ≤ ((2 : ℝ) ^ (-z.re) * (rSeq n) ^ (-z.re)) * Real.exp (‖z‖ * Real.pi + 1) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = _ := by ring
        let B : ℝ := (2 : ℝ) ^ (-z.re) * Real.exp (‖z‖ * Real.pi + 1) * (rSeq n) ^ (-z.re)
        have h1 : ‖∫ x in (-rSeq n)..(rSeq n), wIntegrand z ((x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I)‖ ≤
            B * (2 * rSeq n) := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -rSeq n) (b := rSeq n) (C := B)
            (f := fun x : ℝ => wIntegrand z ((x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I)) fun x hx => by
              rw [Set.uIoc_of_le (by linarith)] at hx
              refine hbox_pt _ ?_ ?_ (by simp; linarith [hx.2])
              · have h' := Complex.abs_im_le_norm ((x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I)
                have him : ((x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I).im = -rSeq n := by simp
                rw [him, abs_neg, abs_of_pos hrp] at h'; exact h'
              · have hxabs : |x| ≤ rSeq n := abs_le.mpr ⟨hx.1.le, hx.2⟩
                calc ‖(x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I‖
                    ≤ ‖(x : ℂ)‖ + ‖((-rSeq n : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = |x| + rSeq n := by simp [abs_of_pos hrp]
                  _ ≤ 2 * rSeq n := by linarith
          simpa [sub_neg_eq_add, two_mul, abs_of_pos (add_pos hrp hrp)] using h
        have h2 : ‖∫ y in (-rSeq n)..(rSeq n), wIntegrand z ((rSeq n : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            B * (2 * rSeq n) := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -rSeq n) (b := rSeq n) (C := B)
            (f := fun y : ℝ => wIntegrand z ((rSeq n : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
              rw [Set.uIoc_of_le (by linarith)] at hy
              refine hbox_pt _ ?_ ?_ (by simp)
              · have h' := Complex.abs_re_le_norm ((rSeq n : ℂ) + (y : ℂ) * Complex.I)
                have hre : ((rSeq n : ℂ) + (y : ℂ) * Complex.I).re = rSeq n := by simp
                rw [hre, abs_of_pos hrp] at h'; exact h'
              · have hyabs : |y| ≤ rSeq n := abs_le.mpr ⟨hy.1.le, hy.2⟩
                calc ‖(rSeq n : ℂ) + (y : ℂ) * Complex.I‖
                    ≤ ‖(rSeq n : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = rSeq n + |y| := by simp [abs_of_pos hrp]
                  _ ≤ 2 * rSeq n := by linarith
          simpa [sub_neg_eq_add, two_mul, abs_of_pos (add_pos hrp hrp)] using h
        have h3 : ‖∫ x in (-rSeq n)..(rSeq n), wIntegrand z ((x : ℂ) + (rSeq n : ℂ) * Complex.I)‖ ≤
            B * (2 * rSeq n) := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -rSeq n) (b := rSeq n) (C := B)
            (f := fun x : ℝ => wIntegrand z ((x : ℂ) + (rSeq n : ℂ) * Complex.I)) fun x hx => by
              rw [Set.uIoc_of_le (by linarith)] at hx
              refine hbox_pt _ ?_ ?_ (by simp; linarith [hx.2])
              · have h' := Complex.abs_im_le_norm ((x : ℂ) + (rSeq n : ℂ) * Complex.I)
                have him : ((x : ℂ) + (rSeq n : ℂ) * Complex.I).im = rSeq n := by simp
                rw [him, abs_of_pos hrp] at h'; exact h'
              · have hxabs : |x| ≤ rSeq n := abs_le.mpr ⟨hx.1.le, hx.2⟩
                calc ‖(x : ℂ) + (rSeq n : ℂ) * Complex.I‖
                    ≤ ‖(x : ℂ)‖ + ‖(rSeq n : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = |x| + rSeq n := by simp [abs_of_pos hrp]
                  _ ≤ 2 * rSeq n := by linarith
          simpa [sub_neg_eq_add, two_mul, abs_of_pos (add_pos hrp hrp)] using h
        have h4 : ‖∫ y in (0 : ℝ)..(rSeq n), wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            B * rSeq n := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := rSeq n) (C := B)
            (f := fun y : ℝ => wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
              rw [Set.uIoc_of_le hrp.le] at hy
              refine hbox_pt _ ?_ ?_ (by simp; linarith)
              · have h' := Complex.abs_re_le_norm ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)
                have hre : ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -rSeq n := by simp
                rw [hre, abs_neg, abs_of_pos hrp] at h'; exact h'
              · calc ‖(-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
                    ≤ ‖(-(rSeq n : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = rSeq n + y := by simp [abs_of_pos hrp, abs_of_pos hy.1]
                  _ ≤ 2 * rSeq n := by linarith [hy.2]
          simpa [sub_zero, abs_of_pos hrp] using h
        have h5' : ‖∫ y in (-rSeq n)..(0 : ℝ), wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            B * rSeq n := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -rSeq n) (b := 0) (C := B)
            (f := fun y : ℝ => wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
              rw [Set.uIoc_of_le (by linarith)] at hy
              refine hbox_pt _ ?_ ?_ (by simp; linarith)
              · have h' := Complex.abs_re_le_norm ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)
                have hre : ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -rSeq n := by simp
                rw [hre, abs_neg, abs_of_pos hrp] at h'; exact h'
              · have hyabs : |y| ≤ rSeq n := abs_le.mpr ⟨hy.1.le, by linarith [hy.2]⟩
                calc ‖(-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
                    ≤ ‖(-(rSeq n : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
                  _ = rSeq n + |y| := by simp [abs_of_pos hrp]
                  _ ≤ 2 * rSeq n := by linarith
          simpa [zero_sub, abs_neg, abs_of_pos hrp] using h
        unfold squareHankelBox
        have htri : ‖(∫ x in (-rSeq n)..(rSeq n), wIntegrand z ((x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-rSeq n)..(rSeq n), wIntegrand z ((rSeq n : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ x in (-rSeq n)..(rSeq n), wIntegrand z ((x : ℂ) + (rSeq n : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (0 : ℝ)..(rSeq n), wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-rSeq n)..(0 : ℝ), wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
            B * (8 * rSeq n) := by
          set t1 := ∫ x in (-rSeq n)..(rSeq n), wIntegrand z ((x : ℂ) + ((-rSeq n : ℝ) : ℂ) * Complex.I)
          set t2 := ∫ y in (-rSeq n)..(rSeq n), wIntegrand z ((rSeq n : ℂ) + (y : ℂ) * Complex.I)
          set t3 := ∫ x in (-rSeq n)..(rSeq n), wIntegrand z ((x : ℂ) + (rSeq n : ℂ) * Complex.I)
          set t4 := ∫ y in (0 : ℝ)..(rSeq n), wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          set t5 := ∫ y in (-rSeq n)..(0 : ℝ), wIntegrand z ((-(rSeq n : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          have ha : ‖t1 + Complex.I * t2 - t3 - Complex.I * t4 - Complex.I * t5‖ ≤
              ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := by
            have e1 := norm_sub_le (t1 + Complex.I * t2 - t3 - Complex.I * t4) (Complex.I * t5)
            have e2 := norm_sub_le (t1 + Complex.I * t2 - t3) (Complex.I * t4)
            have e3 := norm_sub_le (t1 + Complex.I * t2) t3
            have e4 := norm_add_le t1 (Complex.I * t2)
            simp only [norm_mul, Complex.norm_I, one_mul] at e1 e2 e4
            linarith
          linarith
        have hpow_comb : (rSeq n) ^ (-z.re) * rSeq n = (rSeq n) ^ (1 - z.re) := by
          rw [show (1 : ℝ) - z.re = -z.re + 1 by ring, Real.rpow_add hrp, Real.rpow_one]
        calc _ ≤ B * (8 * rSeq n) := htri
          _ = C_b * ((rSeq n) ^ (-z.re) * rSeq n) := by dsimp only [B, C_b]; ring
          _ = C_b * (rSeq n) ^ (1 - z.re) := by rw [hpow_comb]
      have hpow_lim : Filter.Tendsto (fun n : ℕ => C_b * (rSeq n) ^ (1 - z.re)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (rSeq n) ^ (1 - z.re)) Filter.atTop (nhds ((0 : ℝ) ^ (1 - z.re))) :=
          (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp hr_lim
        rw [Real.zero_rpow (by linarith)] at h1
        simpa using h1.const_mul C_b
      exact squeeze_zero (fun _ => norm_nonneg _) hbd hpow_lim
    -- Also `hankelCut (rSeq n) z → (2 * π * I) * (Complex.Gamma z)⁻¹`
    have h1mz_re : 0 < (1 - z).re := by simp; linarith
    have hGamma_int : IntegrableOn (fun u : ℝ => Complex.exp (-z * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)))
        (Set.Ioi 0) := by
      have h1 := Complex.GammaIntegral_convergent h1mz_re
      refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
      dsimp only
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      rw [Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hu_pos.ne' : (u : ℂ) ≠ 0),
        ← Complex.ofReal_log hu_pos.le, mul_comm (Complex.exp (-(u : ℂ)))]
      congr 2; ring
    have hcut_lim : Filter.Tendsto (fun n : ℕ => hankelCut (rSeq n) z) Filter.atTop
        (nhds ((Complex.exp (z * (Real.pi * Complex.I)) - Complex.exp (-z * (Real.pi * Complex.I))) *
          Complex.Gamma (1 - z))) := by
      rw [Complex.Gamma_eq_integral h1mz_re]
      unfold hankelCut Complex.GammaIntegral
      refine tendsto_const_nhds.mul ?_
      let g : ℝ → ℂ := fun u => Complex.exp (-z * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))
      have hGeq : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (1 - z - 1)) =
          ∫ u in Set.Ioi (0 : ℝ), g u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        dsimp only [g]
        rw [Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hu_pos.ne' : (u : ℂ) ≠ 0),
          ← Complex.ofReal_log hu_pos.le, mul_comm (Complex.exp (-(u : ℂ)))]
        congr 2; ring
      rw [hGeq]
      change Filter.Tendsto (fun n : ℕ => ∫ u in Set.Ioi (rSeq n), g u) Filter.atTop (nhds (∫ u in Set.Ioi 0, g u))
      have hrew : ∀ n : ℕ, (∫ u in Set.Ioi (rSeq n), g u) =
          ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (rSeq n)).indicator g u := fun n => by
        rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (hr_pos n).le]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun u => ‖g u‖)
        (fun n => (hGamma_int.indicator measurableSet_Ioi).aestronglyMeasurable) hGamma_int.norm
        (fun n => Filter.Eventually.of_forall fun u => by
          by_cases hu : u ∈ Set.Ioi (rSeq n) <;> simp [Set.indicator, hu, norm_nonneg]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hev : ∀ᶠ n : ℕ in Filter.atTop, rSeq n < u := hr_lim.eventually (Iio_mem_nhds hu_pos)
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn g).symm)
    have hsum_lim := hcut_lim.add hbox_lim
    rw [add_zero] at hsum_lim
    have hconst_lim : Filter.Tendsto (fun n : ℕ => hankelCut (rSeq n) z + squareHankelBox (rSeq n) z)
        Filter.atTop (nhds (hankelCut 1 z + squareHankelBox 1 z)) :=
      tendsto_const_nhds.congr fun n => (squareHankel_const z (hr_pos n) (hr_lt1 n)).symm
    have heq_val := tendsto_nhds_unique hconst_lim hsum_lim
    dsimp only [sqRecip]
    rw [heq_val]
    have hsin_eq : Complex.exp (z * (Real.pi * Complex.I)) - Complex.exp (-z * (Real.pi * Complex.I)) =
        2 * Complex.I * Complex.sin ((Real.pi : ℂ) * z) := by
      rw [Complex.sin, show (Real.pi : ℂ) * z * Complex.I = z * ((Real.pi : ℂ) * Complex.I) by ring,
        show -((Real.pi : ℂ) * z) * Complex.I = -z * ((Real.pi : ℂ) * Complex.I) by ring]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (Complex.exp (z * ((Real.pi : ℂ) * Complex.I)) -
        Complex.exp (-z * ((Real.pi : ℂ) * Complex.I))) * hI2
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hdiv_eq : 2 * Complex.I * Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 - z) /
        (2 * (Real.pi : ℂ) * Complex.I) =
        (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) * Complex.Gamma (1 - z) := by
      field_simp [hpi_ne, Complex.I_ne_zero]
    rw [hsin_eq, hdiv_eq]
    by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
    · obtain ⟨m, rfl⟩ := hneg
      rw [Complex.Gamma_neg_nat_eq_zero m, inv_zero]
      have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
        rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
      rw [hsin, zero_div, zero_mul]
    · push Not at hneg
      have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hneg
      have hG1mz_ne : Complex.Gamma (1 - z) ≠ 0 :=
        Complex.Gamma_ne_zero fun m h0 => by have := congrArg Complex.re h0; simp at this; linarith
      have hrefl := Complex.Gamma_mul_Gamma_one_sub z
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
        intro h0; rw [h0, div_zero] at hrefl
        exact mul_ne_zero hGz_ne hG1mz_ne hrefl
      have h1 : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) = (Real.pi : ℂ) := by
        rw [hrefl, div_mul_cancel₀ _ hsin_ne]
      field_simp [hGz_ne, hpi_ne]
      linear_combination h1
  -- Step 3: Identity theorem on `ℂ`!
  have ha1 : AnalyticOnNhd ℂ sqRecip Set.univ := fun z _ => hsq_diff.analyticAt z
  have ha2 : AnalyticOnNhd ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) Set.univ := fun z _ =>
    differentiable_inv_Gamma.analyticAt z
  have hev : sqRecip =ᶠ[𝓝 (-1 : ℂ)] (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
    filter_upwards [(isOpen_lt Complex.continuous_re (continuous_const (y := (0 : ℝ)))).mem_nhds
      (by simp : (-1 : ℂ).re < 0)] with z hz
    exact hneg_eq z hz
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 isPreconnected_univ (Set.mem_univ (-1)) hev
    (Set.mem_univ ξ)

end
end KcOmegaSD
