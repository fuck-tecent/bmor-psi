import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Zeta.RiemannZetaRiemannHypothesis

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.ZetaBounds in Goldbach-Proofs, revision a072e191a. -/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-! ### Auxiliary lemmas -/

/-- A complex number with nonzero imaginary part is not `1`. -/
lemma zb_ne_one_of_abs_im_pos {z : ℂ} (h : 0 < |z.im|) : z ≠ 1 := by
  intro h1
  rw [h1] at h
  simp at h

/-- A function continuous at every point of the compact set
`{a ≤ re ≤ b, c ≤ |im| ≤ d}` is bounded there. -/
lemma zb_exists_bound_on_absbox {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → c ≤ |z.im| → |z.im| ≤ d → ContinuousAt f z) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → c ≤ |z.im| → |z.im| ≤ d → ‖f z‖ ≤ M := by
  have hbig : IsCompact (Set.Icc a b ×ℂ Set.Icc (-d) d) := isCompact_Icc.reProdIm isCompact_Icc
  have hclosed : IsClosed {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ |z.im| ∧ |z.im| ≤ d} := by
    have h1 : IsClosed {z : ℂ | a ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ b} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | c ≤ |z.im|} :=
      isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)
    have h4 : IsClosed {z : ℂ | |z.im| ≤ d} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK : IsCompact {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ |z.im| ∧ |z.im| ≤ d} := by
    refine hbig.of_isClosed_subset hclosed ?_
    intro z hz
    rw [Complex.mem_reProdIm]
    exact ⟨⟨hz.1, hz.2.1⟩, abs_le.mp hz.2.2.2⟩
  have hcont : ContinuousOn f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ |z.im| ∧ |z.im| ≤ d} := by
    intro z hz
    exact (hf z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨|M| + 1, by positivity, fun z h1 h2 h3 h4 => ?_⟩
  have := hM z ⟨h1, h2, h3, h4⟩
  linarith [le_abs_self M]

/-- Cauchy estimate transfer: a polynomial bound for `f` in a slightly larger region
gives the same kind of bound for `deriv f`. -/
lemma zb_deriv_strip_bound {f : ℂ → ℂ} {δ τ₁ ε C : ℝ} (hδ : 0 < δ) (hτ : 0 < τ₁) (hε : 0 < ε)
    (hC : 0 < C)
    (hd : ∀ z : ℂ, 1 / 2 + δ / 2 ≤ z.re → τ₁ / 2 ≤ |z.im| → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, 1 / 2 + δ / 2 ≤ z.re → τ₁ / 2 ≤ |z.im| → ‖f z‖ ≤ C * (1 + |z.im|) ^ ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → τ₁ ≤ |s.im| →
      ‖deriv f s‖ ≤ C' * (1 + |s.im|) ^ ε := by
  have hmin : 0 < min δ τ₁ := lt_min hδ hτ
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = min δ τ₁ / 2 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hRδ : R ≤ δ / 2 := by
    have := min_le_left δ τ₁
    rw [hRdef]; linarith
  have hRτ : R ≤ τ₁ / 2 := by
    have := min_le_right δ τ₁
    rw [hRdef]; linarith
  refine ⟨C * (1 + R) ^ ε / R, by positivity, fun s hs1 hs2 => ?_⟩
  have hball : ∀ z ∈ Metric.closedBall s R,
      1 / 2 + δ / 2 ≤ z.re ∧ τ₁ / 2 ≤ |z.im| ∧ |z.im| ≤ |s.im| + R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 : |(z - s).re| ≤ R := (Complex.abs_re_le_norm _).trans hz
    have h2 : |(z - s).im| ≤ R := (Complex.abs_im_le_norm _).trans hz
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    have h1' := abs_le.mp h1
    refine ⟨by linarith, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub s.im z.im
      rw [abs_sub_comm] at this
      linarith
    · have := abs_sub_abs_le_abs_sub z.im s.im
      linarith
  have hdc : DiffContOnCl ℂ f (Metric.ball s R) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' := hball z (Metric.closure_ball_subset_closedBall hz)
    exact (hd z hz'.1 hz'.2.1).differentiableWithinAt
  have hsph : ∀ z ∈ Metric.sphere s R, ‖f z‖ ≤ C * ((1 + R) ^ ε * (1 + |s.im|) ^ ε) := by
    intro z hz
    have hz' := hball z (Metric.sphere_subset_closedBall hz)
    refine (hb z hz'.1 hz'.2.1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have hs0 : 0 ≤ |s.im| := abs_nonneg _
    have hz0 : 0 ≤ |z.im| := abs_nonneg _
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    nlinarith [mul_nonneg hR.le hs0, hz'.2.2]
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc hsph
  calc ‖deriv f s‖ ≤ C * ((1 + R) ^ ε * (1 + |s.im|) ^ ε) / R := hcauchy
    _ = C * (1 + R) ^ ε / R * (1 + |s.im|) ^ ε := by ring

/-! ### Interface statements -/

theorem zeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro h0
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre : s.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hhalf := hRH s h0 htriv hs1
  linarith

theorem Zl_conj (s : ℂ) : Zl ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Zl s) := by
  have hfun : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext z
    simp [riemannZeta_conj]
  have hd : deriv riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv riemannZeta s) := by
    have h := congrFun (deriv_conj_conj (f := riemannZeta)) ((starRingEnd ℂ) s)
    rw [hfun] at h
    simpa using h
  unfold Zl
  rw [hd, riemannZeta_conj, map_div₀]

/-- The logarithmic derivative of zeta is differentiable away from the pole and the zeros. -/
lemma Zl_differentiableAt_of_ne {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ Zl s := by
  have han : AnalyticAt ℂ riemannZeta s :=
    differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hs1)
  exact han.deriv.differentiableAt.div han.differentiableAt hz

theorem Zl_differentiableAt (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ Zl s :=
  Zl_differentiableAt_of_ne hs1 (zeta_ne_zero_of_RH hRH hs hs1)

theorem zeta_strip_bound (hRH : RiemannHypothesis) {δ τ₁ ε : ℝ} (hδ : 0 < δ) (hτ : 0 < τ₁)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → τ₁ ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ ε ∧ ‖(riemannZeta s)⁻¹‖ ≤ C * (1 + |s.im|) ^ ε := by
  have hRHp : GLRAnt.RiemannZeta.RiemannHypothesisProp :=
    GLRAnt.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨C₁, hC₁, hb₁⟩ :=
    GLRAnt.RiemannZeta.riemannZeta_and_inv_bounds_of_riemannHypothesisProp hRHp
      (σ₀ := 1 / 2 + δ) (ε := ε) (by linarith) hε
  have hne : ∀ z : ℂ, τ₁ ≤ |z.im| → z ≠ 1 := fun z hz =>
    zb_ne_one_of_abs_im_pos (lt_of_lt_of_le hτ hz)
  obtain ⟨M₁, hM₁, hbM₁⟩ := zb_exists_bound_on_absbox (f := riemannZeta)
    (a := 1 / 2 + δ) (b := 2) (c := τ₁) (d := 4)
    (fun z _ _ h3 _ => (differentiableAt_riemannZeta (hne z h3)).continuousAt)
  obtain ⟨M₂, hM₂, hbM₂⟩ := zb_exists_bound_on_absbox (f := fun z => (riemannZeta z)⁻¹)
    (a := 1 / 2 + δ) (b := 2) (c := τ₁) (d := 4)
    (fun z h1 _ h3 _ => ((differentiableAt_riemannZeta (hne z h3)).continuousAt).inv₀
      (zeta_ne_zero_of_RH hRH (by linarith) (hne z h3)))
  have h2ε : (0 : ℝ) < 2 ^ ε := by positivity
  refine ⟨C₁ * 2 ^ ε + M₁ + M₂ + 2, by positivity, fun s hs1 hs2 => ?_⟩
  have hs0 : 0 ≤ |s.im| := abs_nonneg _
  have hP1 : (1 : ℝ) ≤ (1 + |s.im|) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hP : 0 ≤ (1 + |s.im|) ^ ε := by positivity
  have key : ∀ x K : ℝ, x ≤ K * (1 + |s.im|) ^ ε → K ≤ C₁ * 2 ^ ε + M₁ + M₂ + 2 →
      x ≤ (C₁ * 2 ^ ε + M₁ + M₂ + 2) * (1 + |s.im|) ^ ε :=
    fun x K h1 h2 => h1.trans (mul_le_mul_of_nonneg_right h2 hP)
  have hC₁2 : 0 < C₁ * 2 ^ ε := by positivity
  rcases le_or_gt 4 |s.im| with h4 | h4
  · have hlib := hb₁ hs1 h4
    rw [Complex.re_add_im] at hlib
    have hpow2 : (|s.im| + 2) ^ ε ≤ 2 ^ ε * (1 + |s.im|) ^ ε := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le
    have hle : C₁ * (|s.im| + 2) ^ ε ≤ C₁ * 2 ^ ε * (1 + |s.im|) ^ ε := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow2 hC₁.le
    refine ⟨key _ _ (hlib.1.trans hle) (by linarith), ?_⟩
    rw [norm_inv]
    exact key _ _ (hlib.2.trans hle) (by linarith)
  · rcases le_or_gt s.re 2 with h2 | h2
    · have ha := hbM₁ s hs1 h2 hs2 h4.le
      have hb := hbM₂ s hs1 h2 hs2 h4.le
      refine ⟨key _ M₁ ?_ (by linarith), key _ M₂ ?_ (by linarith)⟩
      · nlinarith
      · nlinarith
    · have ha := GLRAnt.RiemannZeta.norm_riemannZeta_le_of_one_lt_re
        (σ := s.re) (by linarith) s.im
      have hb := GLRAnt.RiemannZeta.inv_norm_riemannZeta_le_of_one_lt_re
        (σ := s.re) (by linarith) s.im
      rw [Complex.re_add_im] at ha hb
      have hfrac : s.re / (s.re - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      refine ⟨key _ 2 ?_ (by linarith), ?_⟩
      · nlinarith
      · rw [norm_inv]
        refine key _ 2 ?_ (by linarith)
        nlinarith

/-- Polynomial bound for the logarithmic derivative alone. -/
lemma Zl_norm_strip_bound (hRH : RiemannHypothesis) {δ τ₁ ε : ℝ} (hδ : 0 < δ) (hτ : 0 < τ₁)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → τ₁ ≤ |s.im| →
      ‖Zl s‖ ≤ C * (1 + |s.im|) ^ ε := by
  obtain ⟨C₀, hC₀, h₀⟩ := zeta_strip_bound hRH (half_pos hδ) (half_pos hτ) (half_pos hε)
  obtain ⟨C₁, hC₁, h₁⟩ := zb_deriv_strip_bound (f := riemannZeta) hδ hτ (half_pos hε) hC₀
    (fun z _ hz2 => differentiableAt_riemannZeta
      (zb_ne_one_of_abs_im_pos (lt_of_lt_of_le (half_pos hτ) hz2)))
    (fun z hz1 hz2 => (h₀ z hz1 hz2).1)
  refine ⟨C₁ * C₀, by positivity, fun s hs1 hs2 => ?_⟩
  have hs0 : 0 ≤ |s.im| := abs_nonneg _
  have ha := h₁ s hs1 hs2
  have hb := (h₀ s (by linarith) (by linarith)).2
  have hpow : (1 + |s.im|) ^ ε = (1 + |s.im|) ^ (ε / 2) * (1 + |s.im|) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  unfold Zl
  rw [div_eq_mul_inv, norm_mul, hpow]
  calc ‖deriv riemannZeta s‖ * ‖(riemannZeta s)⁻¹‖
      ≤ (C₁ * (1 + |s.im|) ^ (ε / 2)) * (C₀ * (1 + |s.im|) ^ (ε / 2)) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ = C₁ * C₀ * ((1 + |s.im|) ^ (ε / 2) * (1 + |s.im|) ^ (ε / 2)) := by ring

theorem Zl_strip_bound (hRH : RiemannHypothesis) {δ τ₁ ε : ℝ} (hδ : 0 < δ) (hτ : 0 < τ₁)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → τ₁ ≤ |s.im| →
      ‖Zl s‖ ≤ C * (1 + |s.im|) ^ ε ∧ ‖deriv Zl s‖ ≤ C * (1 + |s.im|) ^ ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := Zl_norm_strip_bound hRH hδ hτ hε
  obtain ⟨C₂, hC₂, h₂⟩ := Zl_norm_strip_bound hRH (half_pos hδ) (half_pos hτ) hε
  obtain ⟨C₃, hC₃, h₃⟩ := zb_deriv_strip_bound (f := Zl) hδ hτ hε hC₂
    (fun z hz1 hz2 => Zl_differentiableAt hRH (by linarith)
      (zb_ne_one_of_abs_im_pos (lt_of_lt_of_le (half_pos hτ) hz2)))
    (fun z hz1 hz2 => h₂ z hz1 hz2)
  refine ⟨C₁ + C₃, by positivity, fun s hs1 hs2 => ?_⟩
  have hP : 0 ≤ (1 + |s.im|) ^ ε := by positivity
  refine ⟨(h₁ s hs1 hs2).trans ?_, (h₃ s hs1 hs2).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hP
  · exact mul_le_mul_of_nonneg_right (by linarith) hP

theorem Zl_line_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    Continuous fun t : ℝ => Zl ((d : ℂ) + (t : ℂ) * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : ((d : ℂ) + (t : ℂ) * I).re = d := by simp
  have hne : (d : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hre, Complex.one_re] at h'
    linarith
  have hdiff : DifferentiableAt ℂ Zl ((d : ℂ) + (t : ℂ) * I) :=
    Zl_differentiableAt hRH (by rw [hre]; exact hd) hne
  have hlin : ContinuousAt (fun t : ℝ => (d : ℂ) + (t : ℂ) * I) t := by fun_prop
  exact ContinuousAt.comp (g := Zl) hdiff.continuousAt hlin

theorem Zl_line_bound (hRH : RiemannHypothesis) {d ε : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := Zl_strip_bound hRH (δ := d - 1 / 2) (τ₁ := 1) (ε := ε)
    (by linarith) one_pos hε
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Zl_line_continuous hRH hd hd1).continuousOn
  refine ⟨C₁ + |M| + 1, by positivity, fun t => ?_⟩
  have ht0 : 0 ≤ |t| := abs_nonneg _
  have hP1 : (1 : ℝ) ≤ (1 + |t|) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hre : ((d : ℂ) + (t : ℂ) * I).re = d := by simp
  have him : ((d : ℂ) + (t : ℂ) * I).im = t := by simp
  rcases le_or_gt 1 |t| with ht | ht
  · have hb := (h₁ ((d : ℂ) + (t : ℂ) * I) (by rw [hre]; linarith) (by rw [him]; exact ht)).1
    rw [him] at hb
    refine hb.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [abs_nonneg M]
  · have hb := hM t ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
    calc ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ ≤ M := hb
      _ ≤ (C₁ + |M| + 1) * 1 := by linarith [le_abs_self M]
      _ ≤ (C₁ + |M| + 1) * (1 + |t|) ^ ε := mul_le_mul_of_nonneg_left hP1 (by positivity)

/-- The regular part `-zeta'/zeta(s) - 1/(s-1)`, defined through the entire function
`riemannZeta₁ s = (s - 1) * zeta s`. -/
def Greg (s : ℂ) : ℂ := -(deriv riemannZeta₁ s / riemannZeta₁ s)

theorem Greg_eq {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    Greg s = -Zl s - 1 / (s - 1) := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero_of_ne hs1
  have hz := riemannZeta_eq_inv_sub_mul hs1
  have hdz := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1
  have h1 : riemannZeta₁ s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz
    exact hζ hz
  unfold Greg Zl
  rw [hdz, hz]
  field_simp
  ring

/-- Under RH the entire function `riemannZeta₁` has no zeros to the right of the critical line. -/
lemma riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, riemannZeta₁_one]
    exact one_ne_zero
  · have hz := riemannZeta_eq_inv_sub_mul hs1
    intro h
    rw [h, mul_zero] at hz
    exact zeta_ne_zero_of_RH hRH hs hs1 hz

theorem Greg_differentiableOn (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ Greg {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have h1 : DifferentiableAt ℂ (deriv riemannZeta₁) s :=
    differentiable_riemannZeta₁.deriv.differentiableAt
  have h2 : DifferentiableAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁.differentiableAt
  have h3 : DifferentiableAt ℂ (fun s : ℂ => -(deriv riemannZeta₁ s / riemannZeta₁ s)) s :=
    (h1.div h2 (riemannZeta₁_ne_zero_of_RH hRH hs)).neg
  exact h3.differentiableWithinAt

theorem Greg_strip_bound (hRH : RiemannHypothesis) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖Greg s‖ ≤ C * (1 + |s.im|) ^ ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := Zl_strip_bound hRH hδ one_pos hε
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨M, hM, hbM⟩ := zb_exists_bound_on_absbox (f := Greg)
    (a := 1 / 2 + δ) (b := 3) (c := 0) (d := 1)
    (fun z hz1 _ _ _ => ((Greg_differentiableOn hRH).differentiableAt
      (hopen.mem_nhds (show 1 / 2 < z.re by linarith))).continuousAt)
  refine ⟨C₁ + M + 1, by positivity, fun s hs1 hs3 => ?_⟩
  have hs0 : 0 ≤ |s.im| := abs_nonneg _
  have hP1 : (1 : ℝ) ≤ (1 + |s.im|) ^ ε := Real.one_le_rpow (by linarith) hε.le
  rcases le_or_gt 1 |s.im| with ht | ht
  · have hne : s ≠ 1 := zb_ne_one_of_abs_im_pos (by linarith)
    have hz : riemannZeta s ≠ 0 := zeta_ne_zero_of_RH hRH (by linarith) hne
    rw [Greg_eq hne hz]
    have hZ := (h₁ s hs1 ht).1
    have hinv : ‖1 / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hge : 1 ≤ ‖s - 1‖ := by
        have h := Complex.abs_im_le_norm (s - 1)
        rw [Complex.sub_im, Complex.one_im, sub_zero] at h
        linarith
      exact div_le_one_of_le₀ hge (norm_nonneg _)
    calc ‖-Zl s - 1 / (s - 1)‖ ≤ ‖-Zl s‖ + ‖1 / (s - 1)‖ := norm_sub_le _ _
      _ ≤ C₁ * (1 + |s.im|) ^ ε + 1 := by rw [norm_neg]; linarith
      _ ≤ C₁ * (1 + |s.im|) ^ ε + (M + 1) * (1 + |s.im|) ^ ε := by nlinarith
      _ = (C₁ + M + 1) * (1 + |s.im|) ^ ε := by ring
  · have hb := hbM s hs1 hs3 hs0 ht.le
    calc ‖Greg s‖ ≤ M := hb
      _ ≤ (C₁ + M + 1) * 1 := by linarith
      _ ≤ (C₁ + M + 1) * (1 + |s.im|) ^ ε := mul_le_mul_of_nonneg_left hP1 (by positivity)

end

end GouLegendre
