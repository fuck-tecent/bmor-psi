import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects

/-!
Family TOOLS: complex-analysis tool shared by the Mellin and main-term families.
-/

namespace GouB2

open MeasureTheory Set Filter

/-! ### Elementary pieces for `vertical_shift_pole` -/

theorem vsp_far_bound {δ bb N y : ℝ} (hδ : 0 < δ) (h1 : δ ≤ N) (h2 : |y| ≤ N + |bb|) :
    δ / (1 + δ + |bb|) * (1 + |y|) ≤ N := by
  have hpos : 0 < 1 + δ + |bb| := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have e1 := mul_le_mul_of_nonneg_left h2 hδ.le
  have e2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg bb)
  nlinarith

theorem vsp_integrable_of_decay {f : ℝ → ℂ} (hc : Continuous f) {K : ℝ}
    (hK : ∀ y, ‖f y‖ ≤ K / (1 + |y|) ^ 2) : Integrable f := by
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hK 0)
    simpa using h
  refine (integrable_inv_one_add_sq.const_mul K).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (hK y).trans ?_)
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h2 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  exact inv_anti₀ h1 h2

theorem vsp_lorentz {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => 2 * c / (c ^ 2 + u ^ 2)) ∧
      ∫ u : ℝ, 2 * c / (c ^ 2 + u ^ 2) = 2 * Real.pi := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (1 + x ^ 2)⁻¹ := ⟨_, rfl⟩
  have hgi : Integrable g := by
    rw [hg]
    exact integrable_inv_one_add_sq
  have hgv : ∫ x : ℝ, g x = Real.pi := by
    rw [hg]
    exact integral_univ_inv_one_add_sq
  have hc0 : c ≠ 0 := hc.ne'
  have heq : (fun u : ℝ => 2 * c / (c ^ 2 + u ^ 2)) = fun u : ℝ => (2 / c) * g (c⁻¹ * u) := by
    funext u
    have hcu : c ^ 2 + u ^ 2 ≠ 0 := by
      have : 0 < c * c := mul_pos hc hc
      nlinarith [sq_nonneg u]
    have e : 1 + (c⁻¹ * u) ^ 2 = (c ^ 2 + u ^ 2) / c ^ 2 := by
      field_simp
    rw [hg]
    simp only
    rw [e, inv_div]
    field_simp
  have hint : Integrable (fun u : ℝ => g (c⁻¹ * u)) := hgi.comp_mul_left' (inv_ne_zero hc0)
  refine ⟨by rw [heq]; exact hint.const_mul _, ?_⟩
  rw [heq, MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left g c⁻¹, hgv,
    inv_inv, abs_of_pos hc, smul_eq_mul]
  field_simp

theorem vsp_pair {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    1 / ((c : ℂ) + (u : ℂ) * Complex.I) + 1 / ((c : ℂ) - (u : ℂ) * Complex.I) =
      ((2 * c / (c ^ 2 + u ^ 2) : ℝ) : ℂ) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : (c : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    exact hc h'
  have h2 : (c : ℂ) - (u : ℂ) * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    exact hc h'
  have h3r : (0 : ℝ) < c ^ 2 + u ^ 2 := by
    have : 0 < c * c := mul_self_pos.mpr hc
    nlinarith [sq_nonneg u]
  have h3 : (c : ℂ) ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h3r.ne'
  push_cast
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  linear_combination (2 * (c : ℂ) * (u : ℂ) ^ 2) * hI

/-- Difference of two simple poles restricted to a vertical line. -/
noncomputable def vspPsi (c d : ℝ) (u : ℝ) : ℂ :=
  1 / ((c : ℂ) + (u : ℂ) * Complex.I) - 1 / ((d : ℂ) + (u : ℂ) * Complex.I)

theorem vspPsi_sym {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    vspPsi a (-a) u = ((2 * a / (a ^ 2 + u ^ 2) : ℝ) : ℂ) := by
  rw [← vsp_pair ha u]
  unfold vspPsi
  have e : ((-a : ℝ) : ℂ) + (u : ℂ) * Complex.I = -((a : ℂ) - (u : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, div_neg, sub_neg_eq_add]

theorem vspPsi_right_integral {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, vspPsi a (-a) u = 2 * (Real.pi : ℂ) := by
  simp_rw [vspPsi_sym ha.ne']
  rw [integral_complex_ofReal, (vsp_lorentz ha).2, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem vspPsi_refl {a₁ d : ℝ} (ha : 0 < a₁) (hd : 0 < d) (u : ℝ) :
    vspPsi (-a₁) (-d) u + vspPsi (-a₁) (-d) (-u) =
      ((-(2 * a₁ / (a₁ ^ 2 + u ^ 2)) + 2 * d / (d ^ 2 + u ^ 2) : ℝ) : ℂ) := by
  have p1 := vsp_pair (neg_ne_zero.mpr ha.ne') u
  have p2 := vsp_pair (neg_ne_zero.mpr hd.ne') u
  have e1 : (2 * (-a₁) / ((-a₁) ^ 2 + u ^ 2) : ℝ) = -(2 * a₁ / (a₁ ^ 2 + u ^ 2)) := by
    rw [neg_sq]
    ring
  have e2 : (2 * (-d) / ((-d) ^ 2 + u ^ 2) : ℝ) = -(2 * d / (d ^ 2 + u ^ 2)) := by
    rw [neg_sq]
    ring
  rw [e1] at p1
  rw [e2] at p2
  unfold vspPsi
  push_cast at p1 p2 ⊢
  linear_combination p1 - p2

theorem vspPsi_left_integral {a₁ d : ℝ} (ha : 0 < a₁) (hd : 0 < d)
    (hint : Integrable (vspPsi (-a₁) (-d))) : ∫ u : ℝ, vspPsi (-a₁) (-d) u = 0 := by
  have h1 := vsp_lorentz ha
  have h2 := vsp_lorentz hd
  have hneg : Integrable (fun u : ℝ => -(2 * a₁ / (a₁ ^ 2 + u ^ 2))) := h1.1.neg
  have hsum : ∫ u : ℝ, (vspPsi (-a₁) (-d) u + vspPsi (-a₁) (-d) (-u)) = 0 := by
    simp_rw [vspPsi_refl ha hd]
    rw [integral_complex_ofReal, integral_add hneg h2.1, integral_neg, h1.2, h2.2]
    simp
  have hr : ∫ u : ℝ, vspPsi (-a₁) (-d) (-u) = ∫ u : ℝ, vspPsi (-a₁) (-d) u :=
    integral_neg_eq_self (vspPsi (-a₁) (-d)) volume
  rw [integral_add hint hint.comp_neg, hr] at hsum
  have h3 : (2 : ℂ) * ∫ u : ℝ, vspPsi (-a₁) (-d) u = 0 := by
    rw [two_mul]
    exact hsum
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- `1/(z-p) - 1/(z-p')`. -/
noncomputable def vspPhi (p p' : ℂ) (z : ℂ) : ℂ := 1 / (z - p) - 1 / (z - p')

theorem vspPhi_line (p p' : ℂ) (hp : p'.im = p.im) (σ y : ℝ) :
    vspPhi p p' ((σ : ℂ) + (y : ℂ) * Complex.I) =
      vspPsi (σ - p.re) (σ - p'.re) (y - p.im) := by
  have e1 : (σ : ℂ) + (y : ℂ) * Complex.I - p =
      ((σ - p.re : ℝ) : ℂ) + ((y - p.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have e2 : (σ : ℂ) + (y : ℂ) * Complex.I - p' =
      ((σ - p'.re : ℝ) : ℂ) + ((y - p.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hp]
  unfold vspPhi vspPsi
  rw [e1, e2]

set_option maxHeartbeats 1000000 in
/-- Shift of a vertical line across one simple pole: for `G` holomorphic on the closed strip
`σ₁ ≤ Re z ≤ σ₂` with `|G z| ≤ C/(1+|Im z|)`, the line integrals of `G z/(z-p)` differ by `2 π G p`.
Used for every contour shift of Section 3 (Lemma 2.2, proof of (3.12)); with `G p = 0` it is the
pole-free shift. Proof: Cauchy on rectangles (Mathlib `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
applied to `dslope G p`, plus the explicit rectangle integral of `1/(z-p)`), then height to infinity. -/
theorem vertical_shift_pole (G : ℂ → ℂ) (p : ℂ) (σ₁ σ₂ C : ℝ)
    (h1 : σ₁ < p.re) (h2 : p.re < σ₂)
    (hG : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖G z‖ ≤ C / (1 + |z.im|)) :
    (∫ y : ℝ, G ((σ₂ : ℂ) + (y : ℂ) * Complex.I) / ((σ₂ : ℂ) + (y : ℂ) * Complex.I - p)) -
      (∫ y : ℝ, G ((σ₁ : ℂ) + (y : ℂ) * Complex.I) / ((σ₁ : ℂ) + (y : ℂ) * Complex.I - p)) =
      2 * (Real.pi : ℂ) * G p := by
  have hle : σ₁ ≤ σ₂ := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = σ₂ - p.re := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; linarith
  obtain ⟨a₁, ha₁_def⟩ : ∃ a₁ : ℝ, a₁ = p.re - σ₁ := ⟨_, rfl⟩
  have ha₁ : 0 < a₁ := by rw [ha₁_def]; linarith
  obtain ⟨p', hp'⟩ : ∃ p' : ℂ, p' = p + ((2 * a : ℝ) : ℂ) := ⟨_, rfl⟩
  have hp're : p'.re = p.re + 2 * a := by rw [hp']; simp
  have hp'im : p'.im = p.im := by rw [hp']; simp
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min (min a₁ a) 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; exact lt_min (lt_min ha₁ ha) one_pos
  have hδa₁ : δ ≤ a₁ := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by rw [hδ_def]; exact min_le_right _ _
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = δ / (1 + δ + |p.im|) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκ_def]; positivity
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb p h1.le h2.le)
    have hpos : (0 : ℝ) < 1 + |p.im| := by positivity
    have h' := mul_nonneg h hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at h'
  -- distances to the two poles
  have hdp' : ∀ z : ℂ, z.re ≤ σ₂ → κ * (1 + |z.im|) ≤ ‖z - p'‖ := by
    intro z hz
    rw [hκ_def]
    refine vsp_far_bound hδ ?_ ?_
    · have h3 : a ≤ |(z - p').re| := by
        rw [Complex.sub_re, hp're, abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      exact hδa.trans (h3.trans (Complex.abs_re_le_norm _))
    · have h3 : |(z - p').im| ≤ ‖z - p'‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im, hp'im] at h3
      have h4 := abs_sub_abs_le_abs_sub z.im p.im
      linarith
  have hdp : ∀ z : ℂ, (z.re = σ₁ ∨ z.re = σ₂ ∨ 1 ≤ |z.im - p.im|) →
      κ * (1 + |z.im|) ≤ ‖z - p‖ := by
    intro z hz
    have hre : |(z - p).re| ≤ ‖z - p‖ := Complex.abs_re_le_norm _
    have him : |(z - p).im| ≤ ‖z - p‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    rw [hκ_def]
    refine vsp_far_bound hδ ?_ ?_
    · rcases hz with h | h | h
      · rw [h, abs_sub_comm] at hre
        have h3 : a₁ ≤ |p.re - σ₁| := by rw [ha₁_def]; exact le_abs_self _
        linarith
      · rw [h] at hre
        have h3 : a ≤ |σ₂ - p.re| := by rw [ha_def]; exact le_abs_self _
        linarith
      · linarith
    · have h4 := abs_sub_abs_le_abs_sub z.im p.im
      linarith
  -- the two decay bounds
  have hHb : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ →
      (z.re = σ₁ ∨ z.re = σ₂ ∨ 1 ≤ |z.im - p.im|) →
      ‖G z / (z - p)‖ ≤ (C / κ) / (1 + |z.im|) ^ 2 := by
    intro z hz1 hz2 hz
    have hy : (0 : ℝ) < 1 + |z.im| := by positivity
    have hd := hdp z hz
    have hpos : 0 < κ * (1 + |z.im|) := mul_pos hκ hy
    rw [norm_div]
    calc ‖G z‖ / ‖z - p‖ ≤ (C / (1 + |z.im|)) / (κ * (1 + |z.im|)) :=
          div_le_div₀ (div_nonneg hC hy.le) (hb z hz1 hz2) hpos hd
      _ = (C / κ) / (1 + |z.im|) ^ 2 := by
          rw [div_div, div_div]
          congr 1
          ring
  have hφb : ∀ z : ℂ, z.re ≤ σ₂ → (z.re = σ₁ ∨ z.re = σ₂ ∨ 1 ≤ |z.im - p.im|) →
      ‖vspPhi p p' z‖ ≤ (2 * a / κ ^ 2) / (1 + |z.im|) ^ 2 := by
    intro z hz2 hz
    have hy : (0 : ℝ) < 1 + |z.im| := by positivity
    have hd := hdp z hz
    have hd' := hdp' z hz2
    have hpos : 0 < κ * (1 + |z.im|) := mul_pos hκ hy
    have hn1 : z - p ≠ 0 := norm_pos_iff.mp (hpos.trans_le hd)
    have hn2 : z - p' ≠ 0 := norm_pos_iff.mp (hpos.trans_le hd')
    have hform : vspPhi p p' z = (-((2 * a : ℝ) : ℂ)) / ((z - p) * (z - p')) := by
      unfold vspPhi
      rw [div_sub_div _ _ hn1 hn2, hp']
      congr 1
      ring
    rw [hform, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos ha), norm_mul]
    calc 2 * a / (‖z - p‖ * ‖z - p'‖)
        ≤ 2 * a / ((κ * (1 + |z.im|)) * (κ * (1 + |z.im|))) :=
          div_le_div_of_nonneg_left (mul_pos two_pos ha).le (mul_pos hpos hpos)
            (mul_le_mul hd hd' hpos.le (norm_nonneg _))
      _ = (2 * a / κ ^ 2) / (1 + |z.im|) ^ 2 := by
          rw [div_div]
          congr 1
          ring
  -- the regularised integrand
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun z => dslope G p z + G p / (z - p') := ⟨_, rfl⟩
  have hEeq : ∀ z : ℂ, z ≠ p → E z = G z / (z - p) - G p * vspPhi p p' z := by
    intro z hz
    rw [hE]
    simp only
    rw [dslope_of_ne _ hz, slope_def_field]
    unfold vspPhi
    ring
  have hp'ne : ∀ z : ℂ, z.re ≤ σ₂ → z - p' ≠ 0 := by
    intro z hz h
    have h' := congrArg Complex.re h
    rw [Complex.sub_re, hp're, Complex.zero_re] at h'
    linarith
  have hEcont : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ContinuousAt E z := by
    intro z hz1 hz2
    rw [hE]
    refine ContinuousAt.add ?_ ?_
    · by_cases hzp : z = p
      · rw [hzp]
        exact continuousAt_dslope_same.mpr (hG p h1.le h2.le)
      · exact (continuousAt_dslope_of_ne hzp).mpr (hG z hz1 hz2).continuousAt
    · exact ContinuousAt.div₀ continuousAt_const (continuous_sub_right p').continuousAt (hp'ne z hz2)
  have hEdiff : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → z ≠ p → DifferentiableAt ℂ E z := by
    intro z hz1 hz2 hzp
    rw [hE]
    refine DifferentiableAt.add ?_ ?_
    · exact (differentiableAt_dslope_of_ne hzp).mpr (hG z hz1 hz2)
    · exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) (hp'ne z hz2)
  -- the two lines
  have hline : ∀ σ : ℝ, (σ = σ₁ ∨ σ = σ₂) →
      Integrable (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * Complex.I) /
        ((σ : ℂ) + (y : ℂ) * Complex.I - p)) ∧
      Integrable (fun y : ℝ => vspPhi p p' ((σ : ℂ) + (y : ℂ) * Complex.I)) ∧
      (fun y : ℝ => E ((σ : ℂ) + (y : ℂ) * Complex.I)) = fun y : ℝ =>
        G ((σ : ℂ) + (y : ℂ) * Complex.I) / ((σ : ℂ) + (y : ℂ) * Complex.I - p) -
          G p * vspPhi p p' ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    intro σ hσ
    have hre : ∀ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by
      intro y
      simp
    have him : ∀ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I).im = y := by
      intro y
      simp
    have hs1 : σ₁ ≤ σ := by rcases hσ with h | h <;> linarith
    have hs2 : σ ≤ σ₂ := by rcases hσ with h | h <;> linarith
    have hΩ : ∀ y : ℝ, (((σ : ℂ) + (y : ℂ) * Complex.I).re = σ₁ ∨
        ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ₂ ∨
        1 ≤ |((σ : ℂ) + (y : ℂ) * Complex.I).im - p.im|) := by
      intro y
      rw [hre]
      rcases hσ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hne1 : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * Complex.I - p ≠ 0 := by
      intro y
      have h := hdp _ (hΩ y)
      exact norm_pos_iff.mp ((mul_pos hκ (by positivity)).trans_le h)
    have hne2 : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * Complex.I - p' ≠ 0 := by
      intro y
      exact hp'ne _ (by rw [hre]; exact hs2)
    have hlc : ∀ y : ℝ, ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) y := by
      intro y
      fun_prop
    refine ⟨?_, ?_, ?_⟩
    · refine vsp_integrable_of_decay (K := C / κ) ?_ ?_
      · refine continuous_iff_continuousAt.mpr fun y => ?_
        have hGat : ContinuousAt G ((σ : ℂ) + (y : ℂ) * Complex.I) :=
          (hG _ (by rw [hre]; exact hs1) (by rw [hre]; exact hs2)).continuousAt
        have hGc : ContinuousAt (G ∘ fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) y :=
          ContinuousAt.comp hGat (hlc y)
        exact ContinuousAt.div₀ hGc ((hlc y).sub continuousAt_const) (hne1 y)
      · intro y
        have h := hHb _ (by rw [hre]; exact hs1) (by rw [hre]; exact hs2) (hΩ y)
        rwa [him] at h
    · refine vsp_integrable_of_decay (K := 2 * a / κ ^ 2) ?_ ?_
      · refine continuous_iff_continuousAt.mpr fun y => ?_
        unfold vspPhi
        exact (continuousAt_const.div₀ ((hlc y).sub continuousAt_const) (hne1 y)).sub
          (continuousAt_const.div₀ ((hlc y).sub continuousAt_const) (hne2 y))
      · intro y
        have h := hφb _ (by rw [hre]; exact hs2) (hΩ y)
        rwa [him] at h
    · funext y
      refine hEeq _ ?_
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      rcases hσ with h'' | h'' <;> rw [h''] at h' <;> linarith
  -- the integrals of the comparison function on the two lines
  have hΦ2 : ∫ y : ℝ, vspPhi p p' ((σ₂ : ℂ) + (y : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) := by
    have e1 : σ₂ - p.re = a := ha_def.symm
    have e2 : σ₂ - p'.re = -a := by rw [hp're]; linarith
    simp_rw [vspPhi_line p p' hp'im, e1, e2]
    rw [integral_sub_right_eq_self (vspPsi a (-a)) p.im, vspPsi_right_integral ha]
  have hΦ1 : ∫ y : ℝ, vspPhi p p' ((σ₁ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    have e1 : σ₁ - p.re = -a₁ := by rw [ha₁_def]; ring
    have e2 : σ₁ - p'.re = -(a₁ + 2 * a) := by rw [hp're, ha₁_def]; ring
    have hi := (hline σ₁ (Or.inl rfl)).2.1
    simp_rw [vspPhi_line p p' hp'im, e1, e2] at hi ⊢
    have hi2 : Integrable (vspPsi (-a₁) (-(a₁ + 2 * a))) := by
      have h := hi.comp_add_right p.im
      simpa using h
    rw [integral_sub_right_eq_self (vspPsi (-a₁) (-(a₁ + 2 * a))) p.im]
    exact vspPsi_left_integral ha₁ (by linarith) hi2
  -- far bound for `E`
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = C / κ + ‖G p‖ * (2 * a / κ ^ 2) := ⟨_, rfl⟩
  have hEfar : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → 1 ≤ |z.im - p.im| →
      ‖E z‖ ≤ B / (1 + |z.im|) ^ 2 := by
    intro z hz1 hz2 hz
    have hzp : z ≠ p := by
      intro h
      rw [h, sub_self, abs_zero] at hz
      linarith
    have hΩ : z.re = σ₁ ∨ z.re = σ₂ ∨ 1 ≤ |z.im - p.im| := Or.inr (Or.inr hz)
    rw [hEeq z hzp, hB_def, add_div]
    refine (norm_sub_le _ _).trans (add_le_add (hHb z hz1 hz2 hΩ) ?_)
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hφb z hz2 hΩ) (norm_nonneg _)
  -- horizontal sides
  have hhoriz : ∀ τ : ℝ → ℝ, (∀ T, |τ T| = |T|) →
      Tendsto (fun T : ℝ => ∫ x in σ₁..σ₂, E ((x : ℂ) + ((τ T : ℝ) : ℂ) * Complex.I))
        atTop (nhds 0) := by
    intro τ hτ
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖∫ x in σ₁..σ₂, E ((x : ℂ) + ((τ T : ℝ) : ℂ) * Complex.I)‖ ≤
          B / (1 + T) ^ 2 * |σ₂ - σ₁| := by
      filter_upwards [eventually_ge_atTop (|p.im| + 1)] with T hT
      have hT0 : 0 ≤ T := by linarith [abs_nonneg p.im]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hle] at hx
      have hre : ((x : ℂ) + ((τ T : ℝ) : ℂ) * Complex.I).re = x := by simp
      have him : ((x : ℂ) + ((τ T : ℝ) : ℂ) * Complex.I).im = τ T := by simp
      have h := hEfar ((x : ℂ) + ((τ T : ℝ) : ℂ) * Complex.I) (by rw [hre]; exact hx.1.le)
        (by rw [hre]; exact hx.2) (by
          rw [him]
          have h4 := abs_sub_abs_le_abs_sub (τ T) p.im
          rw [hτ T, abs_of_nonneg hT0] at h4
          linarith)
      rw [him, hτ T, abs_of_nonneg hT0] at h
      exact h
    have hlim : Tendsto (fun T : ℝ => B / (1 + T) ^ 2 * |σ₂ - σ₁|) atTop (nhds 0) := by
      have h3 : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      have h4 := (tendsto_const_nhds (x := B)).div_atTop h3
      simpa using h4.mul_const |σ₂ - σ₁|
    exact squeeze_zero_norm' hbound hlim
  -- Cauchy on rectangles
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ x in σ₁..σ₂, E ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, E ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-T)..T, E ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-T)..T, E ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro T hT
    have key := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable E
      (Complex.mk σ₁ (-T)) (Complex.mk σ₂ T) {p} (Set.countable_singleton p) ?_ ?_
    · exact key
    · intro z hz
      have hz1 : z.re ∈ Set.uIcc σ₁ σ₂ := hz.1
      rw [Set.uIcc_of_le hle] at hz1
      exact (hEcont z hz1.1 hz1.2).continuousWithinAt
    · intro z hz
      have hz1 : z.re ∈ Set.Ioo (min σ₁ σ₂) (max σ₁ σ₂) := hz.1.1
      rw [min_eq_left hle, max_eq_right hle] at hz1
      exact hEdiff z hz1.1.le hz1.2.le hz.2
  -- vertical sides
  have hvert : ∀ σ : ℝ, (σ = σ₁ ∨ σ = σ₂) →
      Tendsto (fun T : ℝ => ∫ y in (-T)..T, E ((σ : ℂ) + (y : ℂ) * Complex.I)) atTop
        (nhds (∫ y : ℝ, E ((σ : ℂ) + (y : ℂ) * Complex.I))) := by
    intro σ hσ
    have hint : Integrable (fun y : ℝ => E ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [(hline σ hσ).2.2]
      exact (hline σ hσ).1.sub ((hline σ hσ).2.1.const_mul _)
    exact intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℂ, R = fun T : ℝ =>
      (∫ x in σ₁..σ₂, E ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, E ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-T)..T, E ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-T)..T, E ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := ⟨_, rfl⟩
  have hlimit : Tendsto R atTop
      (nhds (0 - 0 + Complex.I • (∫ y : ℝ, E ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ, E ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))) := by
    rw [hR]
    exact (((hhoriz (fun T => -T) (fun T => abs_neg T)).sub
      (hhoriz (fun T => T) (fun T => rfl))).add
      ((hvert σ₂ (Or.inr rfl)).const_smul Complex.I)).sub
      ((hvert σ₁ (Or.inl rfl)).const_smul Complex.I)
  have hzero : Tendsto R atTop (nhds 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hR]
    exact (hrect T hT).symm
  have hfin := tendsto_nhds_unique hlimit hzero
  rw [sub_self, zero_add, sub_eq_zero] at hfin
  have hA := smul_right_injective ℂ Complex.I_ne_zero hfin
  rw [(hline σ₂ (Or.inr rfl)).2.2, (hline σ₁ (Or.inl rfl)).2.2,
    integral_sub (hline σ₂ (Or.inr rfl)).1 ((hline σ₂ (Or.inr rfl)).2.1.const_mul _),
    integral_sub (hline σ₁ (Or.inl rfl)).1 ((hline σ₁ (Or.inl rfl)).2.1.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hΦ2, hΦ1] at hA
  linear_combination hA

end GouB2
