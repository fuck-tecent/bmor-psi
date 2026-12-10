import Mathlib
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.RiemannZetaRiemannHypothesis

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

open AnalyticNumberTheory.RiemannZeta

/-- Negative logarithmic derivative `-ζ'(s)/ζ(s)`. -/
def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

/-- Regularized part `-ζ'(s)/ζ(s) - 1/(s-1)` extended holomorphically across `s = 1`. -/
def negLogDerivZetaReg (s : ℂ) : ℂ :=
  -deriv riemannZeta₁ s / riemannZeta₁ s

theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 :=
  (riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp
    (riemannHypothesisProp_iff_mathlib.mpr hRH)) s hs

theorem riemannZeta₁_one_eq_one : riemannZeta₁ 1 = 1 := by
  have hev : (fun s : ℂ ↦ (s - 1) * riemannZeta s) =ᶠ[𝓝[≠] (1 : ℂ)] riemannZeta₁ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
  have hcont : Tendsto riemannZeta₁ (𝓝[≠] (1 : ℂ)) (𝓝 (riemannZeta₁ 1)) :=
    differentiable_riemannZeta₁.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont (tendsto_sub_one_mul_riemannZeta.congr' hev)

theorem riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [riemannZeta₁_one_eq_one]
    exact one_ne_zero
  · intro h0
    have hz := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at hz
    exact riemannZeta_ne_zero_of_RH hRH hs hz

theorem analyticOnNhd_riemannZetaInv_of_RH (hRH : RiemannHypothesis) :
    AnalyticOnNhd ℂ riemannZetaInv {s : ℂ | 1 / 2 < s.re} :=
  riemannHypothesisProp_iff_analyticOnNhd_riemannZetaInv.mp
    (riemannHypothesisProp_iff_mathlib.mpr hRH)

theorem hasDerivAt_riemannZetaInv_one_sub :
    HasDerivAt (fun u : ℂ ↦ riemannZetaInv (1 - u)) (-1) 0 := by
  have h1 : riemannZeta₁ 1 ≠ 0 := by
    rw [riemannZeta₁_one_eq_one]
    exact one_ne_zero
  have hev_ne : ∀ᶠ u in 𝓝 (0 : ℂ), riemannZeta₁ (1 - u) ≠ 0 := by
    have hc : ContinuousAt (fun u : ℂ ↦ riemannZeta₁ (1 - u)) 0 :=
      differentiable_riemannZeta₁.continuous.continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    exact hc.eventually_ne (by simp)
  have hev : (fun u : ℂ ↦ riemannZetaInv (1 - u)) =ᶠ[𝓝 (0 : ℂ)]
      fun u : ℂ ↦ (-u) / riemannZeta₁ (1 - u) := by
    filter_upwards [hev_ne] with u _
    by_cases hu : u = 0
    · subst hu
      simp [riemannZetaInv]
    · have hne : (1 : ℂ) - u ≠ 1 := by
        intro h
        exact hu (sub_eq_self.mp h)
      rw [riemannZetaInv_eq_inv_of_ne_one hne, riemannZeta_eq_inv_sub_mul hne]
      have hsub : (1 : ℂ) - u - 1 = -u := by ring
      rw [hsub, mul_inv, inv_inv, div_eq_mul_inv]
  have hd_num : HasDerivAt (fun u : ℂ ↦ -u) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
  have hd_den : HasDerivAt (fun u : ℂ ↦ riemannZeta₁ (1 - u))
      (deriv riemannZeta₁ 1 * (-1)) 0 := by
    have hd1 : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ (1 - (0 : ℂ))) (1 - (0 : ℂ)) :=
      (differentiable_riemannZeta₁ (1 - (0 : ℂ))).hasDerivAt
    have hd2 : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - u) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (0 : ℂ))
    have hcomp := hd1.comp (0 : ℂ) hd2
    simpa [Function.comp_def] using hcomp
  have hq := hd_num.div hd_den (by simp)
  have hval : ((-1 : ℂ) * riemannZeta₁ (1 - 0) - (-0) * (deriv riemannZeta₁ 1 * -1)) /
      riemannZeta₁ (1 - 0) ^ 2 = -1 := by
    simp
  rw [hval] at hq
  exact hq.congr_of_eventuallyEq hev

theorem negLogDerivZeta_sub_inv_eq_reg {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    negLogDerivZeta s - (s - 1)⁻¹ = negLogDerivZetaReg s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz1_ne : riemannZeta₁ s ≠ 0 := by
    intro h0
    have := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at this
    exact hz this
  have hd_zeta : HasDerivAt riemannZeta
      (-((s - 1) ^ 2)⁻¹ * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s) s := by
    have hev : riemannZeta =ᶠ[𝓝 s] fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
      filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hs1] with z hz'
      exact riemannZeta_eq_inv_sub_mul hz'
    have hd1 : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
      have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).fun_inv hsub
      simpa [neg_div, one_div] using h
    have hd2 : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ s) s :=
      (differentiable_riemannZeta₁ s).hasDerivAt
    exact (hd1.mul hd2).congr_of_eventuallyEq hev
  have hderiv_eq : deriv riemannZeta s =
      -((s - 1) ^ 2)⁻¹ * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s :=
    hd_zeta.deriv
  unfold negLogDerivZeta negLogDerivZetaReg
  rw [hderiv_eq, riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, hz1_ne]
  ring

theorem differentiableOn_negLogDerivZetaReg (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ negLogDerivZetaReg {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have h1 : AnalyticAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁.analyticAt s
  have hd : DifferentiableAt ℂ (deriv riemannZeta₁) s := h1.deriv.differentiableAt
  exact (hd.neg.div (differentiable_riemannZeta₁ s)
    (riemannZeta₁_ne_zero_of_RH hRH hs)).differentiableWithinAt

theorem differentiableAt_negLogDerivZeta (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ negLogDerivZeta s := by
  have han : AnalyticAt ℂ riemannZeta s :=
    (DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) s hs1
  exact (han.deriv.differentiableAt.neg.div (differentiableAt_riemannZeta hs1)
    (riemannZeta_ne_zero_of_RH hRH hs))

theorem riemannZeta_conj_eq (s : ℂ) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) :=
  riemannZeta_conj s

theorem negLogDerivZeta_conj {s : ℂ} (hs1 : s ≠ 1) :
    negLogDerivZeta (starRingEnd ℂ s) = starRingEnd ℂ (negLogDerivZeta s) := by
  have hd : HasDerivAt riemannZeta (starRingEnd ℂ (deriv riemannZeta s)) (starRingEnd ℂ s) := by
    have h0 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have h1 := h0.conj_conj
    simpa [Function.comp_def, riemannZeta_conj] using h1
  unfold negLogDerivZeta
  rw [hd.deriv, riemannZeta_conj, map_div₀, map_neg]

/-- Uniform RH bound on `‖riemannZeta (σ + t * I)‖` for `1/2 < σ₀ ≤ σ` away from `s = 1`. -/
theorem norm_riemannZeta_bound_of_RH (hRH : RiemannHypothesis)
    {σ₀ η ε : ℝ} (hσ₀ : 1 / 2 < σ₀) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃σ t : ℝ⦄, σ₀ ≤ σ → (|t| ≥ 1 ∨ σ ≤ 1 - η ∨ 1 + η ≤ σ) →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ ε := by
  have hRHp := riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨C₁, hC₁, hbd₁⟩ := riemannZeta_and_inv_bounds_of_riemannHypothesisProp hRHp hσ₀ hε
  let K₁ : Set ℂ := Set.Icc σ₀ 2 ×ℂ (Set.Icc (-4 : ℝ) (-1) ∪ Set.Icc 1 4)
  let K₂ : Set ℂ := Set.Icc σ₀ (1 - η) ×ℂ Set.Icc (-4 : ℝ) 4
  let K₃ : Set ℂ := Set.Icc (1 + η) 2 ×ℂ Set.Icc (-4 : ℝ) 4
  have hK1_cpt : IsCompact K₁ := isCompact_Icc.reProdIm (isCompact_Icc.union isCompact_Icc)
  have hK2_cpt : IsCompact K₂ := isCompact_Icc.reProdIm isCompact_Icc
  have hK3_cpt : IsCompact K₃ := isCompact_Icc.reProdIm isCompact_Icc
  have hK_cpt : IsCompact (K₁ ∪ K₂ ∪ K₃) := (hK1_cpt.union hK2_cpt).union hK3_cpt
  have hK_ne1 : ∀ s ∈ K₁ ∪ K₂ ∪ K₃, s ≠ 1 := by
    intro s hs h1
    subst h1
    rcases hs with (h | h) | h
    · rcases h.2 with hle | hge
      · simp at hle; linarith
      · simp at hge; linarith
    · have := h.1.2; simp at this; linarith
    · have := h.1.1; simp at this; linarith
  have hcont : ContinuousOn riemannZeta (K₁ ∪ K₂ ∪ K₃) := fun s hs ↦
    (differentiableAt_riemannZeta (hK_ne1 s hs)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hcont
  let C : ℝ := max (max C₁ (max M 1)) 2
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun σ t hσ hcase ↦ ?_⟩
  have hpow_ge1 : (1 : ℝ) ≤ (|t| + 2) ^ ε :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
  by_cases ht4 : 4 ≤ |t|
  · exact (hbd₁ hσ ht4).1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · push Not at ht4
    by_cases hσ2 : 2 ≤ σ
    · have h1 := norm_riemannZeta_le_of_one_lt_re (by linarith : 1 < σ) t
      have hdiv : σ / (σ - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 2 := h1.trans hdiv
        _ ≤ C := le_max_right _ _
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (|t| + 2) ^ ε := mul_le_mul_of_nonneg_left hpow_ge1 hC.le
    · push Not at hσ2
      have hre_eq : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      have him_eq : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
      have hmem : (σ : ℂ) + (t : ℂ) * I ∈ K₁ ∪ K₂ ∪ K₃ := by
        rcases hcase with ht1 | hle | hge
        · left; left
          refine ⟨?_, ?_⟩
          · change ((σ : ℂ) + (t : ℂ) * I).re ∈ Set.Icc σ₀ 2
            rw [hre_eq]; exact ⟨hσ, hσ2.le⟩
          · change ((σ : ℂ) + (t : ℂ) * I).im ∈ Set.Icc (-4 : ℝ) (-1) ∪ Set.Icc 1 4
            rw [him_eq]
            rcases le_or_gt 0 t with ht0 | ht0
            · right; rw [abs_of_nonneg ht0] at ht1 ht4; exact ⟨ht1, ht4.le⟩
            · left; rw [abs_of_neg ht0] at ht1 ht4; constructor <;> linarith
        · left; right
          refine ⟨?_, ?_⟩
          · change ((σ : ℂ) + (t : ℂ) * I).re ∈ Set.Icc σ₀ (1 - η)
            rw [hre_eq]; exact ⟨hσ, hle⟩
          · change ((σ : ℂ) + (t : ℂ) * I).im ∈ Set.Icc (-4 : ℝ) 4
            rw [him_eq]; exact abs_le.mp ht4.le
        · right
          refine ⟨?_, ?_⟩
          · change ((σ : ℂ) + (t : ℂ) * I).re ∈ Set.Icc (1 + η) 2
            rw [hre_eq]; exact ⟨hge, hσ2.le⟩
          · change ((σ : ℂ) + (t : ℂ) * I).im ∈ Set.Icc (-4 : ℝ) 4
            rw [him_eq]; exact abs_le.mp ht4.le
      calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := hM _ hmem
        _ ≤ C := ((le_max_left M 1).trans (le_max_right _ _)).trans (le_max_left _ _)
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (|t| + 2) ^ ε := mul_le_mul_of_nonneg_left hpow_ge1 hC.le

/-- Uniform RH bound on `‖negLogDerivZeta (σ + t * I)‖` for `1/2 < σ₀ ≤ σ` away from `s = 1`. -/
theorem norm_negLogDerivZeta_bound_of_RH (hRH : RiemannHypothesis)
    {σ₀ ε : ℝ} (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃σ t : ℝ⦄, σ₀ ≤ σ →
      (|t| ≥ 2 ∨ σ ≤ 1 - (σ₀ - 1 / 2) / 2 ∨ 1 + (σ₀ - 1 / 2) / 2 ≤ σ) →
      ‖negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ ε := by
  have hRHp := riemannHypothesisProp_iff_mathlib.mpr hRH
  let η : ℝ := (σ₀ - 1 / 2) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let r : ℝ := min ((σ₀ - 1 / 2) / 4) (min (η / 2) (1 / 4))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hr_le1 : r ≤ (σ₀ - 1 / 2) / 4 := min_le_left _ _
  have hr_le_η : r ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le2 : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let σ₁ : ℝ := σ₀ - r
  have hσ₁ : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨Cz, hCz, hbdz⟩ := norm_riemannZeta_bound_of_RH hRH hσ₁ (by linarith : 0 < η / 2) hε2
  obtain ⟨Ci, hCi, hbdi⟩ := riemannZetaInv_bound_of_riemannHypothesisProp hRHp hσ₀ hε2
  let C : ℝ := (Cz / r) * (2 : ℝ) ^ (ε / 2) * Ci
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun σ t hσ hcase ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [s] at hre him
    rcases hcase with ht2 | hle | hge
    · rw [him, abs_zero] at ht2; linarith
    · linarith
    · linarith
  have hball_ne1 : ∀ w ∈ Metric.closedBall s r, w ≠ 1 := by
    intro w hw h1
    subst h1
    have hdist : ‖(1 : ℂ) - s‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    rcases hcase with ht2 | hle | hge
    · have him : |t| ≤ ‖(1 : ℂ) - s‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) - s)
        simpa [s] using this
      linarith
    · have hre : 1 - σ ≤ ‖(1 : ℂ) - s‖ := by
        have := Complex.abs_re_le_norm ((1 : ℂ) - s)
        have h1 : ((1 : ℂ) - s).re = 1 - σ := by simp [s]
        rw [h1] at this
        exact (le_abs_self _).trans this
      have hη_eq : η = (σ₀ - 1 / 2) / 2 := rfl
      linarith [hr_le_η]
    · have hre : σ - 1 ≤ ‖(1 : ℂ) - s‖ := by
        have := Complex.abs_re_le_norm ((1 : ℂ) - s)
        have h1 : ((1 : ℂ) - s).re = 1 - σ := by simp [s]
        rw [h1, abs_sub_comm] at this
        exact (le_abs_self _).trans this
      have hη_eq : η = (σ₀ - 1 / 2) / 2 := rfl
      linarith [hr_le_η]
  have hdiff : DifferentiableOn ℂ riemannZeta (Metric.closedBall s r) := fun w hw ↦
    (differentiableAt_riemannZeta (hball_ne1 w hw)).differentiableWithinAt
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr 1 (c := s)
  rw [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at hcauchy
  have h_sphere : ∀ w ∈ Metric.sphere s r,
      ‖(1 / (w - s) ^ (1 + 1)) • riemannZeta w‖ ≤ (Cz * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) / r ^ 2 := by
    intro w hw
    have hw_dist : ‖w - s‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_re : σ₁ ≤ w.re := by
      have := Complex.abs_re_le_norm (w - s)
      rw [hw_dist, Complex.sub_re] at this
      have hsr : s.re = σ := by simp [s]
      rw [hsr] at this
      linarith [(abs_le.mp this).1]
    have hw_im : |w.im - t| ≤ r := by
      have := Complex.abs_im_le_norm (w - s)
      rw [hw_dist, Complex.sub_im] at this
      have hsi : s.im = t := by simp [s]
      rwa [hsi] at this
    have hw_case : |w.im| ≥ 1 ∨ w.re ≤ 1 - η / 2 ∨ 1 + η / 2 ≤ w.re := by
      have hη_eq : η = (σ₀ - 1 / 2) / 2 := rfl
      rcases hcase with ht2 | hle | hge
      · left
        have := abs_sub_abs_le_abs_sub t w.im
        rw [abs_sub_comm] at this
        linarith
      · right; left
        have := Complex.abs_re_le_norm (w - s)
        rw [hw_dist, Complex.sub_re] at this
        have hsr : s.re = σ := by simp [s]
        rw [hsr] at this
        have hle' := (abs_le.mp this).2
        linarith [hr_le_η]
      · right; right
        have := Complex.abs_re_le_norm (w - s)
        rw [hw_dist, Complex.sub_re] at this
        have hsr : s.re = σ := by simp [s]
        rw [hsr] at this
        have hge' := (abs_le.mp this).1
        linarith [hr_le_η]
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
    have hw_bd := hbdz hw_re hw_case
    rw [← hw_eq] at hw_bd
    have him_le : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have h1 := abs_sub_abs_le_abs_sub w.im t
      linarith [abs_nonneg t, hr_le2, hw_im]
    have hpow_le : (|w.im| + 2) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) him_le hε2.le
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hw_dist, one_div]
    calc (r ^ 2)⁻¹ * ‖riemannZeta w‖
        ≤ (r ^ 2)⁻¹ * (Cz * (|w.im| + 2) ^ (ε / 2)) := by gcongr
      _ ≤ (r ^ 2)⁻¹ * (Cz * ((2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2))) := by gcongr
      _ = (Cz * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) / r ^ 2 := by ring
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le h_sphere
  have hderiv_le : ‖deriv riemannZeta s‖ ≤ (Cz / r) * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) := by
    rw [hcauchy, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hint
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hle : 2 * Real.pi * ‖deriv riemannZeta s‖ ≤
        2 * Real.pi * ((Cz / r) * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) := by
      calc 2 * Real.pi * ‖deriv riemannZeta s‖
          ≤ 2 * Real.pi * r * ((Cz * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) / r ^ 2) := hint
        _ = 2 * Real.pi * ((Cz / r) * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) := by
            field_simp [hr.ne']
    exact le_of_mul_le_mul_left hle h2pi
  have hinv_le : ‖(riemannZeta s)⁻¹‖ ≤ Ci * (|t| + 2) ^ (ε / 2) := by
    have h := hbdi hσ (t := t)
    rwa [riemannZetaInv_eq_inv_of_ne_one hs1] at h
  unfold negLogDerivZeta
  rw [div_eq_mul_inv, norm_mul, norm_neg]
  calc ‖deriv riemannZeta s‖ * ‖(riemannZeta s)⁻¹‖
      ≤ ((Cz / r) * (2 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) * (Ci * (|t| + 2) ^ (ε / 2)) :=
        mul_le_mul hderiv_le hinv_le (norm_nonneg _) (by positivity)
    _ = C * ((|t| + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) := by dsimp [C]; ring
    _ = C * (|t| + 2) ^ ε := by
        rw [← Real.rpow_add (by linarith [abs_nonneg t])]
        congr 2; ring

/-- Bound on `‖riemannZeta s‖` near the simple pole `s = 1`. -/
theorem norm_riemannZeta_near_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Metric.closedBall (1 : ℂ) 2, s ≠ 1 → ‖riemannZeta s‖ ≤ C / ‖s - 1‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (1 : ℂ) 2).exists_bound_of_continuousOn
    differentiable_riemannZeta₀_bridge.continuous.continuousOn
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg (riemannZeta₀ 1)) (hM 1 (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨1 + 2 * M, by linarith, fun s hs hs1 ↦ ?_⟩
  have hsub_pos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hsub_le : ‖s - 1‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have heq : riemannZeta s = 1 / (s - 1) + riemannZeta₀ s := by
    have := riemannZeta_sub_one_div_eq_riemannZeta₀ hs1
    linear_combination this
  rw [heq]
  calc ‖1 / (s - 1) + riemannZeta₀ s‖
      ≤ ‖1 / (s - 1)‖ + ‖riemannZeta₀ s‖ := norm_add_le _ _
    _ ≤ 1 / ‖s - 1‖ + M := by rw [norm_div, norm_one]; linarith [hM s hs]
    _ ≤ (1 + 2 * M) / ‖s - 1‖ := by
        rw [add_div]
        refine add_le_add le_rfl ?_
        rw [le_div_iff₀ hsub_pos]; nlinarith

private theorem norm_negLogDerivZeta_two_le :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t : ℝ,
      ‖deriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) / riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C₂ := by
  have hL2_sum : Summable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ) / (k : ℝ) ^ (2 : ℝ)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
      refine h.congr fun k ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg k)]
    refine (h1.mul_left 2).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hlog_le : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hkpos (1 / 2 : ℝ))
        rw [Real.log_rpow hkpos] at h
        linarith
      have hlam : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
      calc (ArithmeticFunction.vonMangoldt k : ℝ) / (k : ℝ) ^ (2 : ℝ)
          ≤ (2 * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) ^ (2 : ℝ) :=
            div_le_div_of_nonneg_right hlam (by positivity)
        _ = 2 * ((k : ℝ) ^ (1 / 2 : ℝ) / (k : ℝ) ^ (2 : ℝ)) := by ring
        _ = 2 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_sub hkpos]; congr 2; norm_num
  refine ⟨∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) / (k : ℝ) ^ (2 : ℝ),
    tsum_nonneg fun _ ↦ by positivity, fun t ↦ ?_⟩
  set s₂ : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s₂) (by simp [s₂])
  have hneg : deriv riemannZeta s₂ / riemannZeta s₂ =
      -LSeries (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s₂ := by
    change LSeries (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s₂ = -deriv riemannZeta s₂ / riemannZeta s₂ at hL
    rw [neg_div] at hL
    rw [hL, neg_neg]
  rw [hneg, norm_neg, LSeries]
  have hpt : ∀ k : ℕ, ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s₂ k‖ ≤
      (ArithmeticFunction.vonMangoldt k : ℝ) / (k : ℝ) ^ (2 : ℝ) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hk0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0)]
      simp [s₂]
  exact (norm_tsum_le_tsum_norm (hL2_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt)).trans
    ((hL2_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt).tsum_le_tsum hpt hL2_sum)

private theorem norm_digamma_strip_uniform :
    ∃ Cdig : ℝ, 0 < Cdig ∧ ∀ ⦃u v : ℝ⦄, 5 / 4 ≤ u → u ≤ 2 →
      ‖AnalyticNumberTheory.AnalyticTools.Gamma.digamma ((u : ℂ) + (v : ℂ) * I)‖ ≤
        Cdig * Real.log (|2 * v| + 2) := by
  let Krect : Set ℂ := Set.Icc (5 / 4 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2
  have hKrect_compact : IsCompact Krect := isCompact_Icc.reProdIm isCompact_Icc
  have hdig_cont : ContinuousOn AnalyticNumberTheory.AnalyticTools.Gamma.digamma Krect := by
    intro w hw
    have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
      intro m h; have := congrArg Complex.re h
      have hre : 5 / 4 ≤ w.re := hw.1.1
      simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (AnalyticNumberTheory.AnalyticTools.Gamma.differentiableAt_digamma hne).continuousAt.continuousWithinAt
  obtain ⟨Mdig, hMdig⟩ := hKrect_compact.exists_bound_of_continuousOn hdig_cont
  have hMdig_nn : 0 ≤ Mdig := le_trans (norm_nonneg _)
    (hMdig (3 / 2 : ℂ) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  set Cdig : ℝ :=
    (Mdig + 1 + Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
      (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12)) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCdig_pos : 0 < Cdig := by dsimp [Cdig]; positivity
  refine ⟨Cdig, hCdig_pos, fun u v hu1 hu2 ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (|2 * v| + 2) :=
    Real.log_le_log two_pos (by linarith [abs_nonneg (2 * v)])
  by_cases hv : 2 ≤ |v|
  · have hst := AnalyticNumberTheory.AnalyticTools.Gamma.norm_digamma_strip_le
      (σ₁ := 5 / 4) (σ₂ := 2) (σ := u) (t := v) ⟨hu1, hu2⟩ hv
    have hmax_eq : max |(5 / 4 : ℝ)| |(2 : ℝ)| = 2 := by norm_num
    rw [hmax_eq] at hst
    have hlogv : Real.log |v| ≤ Real.log (|2 * v| + 2) :=
      Real.log_le_log (by linarith) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have hlog_ge1 : 1 ≤ Real.log (|2 * v| + 2) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have hconst_nn : 0 ≤ Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
        (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12) := by positivity
    have h1 : Real.log |v| ≤ (1 / Real.log 2) * Real.log (|2 * v| + 2) := by
      have hlt1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have : 1 ≤ 1 / Real.log 2 := (one_le_div hlog2_pos).mpr hlt1
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ |v|)]
    have hstep : Real.log |v| + (Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
          (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12)) ≤
        Cdig * Real.log (|2 * v| + 2) := by
      dsimp [Cdig]
      have hmul : (Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
            (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12)) * 1 ≤
          (Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
            (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12)) *
            (Real.log (|2 * v| + 2) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_ge1 hconst_nn
      have hM_nn' : 0 ≤ (Mdig / Real.log 2) * Real.log (|2 * v| + 2) :=
        mul_nonneg (div_nonneg hMdig_nn hlog2_pos.le) (Real.log_nonneg (by linarith [abs_nonneg (2 * v)]))
      have hsplit_eq : (Mdig + 1 + Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
            (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12)) / Real.log 2 *
            Real.log (|2 * v| + 2) =
          (Mdig / Real.log 2) * Real.log (|2 * v| + 2) +
          (1 / Real.log 2) * Real.log (|2 * v| + 2) +
          (Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
            (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12)) *
            (Real.log (|2 * v| + 2) / Real.log 2) := by ring
      linarith
    linarith
  · push Not at hv
    have hmem : (u : ℂ) + (v : ℂ) * I ∈ Krect := by
      refine ⟨⟨by simpa using hu1, by simpa using hu2⟩, ?_⟩
      have hv_abs := abs_le.mp hv.le
      exact ⟨by simpa using hv_abs.1, by simpa using hv_abs.2⟩
    have h1 : ‖AnalyticNumberTheory.AnalyticTools.Gamma.digamma ((u : ℂ) + (v : ℂ) * I)‖ ≤ Mdig :=
      hMdig _ hmem
    have h2 : Mdig ≤ Cdig * Real.log 2 := by
      dsimp [Cdig]
      rw [div_mul_cancel₀ _ hlog2_pos.ne']
      have : 0 ≤ Real.log (1 + (2 : ℝ) ^ 2) / 2 + Real.pi +
          (1 / 2 + (1 + 8 * ((2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12) := by positivity
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hlog_ge hCdig_pos.le))

/-- Uniform RH bound on `‖-ζ'(σ + it)/ζ(σ + it)‖` across `σ ∈ (1/2, 2]` and all `t : ℝ`. -/
theorem norm_negLogDerivZeta_uniform_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃σ t : ℝ⦄, 1 / 2 < σ → σ ≤ 2 →
      ((σ : ℂ) + (t : ℂ) * I ≠ 1) →
      ‖negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (Real.log (|t| + 2) / (σ - 1 / 2) + 1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖) := by
  obtain ⟨a, B, ha_mem, ha_fin, ha_card, hsum2, hpf⟩ := exists_logDeriv_riemannZeta_partial_fractions
  obtain ⟨Cz, hCz_pos, hCz_bd⟩ := tsum_hadamard_zeros_inv_one_add_sq_le ha_mem ha_card ha_fin
  have hRHp : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr hRH
  have ha_re : ∀ n : ℕ, (a n).re = 1 / 2 := fun n ↦
    (riemannHypothesisProp_iff_criticalStripZeros.mp hRHp) (a n) (ha_mem n)
  obtain ⟨C₂, hC₂_nn, hC₂_bd⟩ := norm_negLogDerivZeta_two_le
  obtain ⟨Cdig, hCdig_pos, hdig_strip⟩ := norm_digamma_strip_uniform
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 2 * (C₂ + 1) / Real.log 2 + 2 * Cdig + 3 * Cz + 1
  refine ⟨C, by positivity, ?_⟩
  intro σ t hσ_gt hσ_le hs1
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hlog_ge : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log two_pos (by linarith [abs_nonneg t])
  have hlog_pos : 0 < Real.log (|t| + 2) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hs_np : ∀ m : ℕ, s ≠ -2 * (m : ℂ) := by
    intro m h; have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs₂_np : ∀ m : ℕ, s₂ ≠ -2 * (m : ℂ) := by
    intro m h; have := congrArg Complex.re h; simp [s₂] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs₂_ne1 : s₂ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s₂] at this
  have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_RH hRH (by simpa [s] using hσ_gt)
  have hzs₂ : riemannZeta s₂ ≠ 0 := AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simp [s₂])
  have hpfs := hpf s hs_np hs1 hzs
  have hpfs₂ := hpf s₂ hs₂_np hs₂_ne1 hzs₂
  have hsum_pf (z : ℂ) (hz_re : 1 / 2 < z.re) : Summable (fun n : ℕ ↦ 1 / (z - a n) + 1 / a n) := by
    have hfin : ({n : ℕ | ‖a n‖ ≤ 2 * ‖z‖}).Finite := ha_fin (2 * ‖z‖)
    refine Summable.of_norm_bounded_eventually (g := fun n ↦ (2 * ‖z‖) * ‖a n‖ ^ (-2 : ℝ))
      (hsum2.mul_left (2 * ‖z‖)) ?_
    filter_upwards [hfin.compl_mem_cofinite] with n hn
    have hgt : 2 * ‖z‖ < ‖a n‖ := lt_of_not_ge (by simpa [Set.mem_compl_iff] using hn)
    have han_ne : a n ≠ 0 := by
      intro h0; have := (ha_mem n).2.1; rw [h0] at this; simp at this
    have hz_sub_ne : z - a n ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [ha_re n] at this; linarith
    have halg : 1 / (z - a n) + 1 / a n = z / ((z - a n) * a n) := by field_simp [hz_sub_ne, han_ne]; ring
    rw [halg, norm_div, norm_mul]
    have hdist_ge : ‖a n‖ / 2 ≤ ‖z - a n‖ := by
      have htri := norm_sub_norm_le (a n) z
      rw [norm_sub_rev] at htri
      linarith
    have han_pos : 0 < ‖a n‖ := norm_pos_iff.mpr han_ne
    have hpow2 : ‖a n‖ ^ (-2 : ℝ) = (‖a n‖ * ‖a n‖)⁻¹ := by
      rw [Real.rpow_neg han_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hpow2]
    calc ‖z‖ / (‖z - a n‖ * ‖a n‖)
        ≤ ‖z‖ / ((‖a n‖ / 2) * ‖a n‖) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hdist_ge han_pos.le)
      _ = 2 * ‖z‖ * (‖a n‖ * ‖a n‖)⁻¹ := by field_simp [han_pos.ne']
  have hdiff_eq : deriv riemannZeta s / riemannZeta s - deriv riemannZeta s₂ / riemannZeta s₂ =
      -1 / (s - 1) + 1 / (s₂ - 1) -
      (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s / 2 + 1) +
      (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s₂ / 2 + 1) +
      ∑' n : ℕ, (1 / (s - a n) - 1 / (s₂ - a n)) := by
    rw [hpfs, hpfs₂]
    have htsub : (∑' n : ℕ, (1 / (s - a n) + 1 / a n)) - (∑' n : ℕ, (1 / (s₂ - a n) + 1 / a n)) =
        ∑' n : ℕ, (1 / (s - a n) - 1 / (s₂ - a n)) := by
      rw [← (hsum_pf s (by simpa [s] using hσ_gt)).tsum_sub (hsum_pf s₂ (by simp [s₂]; norm_num))]
      refine tsum_congr fun n ↦ by ring
    linear_combination htsub
  have h_s2_ld : ‖deriv riemannZeta s₂ / riemannZeta s₂‖ ≤ C₂ := hC₂_bd t
  have h_s2_inv : ‖(1 : ℂ) / (s₂ - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have hre1 : (1 : ℝ) ≤ ‖s₂ - 1‖ := by
      have := Complex.abs_re_le_norm (s₂ - 1)
      have hre : (s₂ - 1).re = 1 := by simp [s₂]; norm_num
      rw [hre, abs_one] at this; exact this
    exact div_le_one_of_le₀ hre1 (by linarith)
  have h_dig_s : ‖(1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s / 2 + 1)‖ ≤
      (1 / 2) * (Cdig * Real.log (|t| + 2)) := by
    have heq : s / 2 + 1 = (((σ / 2 + 1 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
      dsimp [s]; push_cast; ring
    rw [heq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := hdig_strip (u := σ / 2 + 1) (v := t / 2) (by linarith) (by linarith)
    rw [show 2 * (t / 2) = t by ring] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have h_dig_s2 : ‖(1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s₂ / 2 + 1)‖ ≤
      (1 / 2) * (Cdig * Real.log (|t| + 2)) := by
    have heq : s₂ / 2 + 1 = (((2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
      dsimp [s₂]; push_cast; ring
    rw [heq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := hdig_strip (u := 2) (v := t / 2) (by norm_num) le_rfl
    rw [show 2 * (t / 2) = t by ring] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have h_zeros : ‖∑' n : ℕ, (1 / (s - a n) - 1 / (s₂ - a n))‖ ≤
      (3 * Cz) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by
    set d : ℝ := σ - 1 / 2
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hd_le : d ≤ 3 / 2 := by dsimp [d]; linarith
    have hterm (n : ℕ) : ‖1 / (s - a n) - 1 / (s₂ - a n)‖ ≤
        (3 / d) * (1 / (1 + (t - (a n).im) ^ 2)) := by
      have hne1 : s - a n ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [s, ha_re n] at this; linarith
      have hne2 : s₂ - a n ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [s₂, ha_re n] at this; norm_num at this
      have halg : 1 / (s - a n) - 1 / (s₂ - a n) = ((2 - σ : ℝ) : ℂ) / ((s - a n) * (s₂ - a n)) := by
        have hsub : s₂ - s = ((2 - σ : ℝ) : ℂ) := by dsimp [s, s₂]; push_cast; ring
        field_simp [hne1, hne2]
        linear_combination hsub
      rw [halg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hns1 : ‖s - a n‖ ^ 2 = d ^ 2 + (t - (a n).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [s, d, ha_re n]; ring
      have hns2 : ‖s₂ - a n‖ ^ 2 = 9 / 4 + (t - (a n).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [s₂, ha_re n]; ring
      have hsq_ge : ((d / 2) * (1 + (t - (a n).im) ^ 2)) ^ 2 ≤ (‖s - a n‖ * ‖s₂ - a n‖) ^ 2 := by
        rw [mul_pow, mul_pow, hns1, hns2]
        set y : ℝ := (t - (a n).im) ^ 2
        have hy : 0 ≤ y := sq_nonneg _
        have hcoeff : 0 ≤ 1 - d ^ 2 / 4 := by nlinarith
        have hy2 : 0 ≤ (1 - d ^ 2 / 4) * y ^ 2 := mul_nonneg hcoeff (sq_nonneg y)
        nlinarith [sq_nonneg d, hy, hy2]
      have hprod_ge : (d / 2) * (1 + (t - (a n).im) ^ 2) ≤ ‖s - a n‖ * ‖s₂ - a n‖ :=
        le_of_sq_le_sq hsq_ge (by positivity)
      calc (2 - σ) / (‖s - a n‖ * ‖s₂ - a n‖)
          ≤ (3 / 2) / ((d / 2) * (1 + (t - (a n).im) ^ 2)) :=
            div_le_div₀ (by norm_num) (by linarith) (by positivity) hprod_ge
        _ = (3 / d) * (1 / (1 + (t - (a n).im) ^ 2)) := by field_simp [hd_pos.ne']
    obtain ⟨hsum_z, hbd_z⟩ := hCz_bd t
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖1 / (s - a n) - 1 / (s₂ - a n)‖) :=
      (hsum_z.mul_left (3 / d)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    calc ‖∑' n : ℕ, (1 / (s - a n) - 1 / (s₂ - a n))‖
        ≤ ∑' n : ℕ, ‖1 / (s - a n) - 1 / (s₂ - a n)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (3 / d) * (1 / (1 + (t - (a n).im) ^ 2)) :=
          hnorm_sum.tsum_le_tsum hterm (hsum_z.mul_left (3 / d))
      _ = (3 / d) * ∑' n : ℕ, 1 / (1 + (t - (a n).im) ^ 2) := tsum_mul_left
      _ ≤ (3 / d) * (Cz * Real.log (|t| + 2)) := mul_le_mul_of_nonneg_left hbd_z (by positivity)
      _ = (3 * Cz) * (Real.log (|t| + 2) / d) := by ring
  -- Combine all bounds
  have htotal : ‖negLogDerivZeta s‖ ≤
      C₂ + 1 + Cdig * Real.log (|t| + 2) + (3 * Cz) * (Real.log (|t| + 2) / (σ - 1 / 2)) +
      1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have heq_neg : negLogDerivZeta s = -(deriv riemannZeta s / riemannZeta s) := by
      unfold negLogDerivZeta; ring
    have heq_s1 : s - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by dsimp [s]; push_cast; ring
    have h1 : deriv riemannZeta s / riemannZeta s =
        (deriv riemannZeta s / riemannZeta s - deriv riemannZeta s₂ / riemannZeta s₂) +
        deriv riemannZeta s₂ / riemannZeta s₂ := by ring
    rw [heq_neg, norm_neg, h1, hdiff_eq, heq_s1]
    have ht1 := norm_add_le
      (-1 / (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) + 1 / (s₂ - 1) -
        (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s / 2 + 1) +
        (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s₂ / 2 + 1) +
        ∑' n : ℕ, (1 / (s - a n) - 1 / (s₂ - a n)))
      (deriv riemannZeta s₂ / riemannZeta s₂)
    have ht2 := norm_add_le
      (-1 / (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) + 1 / (s₂ - 1) -
        (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s / 2 + 1) +
        (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s₂ / 2 + 1))
      (∑' n : ℕ, (1 / (s - a n) - 1 / (s₂ - a n)))
    have ht3 := norm_add_le
      (-1 / (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) + 1 / (s₂ - 1) -
        (1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s / 2 + 1))
      ((1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s₂ / 2 + 1))
    have ht4 := norm_sub_le
      (-1 / (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) + 1 / (s₂ - 1))
      ((1 / 2 : ℂ) * AnalyticNumberTheory.AnalyticTools.Gamma.digamma (s / 2 + 1))
    have ht5 := norm_add_le
      (-1 / (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I))
      (1 / (s₂ - 1))
    have ht6 : ‖-1 / (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ = 1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      rw [norm_div, norm_neg, norm_one]
    linarith
  have hd_le2 : σ - 1 / 2 ≤ 2 := by linarith
  have hlog_div : Real.log (|t| + 2) ≤ 2 * (Real.log (|t| + 2) / (σ - 1 / 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith : 0 < σ - 1 / 2)]
    nlinarith
  have hconst_div : C₂ + 1 ≤ (2 * (C₂ + 1) / Real.log 2) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by
    have h1 : 1 ≤ Real.log (|t| + 2) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have h2 : (C₂ + 1) * 1 ≤ (C₂ + 1) * (Real.log (|t| + 2) / Real.log 2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (C₂ + 1) * (Real.log (|t| + 2) / Real.log 2) ≤
        (2 * (C₂ + 1) / Real.log 2) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by
      have : Real.log (|t| + 2) / Real.log 2 ≤ (2 / Real.log 2) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by
        calc Real.log (|t| + 2) / Real.log 2
            = (1 / Real.log 2) * Real.log (|t| + 2) := by ring
          _ ≤ (1 / Real.log 2) * (2 * (Real.log (|t| + 2) / (σ - 1 / 2))) :=
              mul_le_mul_of_nonneg_left hlog_div (by positivity)
          _ = (2 / Real.log 2) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by ring
      calc (C₂ + 1) * (Real.log (|t| + 2) / Real.log 2)
          ≤ (C₂ + 1) * ((2 / Real.log 2) * (Real.log (|t| + 2) / (σ - 1 / 2))) :=
            mul_le_mul_of_nonneg_left this (by linarith)
        _ = (2 * (C₂ + 1) / Real.log 2) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by ring
    linarith
  have h1_le_C : 1 ≤ C := by
    have hnn : 0 ≤ 2 * (C₂ + 1) / Real.log 2 + 2 * Cdig + 3 * Cz := by positivity
    dsimp [C]; linarith
  have hinv_nn : 0 ≤ 1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by positivity
  have hinv_le : 1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ C * (1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖) := by
    nlinarith
  have hCdig_le : Cdig * Real.log (|t| + 2) ≤ (2 * Cdig) * (Real.log (|t| + 2) / (σ - 1 / 2)) := by
    have := mul_le_mul_of_nonneg_left hlog_div hCdig_pos.le
    linarith
  have hlog_div_nn : 0 ≤ Real.log (|t| + 2) / (σ - 1 / 2) := by positivity
  calc ‖negLogDerivZeta s‖
      ≤ (2 * (C₂ + 1) / Real.log 2 + 2 * Cdig + 3 * Cz) * (Real.log (|t| + 2) / (σ - 1 / 2)) +
          1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by linarith
    _ ≤ C * (Real.log (|t| + 2) / (σ - 1 / 2)) + C * (1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖) := by
        dsimp [C]; nlinarith
    _ = C * (Real.log (|t| + 2) / (σ - 1 / 2) + 1 / ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I‖) := by ring

/-- Explicit `O(1 / δ^2)` bound on `∑_{k ≥ 1} Λ(k)^2 k^{-(1 + 2δ)}` for `0 < δ ≤ 1/2`. -/
theorem tsum_vonMangoldt_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ 1 / 2 →
      Summable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) ∧
      (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) ≤ C / δ ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C0 : ℝ := 2 * (Real.log 4 + 4) / Real.log 2
  refine ⟨C0, by dsimp [C0]; positivity, fun δ hδ0 hδ2 ↦ ?_⟩
  have hS1_sum : Summable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) := by
    have hlog_bd : ∀ k : ℕ, 1 ≤ k → (Real.log (k : ℝ)) ^ 2 ≤ (4 / δ ^ 2) * (k : ℝ) ^ δ := by
      intro k hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h1 : Real.log ((k : ℝ) ^ (δ / 2)) ≤ (k : ℝ) ^ (δ / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hkpos _)).trans (by linarith)
      rw [Real.log_rpow hkpos] at h1
      have h2 : Real.log (k : ℝ) ≤ (2 / δ) * (k : ℝ) ^ (δ / 2) := by
        have hδ' : 0 < δ / 2 := by positivity
        have := (le_div_iff₀' hδ').mpr h1
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      have hnn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      calc (Real.log (k : ℝ)) ^ 2 ≤ ((2 / δ) * (k : ℝ) ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ hnn h2 2
        _ = (4 / δ ^ 2) * ((k : ℝ) ^ (δ / 2) * (k : ℝ) ^ (δ / 2)) := by ring
        _ = (4 / δ ^ 2) * (k : ℝ) ^ δ := by rw [← Real.rpow_add hkpos]; congr 2; ring
    have hbase : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + δ))) := by
      have h := Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < 1 + δ)
      refine h.congr fun k ↦ by rw [Real.rpow_neg (Nat.cast_nonneg k)]
    refine (hbase.mul_left (4 / δ ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)) fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp; positivity
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hlam : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_le_log 2
      calc (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))
          ≤ ((4 / δ ^ 2) * (k : ℝ) ^ δ) * (k : ℝ) ^ (-(1 + 2 * δ)) :=
            mul_le_mul_of_nonneg_right (hlam.trans (hlog_bd k hkpos)) (by positivity)
        _ = (4 / δ ^ 2) * ((k : ℝ) ^ δ * (k : ℝ) ^ (-(1 + 2 * δ))) := by ring
        _ = (4 / δ ^ 2) * (k : ℝ) ^ (-(1 + δ)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hkpos)]; congr 2; ring
  refine ⟨hS1_sum, ?_⟩
  set r : ℝ := Real.exp (-(2 * δ * Real.log 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by dsimp [r]; rw [Real.exp_lt_one_iff]; nlinarith
  have h1mr_ge : δ * Real.log 2 ≤ 1 - r := by
    set x : ℝ := 2 * δ * Real.log 2
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_le1 : x ≤ 1 := by
      have hlt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      dsimp [x]; nlinarith
    have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) hexp
    have hsub : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have hne : 1 + x ≠ 0 := by linarith
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hne]; ring
      rw [heq]; exact div_le_div_of_nonneg_left hx_pos.le (by linarith) (by linarith)
    dsimp [r, x] at *
    linarith
  -- Dyadic shell bound: ∑_{2^m ≤ k < 2^(m+1)} Λ(k)^2 k^(-(1+2δ)) ≤ 2*(log 4 + 4)*log 2 * (m+1) * r^m
  have hshell (m : ℕ) :
      (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) ≤
        2 * (Real.log 4 + 4) * Real.log 2 * ((m + 1 : ℝ) * r ^ m) := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_pow : ((2 : ℝ) ^ m) ^ (-(1 + 2 * δ)) = ((2 : ℝ) ^ m)⁻¹ * r ^ m := by
      rw [Real.rpow_def_of_pos h2m_pos, Real.log_pow]
      dsimp [r]
      rw [← Real.exp_nat_mul]
      have hinv2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m : ℝ) * Real.log 2) := by
        rw [← Real.exp_log h2m_pos, ← Real.exp_neg, Real.log_pow]; congr 1; ring
      rw [hinv2, ← Real.exp_add]; congr 1; ring
    have hterm (k : ℕ) (hk : k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1))) :
        (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) ≤
          ((m + 1 : ℝ) * Real.log 2 * (((2 : ℝ) ^ m)⁻¹ * r ^ m)) * ArithmeticFunction.vonMangoldt k := by
      rw [Finset.mem_Ico] at hk
      have hk_ge : ((2 : ℝ) ^ m) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hk.2.le
      have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le h2m_pos hk_ge
      have hlam_le : ArithmeticFunction.vonMangoldt k ≤ (m + 1 : ℝ) * Real.log 2 := by
        calc ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_le_log hk_pos hk_le
          _ = (m + 1 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      have hpow_le : (k : ℝ) ^ (-(1 + 2 * δ)) ≤ ((2 : ℝ) ^ m)⁻¹ * r ^ m := by
        rw [← h2m_pow]
        exact Real.rpow_le_rpow_of_nonpos h2m_pos hk_ge (by linarith)
      rw [sq]
      calc ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(1 + 2 * δ))
          = (ArithmeticFunction.vonMangoldt k * (k : ℝ) ^ (-(1 + 2 * δ))) * ArithmeticFunction.vonMangoldt k := by ring
        _ ≤ ((m + 1 : ℝ) * Real.log 2 * (((2 : ℝ) ^ m)⁻¹ * r ^ m)) * ArithmeticFunction.vonMangoldt k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hlam_le hpow_le (Real.rpow_nonneg hk_pos.le _) (by positivity))
              ArithmeticFunction.vonMangoldt_nonneg
    have hsum_lam : (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (ArithmeticFunction.vonMangoldt k : ℝ)) ≤
        (Real.log 4 + 4) * ((2 : ℝ) ^ (m + 1)) := by
      have hsub : Finset.Ico (2 ^ m) (2 ^ (m + 1)) ⊆ Finset.range (2 ^ (m + 1)) := by
        intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2
      calc (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (ArithmeticFunction.vonMangoldt k : ℝ))
          ≤ ∑ k ∈ Finset.range (2 ^ (m + 1)), (ArithmeticFunction.vonMangoldt k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ (Real.log 4 + 4) * ((2 ^ (m + 1) : ℕ) : ℝ) := Chebyshev.sum_range_vonMangoldt_le (2 ^ (m + 1))
        _ = (Real.log 4 + 4) * ((2 : ℝ) ^ (m + 1)) := by push_cast; rfl
    calc (∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
            (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)))
        ≤ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
            ((m + 1 : ℝ) * Real.log 2 * (((2 : ℝ) ^ m)⁻¹ * r ^ m)) * ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum hterm
      _ = ((m + 1 : ℝ) * Real.log 2 * (((2 : ℝ) ^ m)⁻¹ * r ^ m)) *
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (ArithmeticFunction.vonMangoldt k : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((m + 1 : ℝ) * Real.log 2 * (((2 : ℝ) ^ m)⁻¹ * r ^ m)) *
            ((Real.log 4 + 4) * ((2 : ℝ) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hsum_lam (by positivity)
      _ = 2 * (Real.log 4 + 4) * Real.log 2 * ((m + 1 : ℝ) * r ^ m) := by
          rw [pow_succ]; field_simp [h2m_pos.ne']
  -- Sum over M shells covers range (2 ^ M)
  have hgeom_sum : HasSum (fun m : ℕ ↦ ((m + 1 : ℝ) * r ^ m)) (1 / (1 - r) ^ 2) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt1)
    have h2 := hasSum_geometric_of_lt_one hr_pos.le hr_lt1
    have hadd := h1.add h2
    have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
      have hne : 1 - r ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hval] at hadd
    refine hadd.congr_fun fun m ↦ by ring
  have hfin_pow : ∀ M : ℕ,
      (∑ k ∈ Finset.range (2 ^ M),
        (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) ≤ C0 / δ ^ 2 := by
    intro M
    have hpart : (∑ k ∈ Finset.range (2 ^ M),
          (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) =
        ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← ih]
        have heq_Ico : Finset.range (2 ^ (M + 1)) = Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [heq_Ico, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro k hk1 hk2; rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hpart]
    have h1 : (∑ m ∈ Finset.range M, ((m + 1 : ℝ) * r ^ m)) ≤ 1 / (1 - r) ^ 2 :=
      (hgeom_sum.summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)).trans_eq hgeom_sum.tsum_eq
    have h2 : 1 / (1 - r) ^ 2 ≤ 1 / (Real.log 2 ^ 2 * δ ^ 2) := by
      have hsq : (δ * Real.log 2) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by positivity) h1mr_ge 2
      have heq : (δ * Real.log 2) ^ 2 = Real.log 2 ^ 2 * δ ^ 2 := by ring
      rw [heq] at hsq
      exact one_div_le_one_div_of_le (by positivity) hsq
    calc (∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
            (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)))
        ≤ ∑ m ∈ Finset.range M, 2 * (Real.log 4 + 4) * Real.log 2 * ((m + 1 : ℝ) * r ^ m) :=
          Finset.sum_le_sum fun m _ ↦ hshell m
      _ = 2 * (Real.log 4 + 4) * Real.log 2 * ∑ m ∈ Finset.range M, ((m + 1 : ℝ) * r ^ m) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.log 4 + 4) * Real.log 2 * (1 / (Real.log 2 ^ 2 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = C0 / δ ^ 2 := by dsimp [C0]; field_simp [hlog2.ne', hδ0.ne']
  have hfin_all : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) ≤ C0 / δ ^ 2 := by
    intro N
    have hle : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ ↦ by positivity).trans
      (hfin_pow N)
  exact le_of_tendsto hS1_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hfin_all)

end GouQualitativeRatiosSquareIntervals
