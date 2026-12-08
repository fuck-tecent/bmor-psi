import Mathlib

/-!
Region WT of the kernel plan: a smooth plateau in the logarithmic variable (copied from the
verified package for kc-radical-large-conductor-primes).
-/

namespace KcKer

open MeasureTheory

/-- Smooth plateau in the logarithmic variable: equal to 1 on [α, β] and to 0 outside
(α - δ, β + δ). -/
noncomputable def wt (α β δ : ℝ) (v : ℝ) : ℝ :=
  Real.smoothTransition ((v - α) / δ + 1) - Real.smoothTransition ((v - β) / δ)

theorem wt_contDiff (α β δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (wt α β δ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (v - α) / δ + 1) :=
    ((contDiff_id.sub contDiff_const).div_const δ).add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (v - β) / δ) :=
    (contDiff_id.sub contDiff_const).div_const δ
  exact (Real.smoothTransition.contDiff.comp h1).sub (Real.smoothTransition.contDiff.comp h2)

theorem wt_eq_one {α β δ : ℝ} (hδ : 0 < δ) {v : ℝ} (h1 : α ≤ v) (h2 : v ≤ β) :
    wt α β δ v = 1 := by
  have e1 : Real.smoothTransition ((v - α) / δ + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      have : 0 ≤ (v - α) / δ := div_nonneg (by linarith) hδ.le
      linarith)
  have e2 : Real.smoothTransition ((v - β) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  simp only [wt, e1, e2, sub_zero]

theorem wt_eq_zero {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) {v : ℝ}
    (h : v ≤ α - δ ∨ β + δ ≤ v) : wt α β δ v = 0 := by
  rcases h with h | h
  · have e1 : Real.smoothTransition ((v - α) / δ + 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have : (v - α) / δ ≤ -1 := by
          rw [div_le_iff₀ hδ]
          linarith
        linarith)
    have e2 : Real.smoothTransition ((v - β) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    simp only [wt, e1, e2, sub_zero]
  · have e1 : Real.smoothTransition ((v - α) / δ + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        have : 0 ≤ (v - α) / δ := div_nonneg (by linarith) hδ.le
        linarith)
    have e2 : Real.smoothTransition ((v - β) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ hδ]
        linarith)
    simp only [wt, e1, e2, sub_self]

theorem wt_mem_Icc {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) (v : ℝ) :
    0 ≤ wt α β δ v ∧ wt α β δ v ≤ 1 := by
  by_cases hv : v ≤ β
  · have e2 : Real.smoothTransition ((v - β) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    simp only [wt, e2, sub_zero]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have e1 : Real.smoothTransition ((v - α) / δ + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        have : 0 ≤ (v - α) / δ := div_nonneg (by linarith) hδ.le
        linarith)
    simp only [wt, e1]
    have a := Real.smoothTransition.nonneg ((v - β) / δ)
    have b := Real.smoothTransition.le_one ((v - β) / δ)
    constructor <;> linarith

theorem wt_tsupport {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) :
    tsupport (wt α β δ) ⊆ Set.Icc (α - δ) (β + δ) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  by_contra hc
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
  exact (Function.mem_support.mp hv) (wt_eq_zero hδ hαβ (hc.imp le_of_lt le_of_lt))

theorem wt_integral_norm_le {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) :
    (∫ x : ℝ, ‖wt α β δ x‖) ≤ β - α + 2 * δ := by
  have hle : ∀ x : ℝ, ‖wt α β δ x‖ ≤
      Set.indicator (Set.Icc (α - δ) (β + δ)) (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (α - δ) (β + δ)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (wt_mem_Icc hδ hαβ x).1]
      exact (wt_mem_Icc hδ hαβ x).2
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have h0 : wt α β δ x = 0 := wt_eq_zero hδ hαβ (hx.imp le_of_lt le_of_lt)
      rw [h0, norm_zero]
  have hint : Integrable (Set.indicator (Set.Icc (α - δ) (β + δ)) (fun _ => (1 : ℝ))) :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  calc (∫ x : ℝ, ‖wt α β δ x‖)
      ≤ ∫ x : ℝ, Set.indicator (Set.Icc (α - δ) (β + δ)) (fun _ => (1 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg _)) hint
          (Filter.Eventually.of_forall hle)
    _ = β - α + 2 * δ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring

theorem wt_aux_phi3_zero {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 3 Real.smoothTransition x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have h : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h.iteratedDeriv_eq 3, iteratedDeriv_const]
    simp
  · have h : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [h.iteratedDeriv_eq 3, iteratedDeriv_const]
    simp

theorem wt_aux_phi3_cont : Continuous (iteratedDeriv 3 Real.smoothTransition) :=
  ContDiff.continuous_iteratedDeriv 3 (Real.smoothTransition.contDiff (n := ⊤))
    (WithTop.coe_le_coe.mpr le_top)

theorem wt_aux_phi3_integrable : Integrable (iteratedDeriv 3 Real.smoothTransition) :=
  wt_aux_phi3_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc (fun _ hx => wt_aux_phi3_zero hx))

theorem wt_aux_iterDeriv (a c : ℝ) :
    iteratedDeriv 3 (fun v : ℝ => Real.smoothTransition (a * v + c)) =
      fun v => a ^ 3 * iteratedDeriv 3 Real.smoothTransition (a * v + c) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.smoothTransition (y + c)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h1 : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (fun y : ℝ => Real.smoothTransition (y + c)) :=
    h0.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 := iteratedDeriv_comp_const_mul h1 a
  have h3 : iteratedDeriv 3 (fun y : ℝ => Real.smoothTransition (y + c)) =
      fun t => iteratedDeriv 3 Real.smoothTransition (t + c) :=
    iteratedDeriv_comp_add_const 3 Real.smoothTransition c
  rw [h3] at h2
  exact h2

theorem wt_aux_deriv3_eq (α β δ v : ℝ) :
    iteratedDeriv 3 (wt α β δ) v =
      δ⁻¹ ^ 3 * (iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * v + (1 - α / δ)) -
        iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * v + (-β / δ))) := by
  have hc : ∀ c : ℝ, ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞)
      (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + c)) := by
    intro c
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + c)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    exact h0.of_le (WithTop.coe_le_coe.mpr le_top)
  have hw : wt α β δ = (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + (1 - α / δ))) -
      (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + (-β / δ))) := by
    funext x
    simp only [wt, Pi.sub_apply]
    congr 2 <;> ring
  rw [hw, iteratedDeriv_sub (hc _).contDiffAt (hc _).contDiffAt, wt_aux_iterDeriv,
    wt_aux_iterDeriv]
  ring

/-- The third derivative of the plateau has mass of order δ^(-2), uniformly in α and β. -/
theorem wt_deriv3 : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ α β δ : ℝ, α ≤ β → 0 < δ →
    (∫ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖) ≤ C₃ / δ ^ 2 := by
  refine ⟨2 * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖,
    mul_nonneg zero_le_two (integral_nonneg (fun x => norm_nonneg _)), ?_⟩
  intro α β δ _ hδ
  have hGi : Integrable (fun x : ℝ => ‖iteratedDeriv 3 Real.smoothTransition x‖) :=
    wt_aux_phi3_integrable.norm
  have hshift : ∀ c : ℝ,
      (∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + c)‖) =
        δ * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ := by
    intro c
    have h1 := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (y + c)‖) δ⁻¹
    have h2 := integral_add_right_eq_self
      (fun y : ℝ => ‖iteratedDeriv 3 Real.smoothTransition y‖) c (μ := volume)
    rw [h2, inv_inv, abs_of_pos hδ, smul_eq_mul] at h1
    exact h1
  have hshifti : ∀ c : ℝ,
      Integrable (fun x : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + c)‖) := by
    intro c
    exact (hGi.comp_add_right c).comp_mul_left' (inv_ne_zero hδ.ne')
  have hpt : ∀ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖ ≤
      δ⁻¹ ^ 3 * (‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (1 - α / δ))‖ +
        ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (-β / δ))‖) := by
    intro x
    rw [wt_aux_deriv3_eq, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  calc (∫ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖)
      ≤ ∫ x : ℝ, δ⁻¹ ^ 3 *
          (‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (1 - α / δ))‖ +
            ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (-β / δ))‖) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg _))
          (((hshifti _).add (hshifti _)).const_mul _) (Filter.Eventually.of_forall hpt)
    _ = δ⁻¹ ^ 3 * (δ * (∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) +
          δ * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) := by
        rw [integral_const_mul, integral_add (hshifti _) (hshifti _), hshift, hshift]
    _ = (2 * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) / δ ^ 2 := by
        field_simp
        ring

end KcKer
