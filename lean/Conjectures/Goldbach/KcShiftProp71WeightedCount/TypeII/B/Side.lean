import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Basic

/-! Block H-B, Steps 6 and 7 of Section 4 (paper p. 28 to 29), in abstract form: the weighted
mean value `I(σ)` of a product `B · M · N` of three Dirichlet polynomials, where `|B| ≤ C_B`,
the product `M N` satisfies the weighted mean value theorem (Lemma 4.2), `M` is small on the
frequencies `|τ| ≤ x³` (condition (d*)), the frequencies where `B` is large have small measure
in every window of length `2x²` (Lemma 4.3), and `N` satisfies the large sieve inequality on
sets of small measure (Lemma 4.5). -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-- The exceptional set of Step 7 in the window around `σ/2`. -/
def excSet (x s ρ : ℝ) (Bs : ℝ → ℂ) : Set ℝ :=
  Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) ∩ {τ | ρ < ‖Bs τ‖}

lemma measurableSet_excSet (x s ρ : ℝ) (Bs : ℝ → ℂ) (hB : Continuous Bs) :
    MeasurableSet (excSet x s ρ Bs) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const hB.measurable.norm)

/-- Bound for all `σ`. -/
theorem side_big {T U S₂ CB : ℝ} (hT : 0 < T) (hCB : 0 ≤ CB) (s : ℝ)
    (Bs Ms Ns P : ℝ → ℂ) (hBc : Continuous Bs) (hMc : Continuous Ms) (hNc : Continuous Ns)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖Ms τ * Ns τ‖)
    (hB : ∀ τ, ‖Bs τ‖ ≤ CB) (CMN : ℝ) (hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ CMN)
    (hMV : ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤ 80 * (T + U) * S₂) :
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ CB ^ 2 * (80 * (T + U) * S₂) := by
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  have hint2 : Integrable (fun τ => CB ^ 2 * (wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2)) :=
    hint.const_mul _
  calc ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2
      ≤ ∫ τ, CB ^ 2 * (wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ =>
          mul_nonneg (wt_nonneg hT _ _) (by positivity)) hint2
          (Filter.Eventually.of_forall fun τ => ?_)
        simp only
        rw [hP τ, mul_pow]
        have h1 : ‖Bs τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB τ) 2
        have h2 := wt_nonneg hT (s / 2) τ
        have h3 : 0 ≤ ‖Ms τ * Ns τ‖ ^ 2 := by positivity
        nlinarith [mul_nonneg h2 h3]
    _ = CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 := integral_const_mul _ _
    _ ≤ CB ^ 2 * (80 * (T + U) * S₂) := mul_le_mul_of_nonneg_left hMV (by positivity)

/-- Bound for `|σ| ≤ x`: the three parts of Step 7. -/
theorem side_small {T U S₂ CB KM ρ mT x : ℝ} (hT : 0 < T) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM)
    (hρ : 0 ≤ ρ) (hx : 2 ≤ x) (hTx : T ≤ x ^ 2) (s : ℝ) (hs : |s| ≤ x)
    (Bs Ms Ns P : ℝ → ℂ) (hBc : Continuous Bs) (hMc : Continuous Ms) (hNc : Continuous Ns)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖Ms τ * Ns τ‖)
    (hB : ∀ τ, ‖Bs τ‖ ≤ CB) (CMN : ℝ) (hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ CMN)
    (hMV : ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤ 80 * (T + U) * S₂)
    (hTail : ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤
      304 * (T / x ^ 2) ^ 3 * (T + U) * S₂)
    (hM : ∀ τ, |τ| ≤ x ^ 3 → ‖Ms τ‖ ≤ KM)
    (hExc : volume.real (excSet x s ρ Bs) ≤ mT)
    (KN : ℝ)
    (hLS : ∀ T₀ : ℝ, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) →
      volume.real E ≤ mT → ∫ τ in E, ‖Ns τ‖ ^ 2 ≤ KN) :
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S₂) + ρ ^ 2 * (80 * (T + U) * S₂) +
        CB ^ 2 * KM ^ 2 * KN := by
  set Jc : Set ℝ := {τ | x ^ 2 < |τ - s / 2|} with hJc
  set E := excSet x s ρ Bs with hE
  have hJcm : MeasurableSet Jc :=
    measurableSet_lt measurable_const ((measurable_id.sub_const _).abs)
  have hEm : MeasurableSet E := measurableSet_excSet x s ρ Bs hBc
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  set g : ℝ → ℝ := fun τ => wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 with hg
  set f₁ : ℝ → ℝ := Jc.indicator (fun τ => CB ^ 2 * g τ) with hf₁
  set f₂ : ℝ → ℝ := fun τ => ρ ^ 2 * g τ with hf₂
  set f₃ : ℝ → ℝ := E.indicator (fun τ => CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2) with hf₃
  have hi₁ : Integrable f₁ := (hint.const_mul _).indicator hJcm
  have hi₂ : Integrable f₂ := hint.const_mul _
  have hEsub : E ⊆ Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) := Set.inter_subset_left
  have hi₃ : Integrable f₃ := by
    rw [hf₃, integrable_indicator_iff hEm]
    exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set hEsub)
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)
  have hpt : ∀ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ f₁ τ + f₂ τ + f₃ τ := by
    intro τ
    have hw0 := wt_nonneg hT (s / 2) τ
    have hw1 := wt_le_one hT (s / 2) τ
    have hf₁0 : 0 ≤ f₁ τ := Set.indicator_nonneg (fun τ _ => mul_nonneg (by positivity) (hg0 τ)) τ
    have hf₂0 : 0 ≤ f₂ τ := mul_nonneg (by positivity) (hg0 τ)
    have hf₃0 : 0 ≤ f₃ τ := Set.indicator_nonneg (fun τ _ => by positivity) τ
    rw [hP τ, mul_pow]
    have hB2 : ‖Bs τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB τ) 2
    by_cases h1 : τ ∈ Jc
    · have : f₁ τ = CB ^ 2 * g τ := Set.indicator_of_mem h1 _
      have h3 : 0 ≤ ‖Ms τ * Ns τ‖ ^ 2 := by positivity
      have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₁ τ := by
        rw [this, hg]
        nlinarith [mul_nonneg hw0 h3]
      linarith
    · have hJ : τ ∈ Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) := by
        simp only [hJc, Set.mem_setOf_eq, not_lt] at h1
        rw [Set.mem_Icc]
        constructor <;> linarith [abs_le.mp h1]
      by_cases h2 : ‖Bs τ‖ ≤ ρ
      · have hρ2 : ‖Bs τ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h3 : 0 ≤ ‖Ms τ * Ns τ‖ ^ 2 := by positivity
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₂ τ := by
          rw [hf₂, hg]
          nlinarith [mul_nonneg hw0 h3]
        linarith
      · push Not at h2
        have hτE : τ ∈ E := ⟨hJ, h2⟩
        have : f₃ τ = CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2 := Set.indicator_of_mem hτE _
        have hτ : |τ| ≤ x ^ 3 := by
          rw [Set.mem_Icc] at hJ
          have hs' := abs_le.mp hs
          have hx3 : x / 2 + x ^ 2 ≤ x ^ 3 := by nlinarith
          rw [abs_le]
          constructor <;> nlinarith
        have hMτ := hM τ hτ
        have hM2 : ‖Ms τ‖ ^ 2 ≤ KM ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMτ 2
        have hN2 : 0 ≤ ‖Ns τ‖ ^ 2 := by positivity
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₃ τ := by
          rw [this, norm_mul, mul_pow]
          have e1 : ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2) ≤ CB ^ 2 * (KM ^ 2 * ‖Ns τ‖ ^ 2) :=
            mul_le_mul hB2 (mul_le_mul_of_nonneg_right hM2 hN2) (by positivity) (by positivity)
          have e2 : 0 ≤ ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hw1 e2]
        linarith
  have hlhs : Integrable (fun τ => wt T (s / 2) τ * ‖P τ‖ ^ 2) := by
    refine Integrable.mono' ((hi₁.add hi₂).add hi₃) ?_ (Filter.Eventually.of_forall fun τ => ?_)
    · have hPm : AEStronglyMeasurable (fun τ => ‖P τ‖ ^ 2) volume := by
        have : (fun τ => ‖P τ‖ ^ 2) = fun τ => (‖Bs τ‖ * ‖Ms τ * Ns τ‖) ^ 2 := by
          funext τ; rw [hP τ]
        rw [this]
        exact (Continuous.aestronglyMeasurable (by fun_prop))
      exact (continuous_wt hT (s / 2)).aestronglyMeasurable.mul hPm
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_nonneg hT _ _) (by positivity))]
      exact hpt τ
  have h1 : ∫ τ, f₁ τ ≤ CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S₂) := by
    rw [hf₁, integral_indicator hJcm, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hTail (by positivity)
  have h2 : ∫ τ, f₂ τ ≤ ρ ^ 2 * (80 * (T + U) * S₂) := by
    rw [hf₂, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMV (by positivity)
  have h3 : ∫ τ, f₃ τ ≤ CB ^ 2 * KM ^ 2 * KN := by
    rw [hf₃, integral_indicator hEm, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine hLS (s / 2 - x ^ 2) E hEm (hEsub.trans (Set.Icc_subset_Icc le_rfl (by nlinarith))) hExc
  calc ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ ∫ τ, (f₁ τ + f₂ τ + f₃ τ) :=
        integral_mono hlhs ((hi₁.add hi₂).add hi₃) hpt
    _ = (∫ τ, f₁ τ) + (∫ τ, f₂ τ) + ∫ τ, f₃ τ := by
        have e1 : Integrable (fun τ => f₁ τ + f₂ τ) := hi₁.add hi₂
        rw [integral_add e1 hi₃, integral_add hi₁ hi₂]
    _ ≤ _ := by linarith

end KcShiftTII.HB
