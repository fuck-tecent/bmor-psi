import Conjectures.Tfc.Tf029.CriticalProfileUpperLimit
import Conjectures.Tfc.Tf029.CriticalProfilePartialExpansion
import Conjectures.Tfc.Tf029.CriticalProfileFiniteForm
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original logarithmic Lm recovery and the full nonradial maximum

F042 / TF029, original Sections 6 and 7. Every original-ground choice supplies
the actual capture and upper bound on one strict subsequence. The actual legal
restored pre-recovery limit trial has the paid genuine logarithmic slope; its
finite-alpha comparison excludes any deficient Lm moment, including m<1.
Every finite-near NONRADIAL full-class competitor then has its actual first-order
limit and legal original comparison. Infinite-near members have bottom energy.
Maximizing status is a conclusion. Original finite-alpha existence, nonvacuous
attainment and the remaining power/root convergence conclusions are separate
obligations; no chosen branch or existence premise replaces those final targets.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Scalar passage from an actual convergent trial and the exact eventual
upper property. No finite-real limsup or convergence of the upper sequence. -/
private theorem limit_le_of_comparison_and_upper {F G : ℕ → ℝ} {L U : ℝ}
    (hF : Tendsto F atTop (𝓝 L)) (hcompare : ∀ᶠ n in atTop, F n ≤ G n)
    (hupper : ∀ epsilon > 0, ∀ᶠ n in atTop, G n < U + epsilon) : L ≤ U := by
  by_contra hnot
  have hgap : U < L := lt_of_not_ge hnot
  let epsilon : ℝ := (L - U) / 2
  have hepsilon : 0 < epsilon := half_pos (sub_pos.mpr hgap)
  have hthreshold : U + epsilon < L := by dsimp only [epsilon]; linarith
  have hlower : ∀ᶠ n in atTop, U + epsilon < F n :=
    hF.eventually (lt_mem_nhds hthreshold)
  obtain ⟨n, hn⟩ := (hlower.and (hcompare.and (hupper epsilon hepsilon))).exists
  have hlow := hn.1
  have hle := hn.2.1
  have hup := hn.2.2
  linarith

/-- Original Sections 6-7 on the SAME actual subsequence for arbitrary original
state choices. Full nonradial maximizing status and Lm equality are conclusions;
there is no target compactness, normalized-equation or maximum premise. -/
theorem every_original_ground_maximizing_subsequence {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ IsGlobalMaximizer N (2 / p) rho ∧
      AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      Tendsto (fun n => massL2
        (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) - rho)) atTop (𝓝 0) := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hM, hstrong, hfinite, hupper⟩ :=
    every_original_ground_upper_subsequence hN hp ha hu
  let f : ℕ → Profile N := fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))
  have hclass (n : ℕ) : DensityClass N (2 / p) (f n) :=
    every_original_centered_density_class (hu (sigma n))
  have hstrongF : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0) := hstrong
  have hpos (n : ℕ) : 0 < alpha (sigma n) := (hu (sigma n)).isAdmissible.alpha_pos
  have halpha : Tendsto (fun n => alpha (sigma n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.comp hsigma.tendsto_atTop, Eventually.of_forall hpos⟩
  have hU : ∀ epsilon > 0, ∀ᶠ n in atTop,
      (AlphaZero.pairEnergy (rieszKernel N (alpha (sigma n))) (f n) (f n) - 1) / alpha (sigma n) <
        AlphaZero.criticalForm rho + epsilon := hupper
  have hrestored : Tendsto (fun n =>
      (densityRestoringQuotient p rho (alpha (sigma n)) - 1) / alpha (sigma n)) atTop
      (𝓝 (AlphaZero.criticalForm rho - p * Real.log (localLq (2 / p) rho) /
        ((N : ℝ) * (p - 1)))) := by
    simpa only [Function.comp_def] using
      (partial_limit_restored_first_order_tendsto hN hp hclass hrho_m hrho_two hM
        hrho_nonnegative hfinite hstrongF).comp halpha
  have hrestoredCompare : ∀ᶠ n in atTop,
      (densityRestoringQuotient p rho (alpha (sigma n)) - 1) / alpha (sigma n) ≤
        (AlphaZero.pairEnergy (rieszKernel N (alpha (sigma n))) (f n) (f n) - 1) / alpha (sigma n) := by
    apply Eventually.of_forall
    intro n
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (original_centered_pairEnergy_ge_restored hN hp (hu (sigma n))
        hrho_nonnegative hrho_m hrho_two hM) 1) (hpos n).le
  have hrestoredBound := limit_le_of_comparison_and_upper hrestored hrestoredCompare hU
  have hApos : 0 < localLq (2 / p) rho :=
    partial_moment_pos (zero_lt_one.trans hp) hrho_nonnegative hrho_m hrho_two hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hd : 0 < (N : ℝ) * (p - 1) := mul_pos hNr (sub_pos.mpr hp)
  have hAmge : 1 ≤ localLq (2 / p) rho := by
    by_contra hnot
    have hAless : localLq (2 / p) rho < 1 := lt_of_not_ge hnot
    have hlog : Real.log (localLq (2 / p) rho) < 0 := Real.log_neg hApos hAless
    have hgain : p * Real.log (localLq (2 / p) rho) / ((N : ℝ) * (p - 1)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans hp) hlog) hd
    linarith
  have hAmEq : localLq (2 / p) rho = 1 := le_antisymm hAm hAmge
  have hrhoClass : DensityClass N (2 / p) rho :=
    ⟨hrho_nonnegative, hrho_m, hrho_two, hAmEq, hM⟩
  have hdominates : ∀ tau : Profile N, DensityClass N (2 / p) tau →
      extendedEnergy tau ≤ extendedEnergy rho := by
    intro tau htau
    by_cases htauFinite : FiniteNearForm tau
    · have htrial : Tendsto (fun n =>
          (AlphaZero.pairEnergy (rieszKernel N (alpha (sigma n))) tau tau - 1) / alpha (sigma n)) atTop
          (𝓝 (AlphaZero.criticalForm tau)) := by
        simpa only [Function.comp_def] using
          (full_class_pairEnergy_first_order_tendsto hN hp htau htauFinite).comp halpha
      have htrialCompare : ∀ᶠ n in atTop,
          (AlphaZero.pairEnergy (rieszKernel N (alpha (sigma n))) tau tau - 1) / alpha (sigma n) ≤
            (AlphaZero.pairEnergy (rieszKernel N (alpha (sigma n))) (f n) (f n) - 1) / alpha (sigma n) := by
        apply Eventually.of_forall
        intro n
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (original_centered_pairEnergy_ge_every_density hN hp (hu (sigma n)) htau) 1)
          (hpos n).le
      have hbound : AlphaZero.criticalForm tau ≤ AlphaZero.criticalForm rho :=
        limit_le_of_comparison_and_upper htrial htrialCompare hU
      rw [extendedEnergy_eq_coe htauFinite, extendedEnergy_eq_coe hfinite]
      exact_mod_cast hbound
    · rw [extendedEnergy_eq_bot htauFinite]
      exact bot_le
  have hmax : IsGlobalMaximizer N (2 / p) rho := ⟨hrhoClass, hfinite, hdominates⟩
  exact ⟨sigma, hsigma, rho, hrho_radial, hmax, hrho_measurable, hpoint, hstrong⟩

end TfcTf000.CriticalProfile
