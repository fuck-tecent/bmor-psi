import Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf039.CriticalProfileConcentration
import Conjectures.Tfc.Tf039.CriticalProfileFarCompactness
import Conjectures.Tfc.Tf039.CriticalProfileFiniteForm
import Conjectures.Tfc.Tf039.CriticalProfilePartialExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual original first-order upper bound with the negative near sign

F042 / TF029, original (4.2). The true moving near Fatou bound is consumed
only after actual concentration exclusion recovered unit L2 and finite
near form. The actual whole far convergence and the original Gamma limits
then give the exact eventual upper-bound property, even when the sequence's
positive near integrals are unbounded. The original-ground theorem derives
all profile capture inputs on the SAME subsequence. No maximizing-limit,
Lm recovery, original existence or finite-real limsup premise is supplied.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The literal source energy upper bound for full-class sequence profiles
and the actual limit before mass recovery. Lm equality of that limit is not assumed. -/
theorem unit_class_first_order_eventual_upper {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hparams : ∀ n, (AlphaZero.zeroParameters N p (2 * p) (alpha n)).IsAdmissible)
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hnonnegative : NonnegativeAE rho) (hfinite : FiniteNearForm rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) :
    ∀ epsilon > 0, ∀ᶠ n in atTop,
      (AlphaZero.pairEnergy (rieszKernel N (alpha n)) (f n) (f n) - 1) / alpha n <
        AlphaZero.criticalForm rho + epsilon := by
  let v : ℕ → ℝ := fun n => AlphaZero.nearTranslationIntegral (alpha n) (f n)
  let c : ℕ → ℝ := fun n => rieszConstant N (alpha n) / (2 * alpha n)
  let c0 : ℝ := 1 / (2 * AlphaZero.sphereCoefficient N)
  let A : ℝ := AlphaZero.nearTranslationIntegral 0 rho
  let H : ℕ → ℝ := fun n => (AlphaZero.kernelMassFactor N (alpha n) - 1) / alpha n +
    (rieszConstant N (alpha n) / alpha n) * AlphaZero.farCorrelationIntegral (alpha n) (f n)
  let H0 : ℝ := AlphaZero.firstCoefficient N +
    (1 / AlphaZero.sphereCoefficient N) * AlphaZero.farCorrelationIntegral 0 rho
  have hpos : ∀ n, 0 < alpha n := fun n => (hparams n).alpha_pos
  have haN : ∀ n, alpha n < (N : ℝ) := fun n => (hparams n).alpha_lt_N
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hpos⟩
  have hmass := (AlphaZero.kernelMassFactor_first_order hN).comp hright
  have hratio := (AlphaZero.rieszConstant_div_alpha_tendsto hN).comp hright
  have hfar := actual_unit_class_far_tendsto hN hp ha hclass hrho hM hnonnegative hstrong
  have hH : Tendsto H atTop (𝓝 H0) := by
    simpa only [H, H0, Function.comp_def] using hmass.add (hratio.mul hfar)
  have hc : ∀ n, 0 ≤ c n := fun n =>
    (div_pos (rieszConstant_pos (hpos n) (haN n)) (mul_pos two_pos (hpos n))).le
  have hc0 : 0 ≤ c0 :=
    (div_pos zero_lt_one (mul_pos two_pos (AlphaZero.sphereCoefficient_pos hN))).le
  have hclim : Tendsto c atTop (𝓝 c0) := by
    simpa only [c, c0, Function.comp_def, div_div, mul_comm] using hratio.div_const 2
  have hv : ∀ n, 0 ≤ v n := fun n => AlphaZero.nearTranslationIntegral_nonneg (alpha n) (f n)
  have hA : 0 ≤ A := AlphaZero.nearTranslationIntegral_nonneg 0 rho
  have hIzero : Integrable (fun z => AlphaZero.criticalNearKernel N 0 z *
      AlphaZero.translationError rho z) (lebesgue N) := hfinite
  have hzero : ENNReal.ofReal A = AlphaZero.extendedNearTranslationIntegral 0 rho :=
    ofReal_integral_eq_lintegral_ofReal hIzero
      (Eventually.of_forall fun z => AlphaZero.criticalNearIntegrand_nonneg 0 rho z)
  have hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop := by
    have hraw := AlphaZero.critical_near_fatou_of_unit_density_limit hN ha hpos haN
      (fun n => ⟨(hclass n).memLp_two, (hclass n).moment_two⟩) hrho hM hstrong
    rw [← hzero] at hraw
    have hseq : (fun n => AlphaZero.extendedNearTranslationIntegral (alpha n) (f n)) =
        (fun n => ENNReal.ofReal (v n)) := by
      funext n
      exact (AlphaZero.nearTranslationIntegral_ofReal_eq hN (hpos n) (haN n) (hclass n).memLp_two).symm
    rw [hseq] at hraw
    exact hraw
  have hnegative := AlphaZero.negative_near_eventual_upper hc hv hc0 hA hclim hfatou
  have hidentity (n : ℕ) :
      (AlphaZero.pairEnergy (rieszKernel N (alpha n)) (f n) (f n) - 1) / alpha n =
        H n - c n * v n := by
    have hraw := (AlphaZero.pairEnergy_first_order_identity hN (hpos n) (haN n)
      (hclass n).memLp_two ((hclass n).riesz_pair_integrable (hparams n))).2
    rw [(hclass n).moment_two, mul_one] at hraw
    rw [hraw]
    dsimp only [H, c, v]
    ring
  have hJ : AlphaZero.criticalForm rho = H0 - c0 * A := by
    dsimp only [AlphaZero.criticalForm, H0, c0, A]
    rw [hM]
    ring
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hHupper : ∀ᶠ n in atTop, H n < H0 + epsilon / 2 :=
    hH.eventually (gt_mem_nhds (lt_add_of_pos_right H0 heps2))
  filter_upwards [hHupper, hnegative (epsilon / 2) heps2] with n hHn hnegativeN
  rw [hidentity n, hJ]
  linarith

/-- EVERY original ground choice gives this capture and literal pair-energy
upper bound on ONE common subsequence. No target limit or ground existence
is assumed. The still possibly deficient Lm integral remains visible. -/
theorem every_original_ground_upper_subsequence {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N) ∧ localLq (2 / p) rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho = 1 ∧
      Tendsto (fun n => massL2
        (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) - rho)) atTop (𝓝 0) ∧
      FiniteNearForm rho ∧
      ∀ epsilon > 0, ∀ᶠ n in atTop,
        (AlphaZero.pairEnergy (rieszKernel N (alpha (sigma n)))
          (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)))
          (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))) - 1) / alpha (sigma n) <
          AlphaZero.criticalForm rho + epsilon := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hM, hstrong, hfinite⟩ :=
    every_original_ground_strong_density_subsequence hN hp ha hu
  have hclass (n : ℕ) : DensityClass N (2 / p)
      (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))) :=
    every_original_centered_density_class (hu (sigma n))
  have hupper := unit_class_first_order_eventual_upper hN hp (ha.comp hsigma.tendsto_atTop)
    (fun n => (hu (sigma n)).isAdmissible) hclass hrho_two hM hrho_nonnegative hfinite hstrong
  exact ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hM, hstrong, hfinite, hupper⟩

end TfcTf000.CriticalProfile
end
end


section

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
end
end
