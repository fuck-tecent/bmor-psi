import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.HeckeBridge
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.HeckeCorrection
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.HeckeReflection

/- Adapted from OpenAI Math and contributors under Apache 2.0 for periodic ideal weights. -/

namespace OAI
open scoped Classical ContDiff Topology
open MeasureTheory ActualEisensteinCubic
open ShortDraftHeckeBridge CanonicalRowCompletion
open ConcretePrimeRowBridge hiding O
open CanonicalQuadraticSieve hiding O
open SecondPassArithmetic hiding O
open SixthPowerAverage CompactMellinBridge InitialMeanSquare
open CompletedGauss CubicEisenstein CanonicalCoefficientClass

namespace IdealTwist

theorem corrected_identity {q : ℕ} [NeZero q] (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (hS : ∀ P ∈ S, Prime P)
    (W : ℝ → ℂ) (hW : ContDiff ℝ ∞ W)
    (hs : ∀ x, x ≤ 1 ∨ 2 ≤ x → W x = 0)
    (s : ℂ) (hRe : 2 < s.re) :
    LSeries (CMGold.qDirCoeff χ.val) s *
      ((finiteEulerFactorIdealLift χ S s * SmoothMobiusCorrection.eulerCorrectionIdealLift χ S s) *
        mellin (fun Z : ℝ => weightedCompactSumIdealLift χ S W Z⁻¹) (-s)) =
      mellin W s := by
  rw [weightedCompactMellin_eq_seriesIdealLift χ S W hW hs s hRe]
  have he := inverse_LSeries χ s (by linarith)
  rw [SmoothMobiusCorrection.full_LSeries_correctionIdealLift χ S hS s hRe] at he
  calc
    _ = (LSeries (CMGold.qDirCoeff χ.val) s *
      ((finiteEulerFactorIdealLift χ S s * SmoothMobiusCorrection.eulerCorrectionIdealLift χ S s) *
        LSeries (weightedCoeffIdealLift χ S) s)) * mellin W s := by ring
    _ = mellin W s := by rw [he, one_mul]

theorem no_zero {q : ℕ} [NeZero q] (χ : IdealTwist q)
    (L : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | (23 : ℝ) / 24 < s.re})
    (heq : ∀ s : ℂ, 2 < s.re → L s = LSeries (CMGold.qDirCoeff χ.val) s)
    (z : ℂ) (hz : (23 : ℝ) / 24 < z.re) : L z ≠ 0 := by
  let S := reflectionExcludedPrimes q
  have hS := reflectionExcludedPrimes_prime q
  obtain ⟨rays, scale, hm⟩ := exists_actual_fixedShellModelsIdealLift q χ
  have hmodels := hasCanonicalThetaModels_of_fixed_shell_models
    S (initialBaseIdealLift χ) rays scale 1 completedRamifiedStep
    (fixedCuspLevelBound (reflectionConductor q)) hm
  let W : ℝ → ℂ := ConcreteCompactWeight.weight z
  have hW : ContDiff ℝ ∞ W := ConcreteCompactWeight.weight_smooth z
  have hWs : ∀ x, x ≤ 1 ∨ 2 ≤ x → W x = 0 := ConcreteCompactWeight.weight_support z
  have hM := weightedCompactMellin_analyticIdealLift χ S (reflectionExcludedPrimes_bad q)
    hS 1 completedRamifiedStep (fixedCuspLevelBound (reflectionConductor q))
    (by norm_num) completedRamifiedStep_gt_one (reflectionLevelBound_ge_one q (NeZero.ne q))
    hmodels W hW hWs
  have hE := finiteEulerFactor_analyticIdealLift χ S hS ((23 : ℝ) / 24)
  have hH : AnalyticOnNhd ℂ (SmoothMobiusCorrection.eulerCorrectionIdealLift χ S)
      {s : ℂ | (23 : ℝ) / 24 < s.re} :=
    (SmoothMobiusCorrection.eulerCorrection_analyticIdealLift χ S).mono (by
      intro s hs
      change 0 < s.re
      change (23 : ℝ) / 24 < s.re at hs
      linarith)
  have hWanalytic := compact_weight_mellin_analytic W hW hWs ((23 : ℝ) / 24)
  refine zero_free_of_analytic_identity_gt_two ((23 : ℝ) / 24) (by norm_num) L
    (fun s =>
      (finiteEulerFactorIdealLift χ S s * SmoothMobiusCorrection.eulerCorrectionIdealLift χ S s) *
        mellin (fun Z : ℝ => weightedCompactSumIdealLift χ S W Z⁻¹) (-s))
    (mellin W) hL ((hE.mul hH).mul hM) hWanalytic ?_ z hz
    (ConcreteCompactWeight.weight_mellin_ne_zero z)
  intro s hs
  rw [heq s hs]
  exact corrected_identity χ S hS W hW hWs s hs

end IdealTwist

theorem shortHecke_nonvanishing {q : ℕ} [NeZero q]
    (ξ : Ideal ActualEisensteinCubic.O →*₀ ℂ)
    (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hp : ∀ x y : ActualEisensteinCubic.O,
      x - y ∈ Ideal.span {(q : ActualEisensteinCubic.O)} →
      ξ (Ideal.span {x}) = ξ (Ideal.span {y}))
    (L : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | (23 : ℝ) / 24 < s.re})
    (heq : ∀ s : ℂ, 2 < s.re → L s = LSeries (CMGold.qDirCoeff ξ) s)
    (z : ℂ) (hz : (23 : ℝ) / 24 < z.re) : L z ≠ 0 :=
  IdealTwist.no_zero (q := q) ⟨ξ, hξ, hp⟩ L hL heq z hz

end OAI
