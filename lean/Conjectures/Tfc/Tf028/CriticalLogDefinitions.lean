import Conjectures.Tfc.Tf028.CriticalProfileDefinitions
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The full critical alpha-to-N logarithmic class

F045 / TF028. The physical source parameters remain p=2 and every fixed
finite q>2. The limiting density exponent beta=q/2 is only required to be
above one by the later consumers. DensityClass includes every nonnegative
nonradial L1/Lbeta AE class with the two original unit moments. Finite far
energy, log moment, support, boundedness and regularity are conclusions,
never extra competitor restrictions. Infinite far energy is literal bottom.

This module defines the true source gauges and the conclusion package; it
proves only kernel measurability/sign/splitting and the definitional energy
branches. It supplies no ground existence, compactness, maximizer,
regularity, uniqueness or whole-sequence limit theorem.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

structure DensityClass (N : ℕ) (beta : ℝ) (rho : Profile N) : Prop where
  nonnegative : NonnegativeAE rho
  memLp_one : MemLp rho 1 (lebesgue N)
  memLp_beta : MemLp rho (ENNReal.ofReal beta) (lebesgue N)
  mass : (∫ x, rho x ∂lebesgue N) = 1
  beta_moment : localLq beta rho = 1

abbrev CenteredRadial {N : ℕ} (rho : Profile N) : Prop :=
  CriticalProfile.CenteredRadial rho

def nearLogKernel (N : ℕ) : Profile N :=
  (Metric.ball (0 : Space N) 1).indicator (fun z => -Real.log ‖z‖)

def farLogKernel (N : ℕ) : Profile N :=
  ((Metric.ball (0 : Space N) 1)ᶜ).indicator (fun z => Real.log ‖z‖)

def nearEnergy {N : ℕ} (rho : Profile N) : ℝ :=
  AlphaZero.pairEnergy (nearLogKernel N) rho rho

def extendedFarEnergy {N : ℕ} (rho : Profile N) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (AlphaZero.pairIntegrand (farLogKernel N) rho rho z)
    ∂((lebesgue N).prod (lebesgue N))

def FiniteFarEnergy {N : ℕ} (rho : Profile N) : Prop :=
  extendedFarEnergy rho ≠ ∞

def extendedEnergy {N : ℕ} (rho : Profile N) : WithBot ℝ := by
  classical
  exact if FiniteFarEnergy rho then
    ((nearEnergy rho - (extendedFarEnergy rho).toReal : ℝ) : WithBot ℝ)
  else ⊥

def variationalSupremum (N : ℕ) (beta : ℝ) : WithBot ℝ :=
  sSup {j | ∃ rho : Profile N, DensityClass N beta rho ∧ extendedEnergy rho = j}

def IsGlobalMaximizer (N : ℕ) (beta : ℝ) (rho : Profile N) : Prop :=
  DensityClass N beta rho ∧ FiniteFarEnergy rho ∧
    ∀ f : Profile N, DensityClass N beta f → extendedEnergy f ≤ extendedEnergy rho

def logPotential {N : ℕ} (rho : Profile N) : Profile N :=
  fun x => ∫ y, (-Real.log ‖x - y‖) * rho y ∂lebesgue N

def FiniteLogMoment {N : ℕ} (rho : Profile N) : Prop :=
  Integrable (fun x => Real.log (2 + ‖x‖) * rho x) (lebesgue N)

def normalizedRoot (N : ℕ) (q alpha : ℝ) (u : Profile N) : Profile N :=
  AlphaZero.normalizedProfile (AlphaZero.zeroParameters N 2 q alpha)
    (OriginalRearrangement.schwarzRearrangement (N := N) u)

def normalizedDensity (N : ℕ) (q alpha : ℝ) (u : Profile N) : Profile N :=
  absPow (N := N) 2 (normalizedRoot N q alpha u)

def densityRoot {N : ℕ} (rho : Profile N) : Profile N :=
  absPow (N := N) (1 / 2) rho

structure RegularRadialData (N : ℕ) (beta : ℝ) (rho : Profile N) : Prop where
  continuous : Continuous rho
  log_moment : FiniteLogMoment rho
  holder : ∃ gamma : ℝ, 0 < gamma ∧ gamma < min 1 (1 / (beta - 1)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma
  potential_c1 : ContDiff ℝ 1 (logPotential rho)
  support_boundary : ∃ radius : ℝ, 0 < radius ∧
    (∀ x, ‖x‖ < radius → 0 < rho x) ∧
    (∀ x, radius ≤ ‖x‖ → rho x = 0) ∧
    (∀ x y, ‖x‖ < ‖y‖ → ‖y‖ < radius → rho y < rho x) ∧
    (∃ l : ℝ, l < 0 ∧ ∀ e : Space N, ‖e‖ = 1 →
      HasDerivAt (fun r : ℝ => logPotential rho (r • e)) l radius) ∧
    (∃ d : ℝ, 0 < d ∧ ∀ e : Space N, ‖e‖ = 1 →
      Tendsto (fun r : ℝ => rho (r • e) / (radius - r) ^ (1 / (beta - 1)))
        (𝓝[<] radius) (𝓝 d))

/-- Both kernels retain the original unit-distance split. -/
theorem nearLogKernel_measurable (N : ℕ) : Measurable (nearLogKernel N) :=
  measurable_norm.log.neg.indicator measurableSet_ball

theorem farLogKernel_measurable (N : ℕ) : Measurable (farLogKernel N) :=
  measurable_norm.log.indicator measurableSet_ball.compl

theorem nearLogKernel_nonneg (N : ℕ) (z : Space N) :
    0 ≤ nearLogKernel N z := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · have hz' : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    simp only [nearLogKernel, indicator_of_mem hz]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) hz'.le)
  · simp only [nearLogKernel, indicator_of_notMem hz, le_refl]

theorem farLogKernel_nonneg (N : ℕ) (z : Space N) :
    0 ≤ farLogKernel N z := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hz' : 1 ≤ ‖z‖ := by
      have hn : ¬ ‖z‖ < 1 := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
      exact le_of_not_gt hn
    simp only [farLogKernel, indicator_of_mem hz]
    exact Real.log_nonneg hz'
  · simp only [farLogKernel, indicator_of_notMem hz, le_refl]

/-- The finite branch is only definitional; its integrability is paid later. -/
theorem extendedEnergy_eq_coe {N : ℕ} {rho : Profile N}
    (h : FiniteFarEnergy rho) :
    extendedEnergy rho =
      ((nearEnergy rho - (extendedFarEnergy rho).toReal : ℝ) : WithBot ℝ) := by
  classical
  simp only [extendedEnergy, if_pos h]

/-- A genuinely infinite nonnegative far integral has literal energy minus infinity. -/
theorem extendedEnergy_eq_bot {N : ℕ} {rho : Profile N}
    (h : ¬ FiniteFarEnergy rho) : extendedEnergy rho = ⊥ := by
  classical
  simp only [extendedEnergy, if_neg h]

/-- The split agrees pointwise with the totalized logarithm, including radius one. -/
theorem nearLogKernel_sub_farLogKernel (N : ℕ) (z : Space N) :
    nearLogKernel N z - farLogKernel N z = -Real.log ‖z‖ := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1 <;>
    simp [nearLogKernel, farLogKernel, hz]

@[simp] theorem nearLogKernel_zero (N : ℕ) :
    nearLogKernel N (0 : Space N) = 0 := by
  simp [nearLogKernel]

@[simp] theorem farLogKernel_zero (N : ℕ) :
    farLogKernel N (0 : Space N) = 0 := by
  simp [farLogKernel]

end TfcTf000.CriticalLog
