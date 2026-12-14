import Conjectures.Tfc.Tf028.CriticalLogLogEuler
import Conjectures.Tfc.Tf028.CriticalLogPotential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual continuous bounded representative of every log maximizer

F045 / TF028, original Section 4 immediately after (4.3). Every member
of the full nonradial extended class that globally maximizes has the
literal positive-part representative. Its actual continuous potential
and row upper bound pay continuity and an explicit finite height bound.
No support, L2, radiality or density regularity is assumed. The separate
centered-radial consumer preserves its existing AE radial witness.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def logContinuousRepresentative (N : ℕ) (beta : ℝ) (rho : Profile N) : Profile N :=
  fun x => (max 0 ((2 * logPotential rho x - logEulerLambda N beta rho) /
    (logMu N beta * beta))) ^ (1 / (beta - 1))

def logHeightBound (N : ℕ) (beta : ℝ) (rho : Profile N) : ℝ :=
  (max 0 ((2 * kernelRowConstant beta (nearLogKernel N) - logEulerLambda N beta rho) /
    (logMu N beta * beta))) ^ (1 / (beta - 1))

theorem logContinuousRepresentative_nonnegative
    (N : ℕ) (beta : ℝ) (rho : Profile N) (x : Space N) :
    0 ≤ logContinuousRepresentative N beta rho x :=
  Real.rpow_nonneg (le_max_left _ _) _

/-- The actual positive-part law pays the AE representation, with both
positive and zero-set Euler pieces derived from full-class comparison. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_ae {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho) :
    rho =ᵐ[lebesgue N] logContinuousRepresentative N beta rho :=
  hmax.log_positive_part_formula hN hb

/-- Continuity is a conclusion of the real potential and positive
exponent. It is not an assumed density regularity condition. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_continuous {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho) :
    Continuous (logContinuousRepresentative N beta rho) := by
  have hk : 0 < 1 / (beta - 1) := one_div_pos.mpr (sub_pos.mpr hb)
  have hT : Continuous (logPotential rho) :=
    (hmax.1.logPotential_data hN hb hmax.2.1).2.2.1
  have hq : Continuous (fun x : Space N =>
      (2 * logPotential rho x - logEulerLambda N beta rho) / (logMu N beta * beta)) :=
    ((hT.const_mul 2).sub continuous_const).div_const _
  have hpart : Continuous (fun x : Space N =>
      max 0 ((2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta))) := continuous_const.max hq
  exact hpart.rpow_const (fun _x => Or.inr hk.le)

/-- The existing near-kernel row bound produces an explicit global
height, before any bounded-support or radial assertion. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_le_heightBound {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho)
    (x : Space N) :
    logContinuousRepresentative N beta rho x ≤ logHeightBound N beta rho := by
  have hk : 0 < 1 / (beta - 1) := one_div_pos.mpr (sub_pos.mpr hb)
  have ha : 0 < logMu N beta * beta :=
    mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have hT : logPotential rho x ≤ kernelRowConstant beta (nearLogKernel N) :=
    (hmax.1.logPotential_data hN hb hmax.2.1).2.2.2 x
  have hq : (2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta) ≤
      (2 * kernelRowConstant beta (nearLogKernel N) - logEulerLambda N beta rho) /
        (logMu N beta * beta) := by
    apply (div_le_div_iff_of_pos_right ha).mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 2)) _
  have hpart : max 0 ((2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta)) ≤
      max 0 ((2 * kernelRowConstant beta (nearLogKernel N) - logEulerLambda N beta rho) /
        (logMu N beta * beta)) := max_le_max le_rfl hq
  exact Real.rpow_le_rpow (le_max_left _ _) hpart hk.le

/-- The genuine representative preserves the whole extended problem,
its true potential, scalar multiplier and every original competitor. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_data {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N} (hmax : IsGlobalMaximizer N beta rho) :
    let eta := logContinuousRepresentative N beta rho
    rho =ᵐ[lebesgue N] eta ∧ IsGlobalMaximizer N beta eta ∧
      Continuous eta ∧ (∀ x, 0 ≤ eta x ∧ eta x ≤ logHeightBound N beta rho) ∧
      FiniteLogMoment eta ∧
      (∀ x, eta x = (max 0 ((2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta))) ^ (1 / (beta - 1))) := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hAE : rho =ᵐ[lebesgue N] eta := hmax.logContinuousRepresentative_ae hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hmax.congr_ae hAE
  have hlog : FiniteLogMoment eta := (hmeta.1.logPotential_data hN hb hmeta.2.1).1
  refine ⟨hAE, hmeta, hmax.logContinuousRepresentative_continuous hN hb,
    fun x => ⟨logContinuousRepresentative_nonnegative N beta rho x,
      hmax.logContinuousRepresentative_le_heightBound hN hb x⟩, hlog, ?_⟩
  intro x
  have hJ : logPairEnergy rho = logPairEnergy eta := logPairEnergy_congr_ae hAE
  have hLambda : logEulerLambda N beta rho = logEulerLambda N beta eta := by
    simp only [logEulerLambda, hJ]
  calc
    eta x = (max 0 ((2 * logPotential rho x - logEulerLambda N beta rho) /
        (logMu N beta * beta))) ^ (1 / (beta - 1)) := rfl
    _ = (max 0 ((2 * logPotential eta x - logEulerLambda N beta eta) /
        (logMu N beta * beta))) ^ (1 / (beta - 1)) := by
      rw [logPotential_congr_ae hAE x, hLambda]

/-- Centered radiality is preserved through the actual AE witness;
no symmetry premise is imposed on the full nonradial competitors. -/
theorem CenteredRadial.logContinuousRepresentative {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hrad : CenteredRadial rho) (hmax : IsGlobalMaximizer N beta rho) :
    CenteredRadial (logContinuousRepresentative N beta rho) := by
  obtain ⟨U, hanti, hnonneg, hradAE⟩ := hrad
  have hAE := hmax.logContinuousRepresentative_ae hN hb
  exact ⟨U, hanti, hnonneg, (Filter.EventuallyEq.symm hAE).trans hradAE⟩

end TfcTf000.CriticalLog
