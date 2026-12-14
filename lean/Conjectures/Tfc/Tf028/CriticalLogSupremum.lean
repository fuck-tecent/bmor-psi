import Conjectures.Tfc.Tf028.AlphaZeroBall
import Conjectures.Tfc.Tf028.CriticalLogUniformForm
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IsLUB

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual positive finite-alpha supremum and full-class maximizing sequence

F045 / TF028, original Section 1. The value set ranges over EVERY
nonnegative L1/Lbeta density with both original unit moments. A legal
volume-one ball and genuine raw Riesz positivity pay nonemptiness and
strict positivity. The actual uniform near-form upper bound pays finite
boundedness. The existing Mathlib real supremum selection theorem then
produces actual full-class densities, not a supplied maximizing limit.

This is deliberately before radiality and the direct method: no original
ground, centered sequence, moment-loss exclusion, optimizer or attainment
is asserted or assumed. The exact beta>1 and epsilon*beta'<N sector
includes beta<2 and every fixed physical q=2beta>2.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- The true original whole-class raw Riesz value set. -/
def unitDensityValueSet (N : ℕ) (beta epsilon : ℝ) : Set ℝ :=
  {d | ∃ rho : Profile N, DensityClass N beta rho ∧ rawDensityEnergy epsilon rho = d}

def unitDensitySupremum (N : ℕ) (beta epsilon : ℝ) : ℝ :=
  sSup (unitDensityValueSet N beta epsilon)

/-- The already paid actual unit-volume ball is legal at every beta>0. -/
theorem ball_density_class {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 0 < beta) :
    DensityClass N beta (AlphaZero.ballTrial N) := by
  refine ⟨Eventually.of_forall (fun x => (AlphaZero.ballTrial_bounds N x).1),
    AlphaZero.ballTrial_memLp N 1,
    AlphaZero.ballTrial_memLp N (ENNReal.ofReal beta), ?_,
    AlphaZero.ballTrial_localLq hN hb⟩
  have h : (∫ x, absPow (N := N) 1 (AlphaZero.ballTrial N) x ∂lebesgue N) = 1 :=
    AlphaZero.ballTrial_localLq hN (by norm_num : (0 : ℝ) < 1)
  rw [AlphaZero.ballTrial_absPow (by norm_num : (0 : ℝ) < 1)] at h
  exact h

/-- The original dual-power window implies the actual alpha=N-epsilon range. -/
theorem epsilon_lt_dimension_of_dual {N : ℕ} {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) : epsilon < (N : ℝ) := by
  have h : epsilon < epsilon * dualExponent beta := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (dualExponent_gt_one hb) he
  exact h.trans hedual

/-- A genuine finite upper bound on the FULL value set. -/
theorem unitDensityValueSet_bddAbove {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    BddAbove (unitDensityValueSet N beta epsilon) := by
  refine ⟨1 + epsilon * uniformNearConstant N beta epsilon, ?_⟩
  rintro d ⟨rho, hrho, rfl⟩
  exact hrho.rawDensityEnergy_uniform_upper_bound hN hb he hedual he le_rfl

theorem unitDensityValueSet_nonempty {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 0 < beta) : (unitDensityValueSet N beta epsilon).Nonempty :=
  ⟨rawDensityEnergy epsilon (AlphaZero.ballTrial N), AlphaZero.ballTrial N,
    ball_density_class hN hb, rfl⟩

/-- Every full-class density is compared with the literal actual supremum. -/
theorem DensityClass.rawDensityEnergy_le_unitDensitySupremum {N : ℕ}
    (hN : 1 ≤ N) {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    rawDensityEnergy epsilon rho ≤ unitDensitySupremum N beta epsilon :=
  le_csSup (unitDensityValueSet_bddAbove hN hb he hedual) ⟨rho, hrho, rfl⟩

/-- Strict positivity follows from an actual legal ball, not from assumed existence. -/
theorem unitDensitySupremum_pos {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    0 < unitDensitySupremum N beta epsilon := by
  have hball : DensityClass N beta (AlphaZero.ballTrial N) :=
    ball_density_class hN (zero_lt_one.trans hb)
  exact (hball.rawDensityEnergy_pos hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual).trans_le
      (hball.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual)

/-- An actual maximum-approaching sequence in the ENTIRE class, before radialization. -/
theorem exists_unitDensity_maximizing_sequence {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ rho : ℕ → Profile N, (∀ n, DensityClass N beta (rho n)) ∧
      Monotone (fun n => rawDensityEnergy epsilon (rho n)) ∧
      Tendsto (fun n => rawDensityEnergy epsilon (rho n)) atTop
        (𝓝 (unitDensitySupremum N beta epsilon)) := by
  obtain ⟨v, hvmon, hvt, hvmem⟩ := exists_seq_tendsto_sSup
    (unitDensityValueSet_nonempty hN (zero_lt_one.trans hb))
    (unitDensityValueSet_bddAbove hN hb he hedual)
  have hw : ∀ n : ℕ, ∃ rho : Profile N,
      DensityClass N beta rho ∧ rawDensityEnergy epsilon rho = v n := hvmem
  choose rho hrho hE using hw
  refine ⟨rho, hrho, ?_, ?_⟩
  · intro i j hij
    change rawDensityEnergy epsilon (rho i) ≤ rawDensityEnergy epsilon (rho j)
    rw [hE i, hE j]
    exact hvmon hij
  · exact hvt.congr' (Eventually.of_forall fun n => (hE n).symm)

end TfcTf000.CriticalLog
