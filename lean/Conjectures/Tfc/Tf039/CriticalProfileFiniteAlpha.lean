import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf039.AlphaZeroInteractionBounds
import Conjectures.Tfc.Tf039.CriticalProfileMovingNear
import Conjectures.Tfc.Tf039.CriticalProfilePartialRoots
import Mathlib.Order.ConditionallyCompleteLattice.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual full-class finite-alpha supremum and its maximizing sequence

F042 / TF029, original Section 1. EVERY fixed alpha in the original
0 < alpha < min(N,N(p-1)) interval is retained. Actual root legality,
positive genuine Gamma-Riesz interaction and the paid near/far estimate
with a=alpha give a finite positive supremum over the ENTIRE nonradial
unit density class. Real-supremum approximation constructs an actual
maximizing sequence. No original ground, radial optimizer, HLS constant,
maximizing sequence or existence conclusion is supplied as a premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The WHOLE original fixed critical parameter interval, not only the
smaller endpoint-estimate window. -/
theorem criticalParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p alpha : ℝ}
    (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : 0 < p := zero_lt_one.trans hp
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + alpha) < 2 * p
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [div_lt_iff₀ hn]
    nlinarith
  · rw [div_lt_iff₀ (add_pos hn ha)]
    nlinarith [mul_pos ha hp0]

/-- Literal original Gamma-Riesz density interaction. All supporting
finiteness theorems below identify this actual real integral. -/
def rieszDensityEnergy (N : ℕ) (alpha : ℝ) (rho : Profile N) : ℝ :=
  AlphaZero.pairEnergy (rieszKernel N alpha) rho rho

/-- The source's full two-integral density supremum at fixed positive alpha. -/
def unitDensitySupremum (N : ℕ) (p alpha : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
    rieszDensityEnergy N alpha rho = d}

/-- Every member's interaction is genuinely finite and STRICTLY positive. -/
theorem DensityClass.rieszDensityEnergy_pos {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    0 < rieszDensityEnergy N alpha rho := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot := hrho.root_admissible hp0 alpha
  have hD := hroot.interaction_pos hparams (hrho.root_nonzero hp0)
  rw [hrho.root_interaction_eq_pair hparams] at hD
  exact hD

/-- Actual boundedness at EVERY allowed fixed alpha uses a=alpha itself;
no small-alpha restriction or sharp HLS oracle is introduced. -/
theorem DensityClass.rieszDensityEnergy_le {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    rieszDensityEnergy N alpha rho ≤ AlphaZero.kernelMassFactor N alpha +
      rieszConstant N alpha * AlphaZero.farCost N p alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot : AdmissibleFunction params (densityRoot p rho) := hrho.root_admissible hp0 alpha
  have hA : massL2 (densityRoot p rho) = 1 := hrho.root_massL2 hp0
  have hB : localLq params.q (densityRoot p rho) = 1 := hrho.root_localLq hp0
  have hD := AlphaZero.normalized_interaction_upper hparams hroot (le_rfl : 2 * params.p ≤ params.q)
    hA hB ha haN hac (le_rfl : params.alpha ≤ alpha)
  have hdensity : massL2 (absPow p (densityRoot p rho)) = 1 :=
    (massL2_congr_ae (densityRoot_density_ae hp0 hrho.nonnegative)).trans hrho.moment_two
  have hbound : interaction params (densityRoot p rho) ≤
      AlphaZero.kernelMassFactor N alpha * massL2 (absPow p (densityRoot p rho)) +
        rieszConstant N alpha * AlphaZero.farCost N p alpha := Eq.mp (by rfl) hD
  rw [hrho.root_interaction_eq_pair hparams, hdensity, mul_one] at hbound
  exact hbound

/-- The entire nonradial set of actual fixed-alpha interaction values is bounded. -/
theorem unit_density_energy_values_bddAbove {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    BddAbove {d : ℝ | ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = d} := by
  refine ⟨AlphaZero.kernelMassFactor N alpha + rieszConstant N alpha * AlphaZero.farCost N p alpha, ?_⟩
  rintro d ⟨rho, hrho, rfl⟩
  exact hrho.rieszDensityEnergy_le hN hp ha haN hac

/-- Exact full-class supremum comparison before ANY first ground is known. -/
theorem DensityClass.rieszDensityEnergy_le_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    rieszDensityEnergy N alpha rho ≤ unitDensitySupremum N p alpha :=
  le_csSup (unit_density_energy_values_bddAbove hN hp ha haN hac) ⟨rho, hrho, rfl⟩

/-- A legal actual ball proves strict positivity; the same full-domain bound
proves finiteness. No optimizer, original ground or Riesz inequality is assumed. -/
theorem unitDensitySupremum_bounds {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    0 < unitDensitySupremum N p alpha ∧
      unitDensitySupremum N p alpha ≤ AlphaZero.kernelMassFactor N alpha +
        rieszConstant N alpha * AlphaZero.farCost N p alpha := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : DensityClass N (2 / p) (AlphaZero.ballTrial N) :=
    ball_density_class hN (div_pos two_pos hp0)
  constructor
  · exact (hb.rieszDensityEnergy_pos hN hp ha haN hac).trans_le
      (hb.rieszDensityEnergy_le_supremum hN hp ha haN hac)
  · apply csSup_le
    · exact ⟨rieszDensityEnergy N alpha (AlphaZero.ballTrial N), AlphaZero.ballTrial N, hb, rfl⟩
    · rintro d ⟨rho, hrho, rfl⟩
      exact hrho.rieszDensityEnergy_le hN hp ha haN hac

/-- An ACTUAL full nonradial maximizing sequence exists by the finite real
supremum. Neither it nor a ground/optimizer is supplied as a premise. -/
theorem exists_unit_density_maximizing_sequence {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ f : ℕ → Profile N, (∀ n, DensityClass N (2 / p) (f n)) ∧
      Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
        (𝓝 (unitDensitySupremum N p alpha)) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbd := unit_density_energy_values_bddAbove hN hp ha haN hac
  have hb := ball_density_class (N := N) hN (div_pos two_pos hp0)
  have hne : {d : ℝ | ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = d}.Nonempty :=
    ⟨rieszDensityEnergy N alpha (AlphaZero.ballTrial N), AlphaZero.ballTrial N, hb, rfl⟩
  have hc (n : ℕ) : ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
      unitDensitySupremum N p alpha - 1 / ((n : ℝ) + 1) < rieszDensityEnergy N alpha rho := by
    have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hl : unitDensitySupremum N p alpha - 1 / ((n : ℝ) + 1) <
        unitDensitySupremum N p alpha := by linarith
    obtain ⟨d, ⟨rho, hrho, rfl⟩, hd⟩ := (lt_csSup_iff hbd hne).mp hl
    exact ⟨rho, hrho, hd⟩
  choose f hf hl using hc
  refine ⟨f, hf, ?_⟩
  have hlow : Tendsto (fun n : ℕ => unitDensitySupremum N p alpha - 1 / ((n : ℝ) + 1))
      atTop (𝓝 (unitDensitySupremum N p alpha)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (hl n).le) (fun n => (hf n).rieszDensityEnergy_le_supremum hN hp ha haN hac)

end TfcTf000.CriticalProfile
