import Conjectures.Tfc.Tf028.CriticalProfileDensityEuler

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original critical root Euler law from the actual density optimizer

F042 / TF029, original Section 1 (1.4). The full-class density Euler law
is converted to the original root equation on its positive set. On the
zero set, p>1 makes both original root powers vanish; no derivative of
rho^m at zero is asserted when m<1. The bare original potential rows are
genuinely integrable a.e., including that zero set. A nonempty sharp root
optimizer and its Euler law are constructed for EVERY original finite
alpha. Physical unit coefficients and the full-real own-P minimum remain
separate obligations; no original ground is claimed in this module.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Re-powering the actual density root identifies the literal Gamma
potential at every x. The separate row-finiteness theorem below pays its
analytic meaning rather than inferring it from this integral identity. -/
theorem densityRoot_potential_eq {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hnn : NonnegativeAE rho) (alpha : ℝ) (x : Space N) :
    potential (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho) x =
      SmallSetInteraction.densityPotential N alpha rho x := by
  change (∫ y : Space N, rieszKernel N alpha (x - y) *
    absPow (N := N) p (densityRoot (N := N) p rho) y ∂lebesgue N) =
      ∫ y : Space N, rieszKernel N alpha (x - y) * rho y ∂lebesgue N
  apply integral_congr_ae
  filter_upwards [densityRoot_density_ae hp hnn] with y hy
  rw [hy]

/-- Actual potential-row finiteness for every unit density root, on the
whole space and hence also where that root is zero. -/
theorem DensityClass.root_potential_integrable_ae {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    ∀ᵐ x ∂lebesgue N,
      Integrable (fun y : Space N => rieszKernel N alpha (x - y) *
        absPow (N := N) p (densityRoot (N := N) p rho) y) (lebesgue N) := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hroot := hrho.root_admissible (zero_lt_one.trans hp) alpha
  exact hroot.potential_integrable_ae hparams

/-- The two positive-set power identities used to convert (1.4), including
all 1<p<2 and p>2. No identity involving a negative power at zero is used. -/
theorem positive_density_root_power_identities {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    r ^ (2 / p - 1) * (r ^ (1 / p)) ^ (p - 1) = r ^ (1 / p) ∧
      r * (r ^ (1 / p)) ^ (p - 1) = (r ^ (1 / p)) ^ (2 * p - 1) := by
  have hroot : (r ^ (1 / p)) ^ p = r := by
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hexp : (2 / p - 1) + (1 / p) * (p - 1) = 1 / p := by
    field_simp [hp.ne'] <;> ring
  have hw : 0 < r ^ (1 / p) := Real.rpow_pos_of_pos hr _
  constructor
  · rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, hexp]
  · calc
      r * (r ^ (1 / p)) ^ (p - 1) =
          (r ^ (1 / p)) ^ p * (r ^ (1 / p)) ^ (p - 1) := by rw [hroot]
      _ = (r ^ (1 / p)) ^ (p + (p - 1)) := (Real.rpow_add hw _ _).symm
      _ = (r ^ (1 / p)) ^ (2 * p - 1) := by congr 1 <;> ring

/-- The actual original ROOT Euler equation on the entire space, derived
from the density variation and positive-level exhaustion. The coefficients
are the existing arbitrary-p quotient exponents at the literal critical
tuple, and the interaction is that of this actual original root. -/
theorem DensityClass.root_euler {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    ∀ᵐ x ∂lebesgue N,
      potential (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot (N := N) p rho) x * (densityRoot (N := N) p rho x) ^ (p - 1) =
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot (N := N) p rho) *
        (AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) / p *
          densityRoot (N := N) p rho x +
        AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
          (densityRoot (N := N) p rho x) ^ (2 * p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hD : interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho) = rieszDensityEnergy N alpha rho :=
    hrho.root_interaction_eq_pair hparams
  have hpos := hrho.densityEuler_on_positive_set hN hp ha haN hac hmeas hmax
  rw [AlphaZero.critical_massExponent hN hp alpha,
    AlphaZero.critical_localExponent hN hp alpha]
  filter_upwards [hrho.nonnegative, hpos] with x hxnn hxEuler
  change 0 ≤ rho x at hxnn
  have hw : densityRoot (N := N) p rho x = rho x ^ (1 / p) := by
    simp only [densityRoot, absPow, abs_of_nonneg hxnn]
  by_cases hx : rho x = 0
  · have hwzero : densityRoot (N := N) p rho x = 0 := by
      rw [hw, hx, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    rw [hwzero, Real.zero_rpow (sub_pos.mpr hp).ne',
      Real.zero_rpow (show 2 * p - 1 ≠ 0 by linarith)]
    ring
  · have hxpos : 0 < rho x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hid := positive_density_root_power_identities hp0 hxpos
    have hfirst : rho x ^ (2 / p - 1) *
        (densityRoot (N := N) p rho x) ^ (p - 1) = densityRoot (N := N) p rho x := by
      simpa only [hw] using hid.1
    have hsecond : rho x * (densityRoot (N := N) p rho x) ^ (p - 1) =
        (densityRoot (N := N) p rho x) ^ (2 * p - 1) := by
      simpa only [hw] using hid.2
    calc
      _ = rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p * rho x ^ (2 / p - 1) +
            (1 - alpha / ((N : ℝ) * (p - 1))) * rho x) *
          (densityRoot (N := N) p rho x) ^ (p - 1) := by
        rw [densityRoot_potential_eq hp0 hrho.nonnegative alpha x, hxEuler hxpos]
      _ = rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p *
            (rho x ^ (2 / p - 1) * (densityRoot (N := N) p rho x) ^ (p - 1)) +
          (1 - alpha / ((N : ℝ) * (p - 1))) *
            (rho x * (densityRoot (N := N) p rho x) ^ (p - 1))) := by ring
      _ = _ := by rw [hfirst, hsecond, ← hD]

/-- NONVACUOUS actual sharp root optimizer and its original coefficient
Euler law for EVERY original finite alpha. The whole real-domain bound
and the genuinely integrable bare rows are paid conclusions. Neither a
root, optimizer, Euler law nor ground is a premise of this producer. -/
theorem exists_sharp_root_euler {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ w : Profile N,
      AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) w ∧
      (∀ x, 0 ≤ w x) ∧ NonzeroAE w ∧ massL2 w = 1 ∧ localLq (N := N) (2 * p) w = 1 ∧
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w =
        unitDensitySupremum N p alpha ∧
      (∀ᵐ x ∂lebesgue N, Integrable (fun y : Space N =>
        rieszKernel N alpha (x - y) * absPow (N := N) p w y) (lebesgue N)) ∧
      (∀ᵐ x ∂lebesgue N,
        potential (AlphaZero.zeroParameters N p (2 * p) alpha) w x * (w x) ^ (p - 1) =
          interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w *
            (AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) / p * w x +
              AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
                (w x) ^ (2 * p - 1))) ∧
      (∀ v : Profile N, AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) v →
        interaction (AlphaZero.zeroParameters N p (2 * p) alpha) v ≤
          interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w *
            AlphaZero.momentProduct (AlphaZero.zeroParameters N p (2 * p) alpha) v) := by
  obtain ⟨rho, hmeas, hnn, hcenter, hrho, hmax, heuler⟩ :=
    exists_centered_measurable_density_euler hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  refine ⟨densityRoot (N := N) p rho, hrho.root_admissible hp0 alpha,
    densityRoot_nonnegative p rho, hrho.root_nonzero hp0,
    hrho.root_massL2 hp0, hrho.root_localLq hp0, ?_,
    hrho.root_potential_integrable_ae hN hp ha haN hac,
    hrho.root_euler hN hp ha haN hac hmeas hmax, ?_⟩
  · exact (hrho.root_interaction_eq_pair hparams).trans hmax
  · exact (hrho.root_sharp_quotient_data hN hp ha haN hac hmax).2

end TfcTf000.CriticalProfile
