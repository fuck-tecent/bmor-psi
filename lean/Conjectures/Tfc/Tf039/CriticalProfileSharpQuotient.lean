import Conjectures.Tfc.Tf039.CriticalProfileDensityGauge

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual sharp original quotient bound before any ground exists

F042 / TF029, original Section 1, (1.1) and the full-own-P bridge.
The literal FULL nonradial unit-density supremum bounds the interaction
of EVERY real original admissible root. The actual frozen normalization
supplies its legal density competitor; the zero AE root is included.
An actual full-class density maximizer therefore supplies a sharp original
root quotient. No original ground, Euler equation or fixed mass is supplied.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact original interaction inequality on the WHOLE real L2/L2p
domain follows from the literal full nonradial density supremum. -/
theorem admissible_interaction_le_unitDensitySupremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {u : Profile N}
    (hu : AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    interaction (AlphaZero.zeroParameters N p (2 * p) alpha) u ≤
      unitDensitySupremum N p alpha *
        AlphaZero.momentProduct (AlphaZero.zeroParameters N p (2 * p) alpha) u := by
  classical
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hSup : 0 < unitDensitySupremum N p alpha := (unitDensitySupremum_bounds hN hp ha haN hac).1
  by_cases hnz : NonzeroAE u
  · have hclass : DensityClass N (2 / p)
        (absPow (N := N) p (AlphaZero.normalizedProfile params u)) :=
      Eq.mp (by rfl) (normalized_critical_density_class hparams hu hnz (by rfl))
    have hbound := hclass.rieszDensityEnergy_le_supremum hN hp ha haN hac
    have hnorm := AlphaZero.normalizedProfile_admissible hparams hu hnz
    have hpair : interaction params (AlphaZero.normalizedProfile params u) =
        rieszDensityEnergy N alpha (absPow p (AlphaZero.normalizedProfile params u)) :=
      Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hnorm)
    rw [← hpair, AlphaZero.normalizedProfile_interaction_eq_quotient hparams hu hnz] at hbound
    change interaction params u / AlphaZero.momentProduct params u ≤ unitDensitySupremum N p alpha at hbound
    exact (div_le_iff₀ (AlphaZero.momentProduct_pos hu hparams.q_pos hnz)).mp hbound
  · have hz : u =ᵐ[lebesgue N] 0 := by
      by_contra hh
      exact hnz hh
    rw [P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz]
    apply mul_nonneg hSup.le
    exact mul_nonneg (Real.rpow_nonneg (massL2_nonneg u) _)
      (Real.rpow_nonneg (localLq_nonneg (2 * p) u) _)

/-- An ACTUAL full-class fixed-alpha maximizer has the sharp original root
quotient and controls every real original competitor without a ground premise. -/
theorem DensityClass.root_sharp_quotient_data {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      unitDensitySupremum N p alpha ∧
      ∀ u : Profile N, AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) u →
        interaction (AlphaZero.zeroParameters N p (2 * p) alpha) u ≤
          interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) *
            AlphaZero.momentProduct (AlphaZero.zeroParameters N p (2 * p) alpha) u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hD : interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      unitDensitySupremum N p alpha := (hrho.root_interaction_eq_pair hparams).trans hmax
  constructor
  · change interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) /
      (massL2 (densityRoot p rho) ^ AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
        localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent
          (AlphaZero.zeroParameters N p (2 * p) alpha)) = _
    rw [hD, hrho.root_massL2 hp0, hrho.root_localLq hp0]
    simp only [Real.one_rpow, one_mul, div_one]
  · intro u hu
    rw [hD]
    exact admissible_interaction_le_unitDensitySupremum hN hp ha haN hac hu

end TfcTf000.CriticalProfile
