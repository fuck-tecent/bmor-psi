import Conjectures.Tfc.Tf028.CriticalLogPartialGauge
import Conjectures.Tfc.Tf028.CriticalLogSupremum

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The genuine full-real p2 arbitrary-q sharp quotient

F045 / TF028, original Section 1. Every real original admissible profile,
including its AE zero class, has its exact interaction bounded by the FULL
nonradial density supremum times the original moment product. Actual generic
original normalization, legal changed-beta density transport and Gamma/Fubini
identities are reused. A true density maximizer gives the sharp original root
quotient. Neither a ground, Euler law, fixed mass, density L2 nor beta>=2 is
assumed. Physical-ground existence remains a separate original consumer.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Actual full-class density comparison pays the sharp inequality on EVERY real root. -/
theorem admissible_interaction_le_unitDensitySupremum {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {u : Profile N}
    (hu : AdmissibleFunction
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u) :
    interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u ≤
      (rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon) *
        AlphaZero.momentProduct
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u := by
  classical
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let Gamma : ℝ := rieszConstant N ((N : ℝ) - epsilon)
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hparams : params.IsAdmissible := p2_parameters_admissible hN hb he heN hedual
  have hGamma : 0 < Gamma := rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  have hSup : 0 < Gamma * unitDensitySupremum N beta epsilon :=
    mul_pos hGamma (unitDensitySupremum_pos hN hb he hedual)
  by_cases hnz : NonzeroAE u
  · have hclassRaw := normalized_p2_density_class hparams (by rfl) hu hnz
    change DensityClass N ((2 * beta) / 2)
      (absPow (N := N) 2 (AlphaZero.normalizedProfile params u)) at hclassRaw
    have hbeq : (2 * beta) / 2 = beta := by ring
    have hclass : DensityClass N beta
        (absPow (N := N) 2 (AlphaZero.normalizedProfile params u)) := by
      simpa only [hbeq] using hclassRaw
    have hbound : rawDensityEnergy epsilon
        (absPow (N := N) 2 (AlphaZero.normalizedProfile params u)) ≤
        unitDensitySupremum N beta epsilon :=
      hclass.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual
    have hnorm := AlphaZero.normalizedProfile_admissible hparams hu hnz
    have hpair : interaction params (AlphaZero.normalizedProfile params u) =
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
          (absPow (N := N) 2 (AlphaZero.normalizedProfile params u)) :=
      Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hnorm)
    have hGammaNorm : interaction params (AlphaZero.normalizedProfile params u) =
        Gamma * rawDensityEnergy epsilon
          (absPow (N := N) 2 (AlphaZero.normalizedProfile params u)) :=
      hpair.trans (rieszDensityEnergy_eq_gamma_raw epsilon _)
    have hboundScaled : Gamma * rawDensityEnergy epsilon
        (absPow (N := N) 2 (AlphaZero.normalizedProfile params u)) ≤
        Gamma * unitDensitySupremum N beta epsilon :=
      mul_le_mul_of_nonneg_left hbound hGamma.le
    rw [← hGammaNorm, AlphaZero.normalizedProfile_interaction_eq_quotient hparams hu hnz] at hboundScaled
    change interaction params u / AlphaZero.momentProduct params u ≤
      Gamma * unitDensitySupremum N beta epsilon at hboundScaled
    exact (div_le_iff₀ (AlphaZero.momentProduct_pos hu hparams.q_pos hnz)).mp hboundScaled
  · have hz : u =ᵐ[lebesgue N] 0 := by
      by_contra hh
      exact hnz hh
    rw [P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz]
    apply mul_nonneg hSup.le
    exact mul_nonneg (Real.rpow_nonneg (massL2_nonneg u) _)
      (Real.rpow_nonneg (localLq_nonneg (2 * beta) u) _)

/-- Actual full-class attainment gives the true sharp root and every real comparison. -/
theorem DensityClass.root_sharp_quotient_data {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    AlphaZero.quotient (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (densityRoot rho) = rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon ∧
      ∀ u : Profile N, AdmissibleFunction
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u →
        interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u ≤
          interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
            (densityRoot rho) *
            AlphaZero.momentProduct
              (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u := by
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let Gamma : ℝ := rieszConstant N ((N : ℝ) - epsilon)
  have hparams : params.IsAdmissible :=
    p2_parameters_admissible hN hb he (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hD : interaction params (densityRoot rho) =
      Gamma * unitDensitySupremum N beta epsilon :=
    (partial_p2_root_interaction_eq_gamma_raw hparams hrho.nonnegative
      hrho.memLp_one hrho.memLp_beta).trans (congrArg (fun e : ℝ => Gamma * e) hmax)
  have hA : massL2 (densityRoot rho) = 1 := hrho.root_massL2
  have hB : localLq (2 * beta) (densityRoot rho) = 1 :=
    (partial_p2_root_localLq beta rho).trans hrho.beta_moment
  constructor
  · change interaction params (densityRoot rho) /
      (massL2 (densityRoot rho) ^ AlphaZero.massExponent params *
        localLq (2 * beta) (densityRoot rho) ^ AlphaZero.localExponent params) =
      Gamma * unitDensitySupremum N beta epsilon
    rw [hD, hA, hB]
    simp only [Real.one_rpow, one_mul, div_one]
  · intro u hu
    rw [hD]
    exact admissible_interaction_le_unitDensitySupremum hN hb he hedual hu

end TfcTf000.CriticalLog
