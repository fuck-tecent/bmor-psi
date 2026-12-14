import Conjectures.Tfc.Tf028.CriticalLogDensityEuler
import Conjectures.Tfc.Tf028.CriticalLogFreeEnergy

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Exact AE fidelity of the literal limiting logarithmic problem

F045 / TF028, original AE class underlying (4.2)-(4.3). The frozen
generic product-AE law applies to the actual near/far/full log kernels.
Both branches of the extended energy and every actual potential row are
preserved. No finite-energy, height, support or row-finiteness assumption
is needed for these totalized integral transport identities.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

theorem logPairEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : logPairEnergy rho = logPairEnergy eta :=
  integral_congr_ae (CriticalProfile.pairIntegrand_congr_ae h
    (fun z : Space N => -Real.log ‖z‖))

theorem nearEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : nearEnergy rho = nearEnergy eta :=
  integral_congr_ae (CriticalProfile.pairIntegrand_congr_ae h (nearLogKernel N))

theorem extendedFarEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : extendedFarEnergy rho = extendedFarEnergy eta := by
  apply lintegral_congr_ae
  filter_upwards [CriticalProfile.pairIntegrand_congr_ae h (farLogKernel N)] with z hz
  exact congrArg ENNReal.ofReal hz

theorem extendedEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : extendedEnergy rho = extendedEnergy eta := by
  classical
  by_cases hf : FiniteFarEnergy rho
  · have heta : FiniteFarEnergy eta := by
      change extendedFarEnergy eta ≠ ∞
      rw [← extendedFarEnergy_congr_ae h]
      exact hf
    rw [extendedEnergy_eq_coe hf, extendedEnergy_eq_coe heta,
      nearEnergy_congr_ae h, extendedFarEnergy_congr_ae h]
  · have heta : ¬ FiniteFarEnergy eta := by
      intro he
      apply hf
      change extendedFarEnergy rho ≠ ∞
      rw [extendedFarEnergy_congr_ae h]
      exact he
    rw [extendedEnergy_eq_bot hf, extendedEnergy_eq_bot heta]

theorem IsGlobalMaximizer.congr_ae {N : ℕ} {beta : ℝ} {rho eta : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (h : rho =ᵐ[lebesgue N] eta) :
    IsGlobalMaximizer N beta eta := by
  have hfinite : FiniteFarEnergy eta := by
    change extendedFarEnergy eta ≠ ∞
    rw [← extendedFarEnergy_congr_ae h]
    exact hmax.2.1
  refine ⟨hmax.1.congr_ae h, hfinite, ?_⟩
  intro f hf
  rw [← extendedEnergy_congr_ae h]
  exact hmax.2.2 f hf

theorem logPotential_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (x : Space N) :
    logPotential rho x = logPotential eta x := by
  apply integral_congr_ae
  filter_upwards [h] with y hy
  change (-Real.log ‖x - y‖) * rho y = (-Real.log ‖x - y‖) * eta y
  rw [hy]

end TfcTf000.CriticalLog
