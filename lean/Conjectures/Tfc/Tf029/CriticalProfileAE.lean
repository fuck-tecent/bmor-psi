import Conjectures.Tfc.Tf029.CriticalProfileDefinitions
import Conjectures.Tfc.Tf029.AlphaZeroCorrelation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# AE fidelity of the entire critical extended-energy class

F042 / TF029, the AE representation adaptation in the original source map.
All class integrals, actual displacement functions, finite-near status and the
extended energy are invariant under null changes, also in the minus-infinity
branch. No full-class near finiteness, maximizing status or compactness is assumed.
-/

noncomputable section
open MeasureTheory Filter

namespace TfcTf000.CriticalProfile

theorem correlation_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (z : Space N) :
    AlphaZero.correlation rho z = AlphaZero.correlation eta z := by
  apply integral_congr_ae
  filter_upwards [h, translate_ae_eq z h] with x hx hxs
  change rho x * translate z rho x = eta x * translate z eta x
  rw [hx, hxs]

theorem translationError_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (z : Space N) :
    AlphaZero.translationError rho z = AlphaZero.translationError eta z :=
  massL2_congr_ae (h.sub (translate_ae_eq z h))

theorem nearIntegrand_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : nearIntegrand rho = nearIntegrand eta := by
  funext z
  exact congrArg (fun v : ℝ => AlphaZero.criticalNearKernel N 0 z * v)
    (translationError_congr_ae h z)

theorem finiteNearForm_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : FiniteNearForm rho ↔ FiniteNearForm eta := by
  simp only [FiniteNearForm, nearIntegrand_congr_ae h]

theorem criticalForm_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : AlphaZero.criticalForm rho = AlphaZero.criticalForm eta := by
  have hn : AlphaZero.nearTranslationIntegral 0 rho = AlphaZero.nearTranslationIntegral 0 eta := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => congrArg
      (fun v : ℝ => AlphaZero.criticalNearKernel N 0 z * v) (translationError_congr_ae h z)
  have hf : AlphaZero.farCorrelationIntegral 0 rho = AlphaZero.farCorrelationIntegral 0 eta := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => congrArg
      (fun v : ℝ => AlphaZero.criticalFarKernel N 0 z * v) (correlation_congr_ae h z)
  simp only [AlphaZero.criticalForm, massL2_congr_ae h, hn, hf]

theorem extendedEnergy_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) : extendedEnergy rho = extendedEnergy eta := by
  classical
  by_cases hn : FiniteNearForm rho
  · have he := (finiteNearForm_congr_ae h).1 hn
    rw [extendedEnergy_eq_coe hn, extendedEnergy_eq_coe he, criticalForm_congr_ae h]
  · have he : ¬ FiniteNearForm eta := fun hh => hn ((finiteNearForm_congr_ae h).2 hh)
    rw [extendedEnergy_eq_bot hn, extendedEnergy_eq_bot he]

theorem DensityClass.congr_ae {N : ℕ} {m : ℝ} {rho eta : Profile N}
    (hrho : DensityClass N m rho) (h : rho =ᵐ[lebesgue N] eta) : DensityClass N m eta := by
  refine ⟨?_, (memLp_congr_ae h).1 hrho.memLp_m,
    (memLp_congr_ae h).1 hrho.memLp_two, ?_, ?_⟩
  · filter_upwards [hrho.nonnegative, h] with x hx he
    rwa [← he]
  · rw [← localLq_congr_ae h m]
    exact hrho.moment_m
  · rw [← massL2_congr_ae h]
    exact hrho.moment_two

end TfcTf000.CriticalProfile
