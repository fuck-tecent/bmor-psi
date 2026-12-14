import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.HeckeBase
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Hecke

/- Adapted from OpenAI Math and contributors under Apache 2.0 for periodic ideal weights. -/

namespace OAI
open scoped Classical
open ShortDraftHeckeBridge

namespace IdealTwist

theorem moebius_compatibility (I : Ideal ActualEisensteinCubic.O) :
    CMGold.idealMu I = UniqueFactorizationMonoid.moebius I := by
  by_cases hI : I = 0
  · rw [hI, CMGold.idealMu_zero, UniqueFactorizationMonoid.moebius_zero]
  rw [CMGold.idealMu, ite_eq_right hI, UniqueFactorizationMonoid.moebius,
    UniqueFactorizationMonoid.factors_eq_normalizedFactors]

theorem inverse_coefficients {q : ℕ} (χ : IdealTwist q) :
    CMGold.qMuCoeff χ.val = normFiberCoeff (baseChangeWeightIdealLift χ) := by
  funext n
  unfold CMGold.qMuCoeff CMGold.idealLayer normFiberCoeff baseChangeWeightIdealLift
  simp_rw [moebius_compatibility]
  apply Finset.sum_filter_of_ne
  intro I _ h h0
  apply h
  rw [h0, UniqueFactorizationMonoid.moebius_zero, Int.cast_zero, zero_mul]

theorem inverse_LSeries {q : ℕ} (χ : IdealTwist q) (s : ℂ) (hs : 1 < s.re) :
    LSeries (CMGold.qDirCoeff χ.val) s *
      LSeries (normFiberCoeff (baseChangeWeightIdealLift χ)) s = 1 := by
  rw [← inverse_coefficients, mul_comm,
    ← LSeries_convolution' (CMGold.LSeriesSummable_qMuCoeff χ.norm_le_one hs)
      (CMGold.LSeriesSummable_qDirCoeff χ.norm_le_one hs),
    CMGold.qMuCoeff_conv_qDirCoeff χ.val, LSeries_delta]
  rfl

end IdealTwist
end OAI
