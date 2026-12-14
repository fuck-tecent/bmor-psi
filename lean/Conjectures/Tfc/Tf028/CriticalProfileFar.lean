import Conjectures.Tfc.Tf028.AlphaZeroCorrelation
import Conjectures.Tfc.Tf028.AlphaZeroCriticalFarConvergence
import Conjectures.Tfc.Tf028.CriticalProfileDefinitions
import Conjectures.Tfc.Tf028.CriticalProfilePowerConvergence

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual far finiteness and uniform tails on the entire nonradial class

F042 / TF029, original proof Sections 2-4. The old root-domain estimate is
consumed through the actual full-class root legality, both unit integrals
and AE density recovery. The auxiliary positive alpha used to test root
membership is explicit and exists by the scalar parameter window; no ground
existence is used. Alpha=0 is allowed in the actual bare far kernel. The
radius is selected BEFORE alpha and EVERY density in the original M_m class.
The energy upper bound includes its literal minus-infinity branch.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

theorem criticalTailKernel_one (N : ℕ) (alpha : ℝ) :
    AlphaZero.criticalTailKernel N alpha 1 = AlphaZero.criticalFarKernel N alpha := by
  funext z
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · simp only [AlphaZero.criticalTailKernel, indicator_of_mem hz]
  · simp only [AlphaZero.criticalTailKernel, indicator_of_notMem hz,
      AlphaZero.criticalFarKernel, indicator_of_notMem hz]

/-- Both small-p Young and ALL m<=1 finite-L1 sectors are actually paid by
the full root bridge. No additional radiality or integrability input. -/
theorem full_class_far_tail_bound {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) {a alpha R : ℝ}
    (ha : 0 < a) (haN : a < (N : ℝ)) (hac : a < (N : ℝ) * (p - 1))
    (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation rho z) (lebesgue N) ∧
    |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| ≤ AlphaZero.criticalTailCost N p a R := by
  let params := AlphaZero.zeroParameters N p (2 * p) (AlphaZero.alphaZeroWindow N p)
  have hparams : params.IsAdmissible :=
    AlphaZero.zeroParameters_isAdmissible hN hp le_rfl (AlphaZero.alphaZeroWindow_pos hN hp) le_rfl
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot : AdmissibleFunction params (densityRoot p rho) :=
    hrho.root_admissible hp0 (AlphaZero.alphaZeroWindow N p)
  have hA := hrho.root_massL2 hp0
  have hB : localLq params.q (densityRoot p rho) = 1 := hrho.root_localLq hp0
  have htail := AlphaZero.normalized_critical_far_tail_bound hparams hroot
    (show 2 * params.p ≤ params.q from le_rfl) hA hB ha haN hac halpha hR
  have hc : AlphaZero.correlation (absPow p (densityRoot p rho)) = AlphaZero.correlation rho := by
    funext z
    exact correlation_congr_ae (densityRoot_density_ae hp0 hrho.nonnegative) z
  have ht : Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation (absPow p (densityRoot p rho)) z) (lebesgue N) ∧
      |∫ z, AlphaZero.criticalTailKernel N alpha R z *
        AlphaZero.correlation (absPow p (densityRoot p rho)) z ∂lebesgue N| ≤
        AlphaZero.criticalTailCost N p a R := Eq.mp (by rfl) htail
  simpa only [hc] using ht

/-- The far part in the source's extended functional is genuinely finite
for EVERY class member, before selecting its finite/infinite near branch. -/
theorem full_class_far_integrable {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    Integrable (fun z => AlphaZero.criticalFarKernel N 0 z * AlphaZero.correlation rho z)
      (lebesgue N) := by
  have ha := AlphaZero.alphaZeroWindow_pos hN hp
  have h := full_class_far_tail_bound hN hp hrho ha (AlphaZero.alphaZeroWindow_lt_N hN hp)
    (AlphaZero.alphaZeroWindow_lt_critical hN hp) ha.le (le_rfl : (1 : ℝ) ≤ 1)
  simpa only [criticalTailKernel_one] using h.1

/-- Literal uniform tail quantifiers for the FULL class, including alpha=0.
This is stronger than a bound along one chosen original-state sequence. -/
theorem full_class_uniform_far_tails {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ R ≥ 1, ∀ alpha : ℝ, alpha ≤ AlphaZero.alphaZeroWindow N p →
      ∀ rho : Profile N, DensityClass N (2 / p) rho →
        Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
          AlphaZero.correlation rho z) (lebesgue N) ∧
        |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
          ∂lebesgue N| < epsilon := by
  have ha := AlphaZero.alphaZeroWindow_pos hN hp
  have haN := AlphaZero.alphaZeroWindow_lt_N hN hp
  have hac := AlphaZero.alphaZeroWindow_lt_critical hN hp
  have hlimit := AlphaZero.criticalTailCost_tendsto hN hp ha haN hac
  have hsmall : ∀ᶠ R : ℝ in atTop,
      AlphaZero.criticalTailCost N p (AlphaZero.alphaZeroWindow N p) R < epsilon :=
    hlimit.eventually (gt_mem_nhds hepsilon)
  obtain ⟨R, hR, hRepsilon⟩ := ((eventually_ge_atTop (1 : ℝ)).and hsmall).exists
  refine ⟨R, hR, ?_⟩
  intro alpha halpha rho hrho
  have h := full_class_far_tail_bound hN hp hrho ha haN hac halpha hR
  exact ⟨h.1, h.2.trans_lt hRepsilon⟩

/-- All energies are bounded above, including every infinite-near member.
This alone does not establish attainment or produce an original ground. -/
theorem extendedEnergy_upper_bound {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    extendedEnergy rho ≤ ((AlphaZero.firstCoefficient N +
      AlphaZero.criticalTailCost N p (AlphaZero.alphaZeroWindow N p) 1 /
        AlphaZero.sphereCoefficient N : ℝ) : WithBot ℝ) := by
  classical
  by_cases hn : FiniteNearForm rho
  · rw [extendedEnergy_eq_coe hn]
    apply WithBot.coe_le_coe.mpr
    have ha := AlphaZero.alphaZeroWindow_pos hN hp
    have ht := (full_class_far_tail_bound hN hp hrho ha
      (AlphaZero.alphaZeroWindow_lt_N hN hp) (AlphaZero.alphaZeroWindow_lt_critical hN hp)
      ha.le (le_rfl : (1 : ℝ) ≤ 1)).2
    rw [criticalTailKernel_one] at ht
    have hfar : AlphaZero.farCorrelationIntegral 0 rho ≤
        AlphaZero.criticalTailCost N p (AlphaZero.alphaZeroWindow N p) 1 :=
      (le_abs_self _).trans ht
    have hS := AlphaZero.sphereCoefficient_pos hN
    have hn0 := AlphaZero.nearTranslationIntegral_nonneg 0 rho
    have hnear : 0 ≤ AlphaZero.nearTranslationIntegral 0 rho /
        (2 * AlphaZero.sphereCoefficient N) :=
      div_nonneg hn0 (mul_nonneg two_pos.le hS.le)
    have hdiv := div_le_div_of_nonneg_right hfar hS.le
    rw [AlphaZero.criticalForm, hrho.moment_two, mul_one]
    linarith
  · rw [extendedEnergy_eq_bot hn]
    exact bot_le

end TfcTf000.CriticalProfile
end
end
