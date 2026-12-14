import Conjectures.Tfc.Tf029.CriticalProfileRoots
import Conjectures.Tfc.Tf029.CriticalProfileAE
import Conjectures.Tfc.Tf029.AlphaZeroCriticalFarTails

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
