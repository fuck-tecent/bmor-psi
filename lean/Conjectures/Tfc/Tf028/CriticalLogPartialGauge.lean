import Conjectures.Tfc.Tf028.CriticalLogGroundNormalization
import Conjectures.Tfc.Tf028.CriticalLogTruncations
import Conjectures.Tfc.Tf028.CriticalProfileDensityGauge
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.



noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def densityTrialDenominator (N : ℕ) (beta epsilon A B : ℝ) : ℝ :=
  A ^ densityMassExponent N beta epsilon * B ^ densityLocalExponent N beta epsilon

def densityGauge {N : ℕ} (beta epsilon : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) 2
    (AlphaZero.normalizedProfile
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (densityRoot rho))

/-- Only the actual two finite source powers are needed for original root legality. -/
theorem partial_p2_root_admissible {N : ℕ} {beta : ℝ} {rho : Profile N}
    (h1 : MemLp rho 1 (lebesgue N))
    (hb : MemLp rho (ENNReal.ofReal beta) (lebesgue N)) (alpha : ℝ) :
    AdmissibleFunction (AlphaZero.zeroParameters N 2 (2 * beta) alpha) (densityRoot rho) := by
  have h1' : MemLp rho (ENNReal.ofReal (2 / (2 : ℝ))) (lebesgue N) := by
    simpa only [show (2 : ℝ) / 2 = 1 from by norm_num, ENNReal.ofReal_one] using h1
  have htwo : MemLp (densityRoot rho) 2 (lebesgue N) := by
    simpa only [CriticalProfile.densityRoot, densityRoot] using
      CriticalProfile.partial_root_memLp_two (by norm_num : (0 : ℝ) < 2) h1'
  have hq : MemLp (densityRoot rho) (ENNReal.ofReal (2 * beta)) (lebesgue N) := by
    have h := CriticalProfile.memLp_absPow (by norm_num : (0 : ℝ) < 1 / 2) hb
    have heq : beta / (1 / 2) = 2 * beta := by ring
    simpa only [heq, densityRoot] using h
  change MemLp (densityRoot rho) 2 (lebesgue N) ∧
    MemLp (densityRoot rho) (ENNReal.ofReal (2 * beta)) (lebesgue N)
  exact ⟨htwo, hq⟩


theorem partial_p2_root_massL2 {N : ℕ} {rho : Profile N}
    (hnn : NonnegativeAE rho) : massL2 (densityRoot rho) = localLq 1 rho := by
  simpa only [CriticalProfile.densityRoot, densityRoot,
    show (2 : ℝ) / 2 = 1 from by norm_num] using
      CriticalProfile.partial_root_massL2 (by norm_num : (0 : ℝ) < 2) hnn

/-- The changed q moment is the actual density beta moment, including beta<2. -/
theorem partial_p2_root_localLq {N : ℕ} (beta : ℝ) (rho : Profile N) :
    localLq (2 * beta) (densityRoot rho) = localLq beta rho := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [densityRoot, absPow,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (rho x)) (1 / 2)),
    ← Real.rpow_mul (abs_nonneg (rho x))]
  congr 1
  ring

/-- Actual original-domain Fubini and AE re-powering precede Gamma cancellation. -/
theorem partial_p2_root_interaction_eq_gamma_raw {N : ℕ} {beta epsilon : ℝ}
    (hparams : (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (h1 : MemLp rho 1 (lebesgue N))
    (hb : MemLp rho (ENNReal.ofReal beta) (lebesgue N)) :
    interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (densityRoot rho) = rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon rho := by
  have hv := partial_p2_root_admissible h1 hb ((N : ℝ) - epsilon)
  calc
    _ = AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon))
        (absPow (N := N) 2 (densityRoot rho)) (absPow (N := N) 2 (densityRoot rho)) :=
      AlphaZero.interaction_eq_pairEnergy hparams hv
    _ = CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho :=
      integral_congr_ae (CriticalProfile.pairIntegrand_congr_ae
        (densityRoot_density_ae hnn) (rieszKernel N ((N : ℝ) - epsilon)))
    _ = _ := rieszDensityEnergy_eq_gamma_raw epsilon rho

/-- Actual positive energy, rather than a unit-moment premise, excludes the zero root. -/
theorem partial_p2_root_nonzero_of_rawEnergy_pos {N : ℕ} {beta epsilon : ℝ}
    (hparams : (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (h1 : MemLp rho 1 (lebesgue N))
    (hb : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hE : 0 < rawDensityEnergy epsilon rho) : NonzeroAE (densityRoot rho) := by
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos hparams.alpha_pos hparams.alpha_lt_N
  have hD : 0 < interaction
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) (densityRoot rho) := by
    rw [partial_p2_root_interaction_eq_gamma_raw hparams hnn h1 hb]
    exact mul_pos hGamma hE
  intro hz
  have hzero : interaction
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) (densityRoot rho) = 0 :=
    P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
  exact hD.ne' hzero

theorem densityTrialDenominator_pos {N : ℕ} {beta epsilon A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) : 0 < densityTrialDenominator N beta epsilon A B :=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)

set_option maxHeartbeats 800000 in
/-- The SAME named legal gauge pays both unit moments and the actual source ratio. -/
theorem densityGauge_data {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hnn : NonnegativeAE rho) (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hE : 0 < rawDensityEnergy epsilon rho) :
    0 < localLq 1 rho ∧ 0 < localLq beta rho ∧
    DensityClass N beta (densityGauge beta epsilon rho) ∧
    rawDensityEnergy epsilon (densityGauge beta epsilon rho) =
      rawDensityEnergy epsilon rho /
        densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho) := by
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hparams := p2_parameters_admissible hN hb he heN hedual
  have hv := partial_p2_root_admissible h1 hbeta ((N : ℝ) - epsilon)
  have hnz := partial_p2_root_nonzero_of_rawEnergy_pos hparams hnn h1 hbeta hE
  have hA : 0 < localLq 1 rho := by
    rw [← partial_p2_root_massL2 hnn]
    exact hv.massL2_pos hnz
  have hB : 0 < localLq beta rho := by
    rw [← partial_p2_root_localLq beta rho]
    exact P2Mass.localLq_pos (params := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (u := densityRoot rho) hv hparams.q_pos hnz
  have hclass := normalized_p2_density_class hparams (by rfl) hv hnz
  change DensityClass N ((2 * beta) / 2) (densityGauge beta epsilon rho) at hclass
  have hbeq : (2 * beta) / 2 = beta := by ring
  rw [hbeq] at hclass
  have hw := AlphaZero.normalizedProfile_admissible hparams hv hnz
  have hpair := AlphaZero.interaction_eq_pairEnergy hparams hw
  change interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (AlphaZero.normalizedProfile
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) (densityRoot rho)) =
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (densityGauge beta epsilon rho) at hpair
  have hGammaPair := hpair.trans
    (rieszDensityEnergy_eq_gamma_raw epsilon (densityGauge beta epsilon rho))
  have hQ := AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hnz
  change interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (AlphaZero.normalizedProfile
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) (densityRoot rho)) =
    interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) (densityRoot rho) /
      (massL2 (densityRoot rho) ^ AlphaZero.massExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) *
        localLq (2 * beta) (densityRoot rho) ^ AlphaZero.localExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))) at hQ
  rw [partial_p2_root_interaction_eq_gamma_raw hparams hnn h1 hbeta,
    partial_p2_root_massL2 hnn, partial_p2_root_localLq beta rho,
    original_massExponent_eq hN hb, original_localExponent_eq hN hb] at hQ
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  refine ⟨hA, hB, hclass, ?_⟩
  apply mul_left_cancel₀ hGamma.ne'
  calc
    _ = interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
        (AlphaZero.normalizedProfile
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) (densityRoot rho)) :=
      hGammaPair.symm
    _ = rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon rho /
        densityTrialDenominator N beta epsilon (localLq 1 rho) (localLq beta rho) := hQ
    _ = _ := mul_div_assoc _ _ _

/-- Generic actual root rearrangement plus original positive scaling pays radiality. -/
theorem densityGauge_centered_of_rearrangement {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hE : 0 < rawDensityEnergy epsilon rho) : CenteredRadial (densityGauge beta epsilon rho) := by
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hparams := p2_parameters_admissible hN hb he heN hedual
  have hnn : NonnegativeAE rho := Eventually.of_forall hrepr.target_nonnegative
  have hv := partial_p2_root_admissible h1 hbeta ((N : ℝ) - epsilon)
  have hnz := partial_p2_root_nonzero_of_rawEnergy_pos hparams hnn h1 hbeta hE
  have h1' : MemLp rho (ENNReal.ofReal (2 / (2 : ℝ))) (lebesgue N) := by
    simpa only [show (2 : ℝ) / 2 = 1 from by norm_num, ENNReal.ofReal_one] using h1
  have hself := CriticalProfile.root_self_rearrangement_of_target
    (by norm_num : (0 : ℝ) < 2) hrepr h1'
  change OriginalRearrangement.IsSymmetricDecreasingRearrangement
    (densityRoot rho) (densityRoot rho) at hself
  have hrad := CriticalProfile.normalized_rearranged_density_centered hparams hv hnz hself
  change CenteredRadial (densityGauge beta epsilon rho) at hrad
  exact hrad

end TfcTf000.CriticalLog
