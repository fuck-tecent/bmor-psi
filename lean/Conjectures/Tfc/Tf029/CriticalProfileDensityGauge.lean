import Conjectures.Tfc.Tf029.CriticalProfileFixedAlphaAttainment
import Conjectures.Tfc.Tf029.CriticalProfileSchwarz

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The literal two-moment density gauge and its actual centered witness

F042 / TF029, original Section 1. The full-class test approximation and
compact-test Riesz comparison must be followed by the SAME original
amplitude and spatial gauge. The earlier existential normalizing trial
does not expose its witness's radial content, so this consumer names that
literal gauge, reuses the frozen normalization bodies, and proves its
centered content from the actual positive-radius root profile. No ground,
maximizer, unit moment, origin bound or convergence is assumed here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact frozen original normalization, applied to the actual density root. -/
def densityGauge {N : ℕ} (p alpha : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) p
    (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho))

theorem partial_root_nonzero_of_rieszDensityEnergy_pos {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    NonzeroAE (densityRoot p rho) := by
  intro hz
  have hzero := P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
  have hroot := partial_root_interaction_eq_pair hparams hnn hm h2
  exact hD.ne' (hroot.symm.trans hzero)

/-- Both positive moments, class legality and the exact restored energy
belong to the NAMED physical gauge, rather than an unrelated witness. -/
theorem densityGauge_data {N : ℕ} (hN : 1 ≤ N) {p alpha : ℝ}
    (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnn : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    0 < localLq (2 / p) rho ∧ 0 < massL2 rho ∧
      DensityClass N (2 / p) (densityGauge p alpha rho) ∧
      rieszDensityEnergy N alpha (densityGauge p alpha rho) =
        rieszDensityEnergy N alpha rho /
          AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : AdmissibleFunction params (densityRoot p rho) := partial_root_admissible hp0 hm h2 alpha
  have hnz : NonzeroAE (densityRoot p rho) :=
    partial_root_nonzero_of_rieszDensityEnergy_pos hparams hnn hm h2 hD
  obtain ⟨hA, hB, tau, htau, hE⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hnn hm h2 hD
  have hclass : DensityClass N (2 / p) (densityGauge p alpha rho) :=
    Eq.mp (by rfl) (normalized_critical_density_class hparams hv hnz (by rfl))
  have hw := AlphaZero.normalizedProfile_admissible hparams hv hnz
  have hpair : rieszDensityEnergy N alpha (densityGauge p alpha rho) =
      interaction params (AlphaZero.normalizedProfile params (densityRoot p rho)) :=
    Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hw).symm
  refine ⟨hA, hB, hclass, hpair.trans ?_⟩
  rw [AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hnz]
  change interaction params (densityRoot p rho) /
    (massL2 (densityRoot p rho) ^ AlphaZero.massExponent params *
      localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent params) = _
  rw [partial_root_interaction_eq_pair hparams hnn hm h2,
    partial_root_massL2 hp0 hnn, partial_root_localLq hp0 hnn,
    AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
  rfl

/-- The positive root of an ACTUAL rearranged density is itself a genuine
centered decreasing rearrangement. Only positive-radius values are used;
the original null-origin convention and every m<1 sector are retained. -/
theorem root_self_rearrangement_of_target {N : ℕ} {p : ℝ} (hp : 0 < p)
    {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) :
    OriginalRearrangement.IsSymmetricDecreasingRearrangement
      (densityRoot p rho) (densityRoot p rho) := by
  have hroot := partial_root_memLp_two hp hm
  have hmeas : AEMeasurable (densityRoot p rho) (lebesgue N) := hroot.aemeasurable
  have hnn (x : Space N) : 0 ≤ densityRoot p rho x := densityRoot_nonnegative p rho x
  refine ⟨hmeas, Eventually.of_forall hnn,
    fun t ht => superlevelDistribution_lt_top hroot ht, hmeas, hnn, ?_, fun _ _ => rfl⟩
  obtain ⟨U, hU, hUnn, hpoint⟩ := hrepr.target_radial
  refine ⟨fun r => U r ^ (1 / p), ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    exact Real.rpow_le_rpow (hUnn s hs) (hU hr hs hrs) (one_div_pos.mpr hp).le
  · intro r hr
    exact Real.rpow_nonneg (hUnn r hr) _
  · intro x hx
    change |rho x| ^ (1 / p) = U ‖x‖ ^ (1 / p)
    rw [abs_of_nonneg (hrepr.target_nonnegative x), hpoint x hx]

/-- The SAME named gauge is centered, from a proved root criterion.
Radiality is neither assumed for the gauge nor inferred from its moments. -/
theorem densityGauge_centered_of_rearrangement {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {f rho : Profile N}
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    CenteredRadial (densityGauge p alpha rho) := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnn : NonnegativeAE rho := Eventually.of_forall hrepr.target_nonnegative
  have hv : AdmissibleFunction params (densityRoot p rho) := partial_root_admissible hp0 hm h2 alpha
  have hnz : NonzeroAE (densityRoot p rho) :=
    partial_root_nonzero_of_rieszDensityEnergy_pos hparams hnn hm h2 hD
  have hself := root_self_rearrangement_of_target hp0 hrepr hm
  exact Eq.mp (by rfl) (normalized_rearranged_density_centered hparams hv hnz hself)

end TfcTf000.CriticalProfile
