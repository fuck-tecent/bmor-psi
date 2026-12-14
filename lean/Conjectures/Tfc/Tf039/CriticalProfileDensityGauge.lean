import Conjectures.Tfc.Tf039.CriticalProfileFixedAlphaContinuity
import Conjectures.Tfc.Tf039.CriticalProfileRadialCompactness
import Conjectures.Tfc.Tf039.CriticalProfileSchwarz

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-alpha recovery of BOTH moments on the extracted subsequence

F042 / TF029, original Section 1. The actual positive full-class supremum,
root legality and frozen two-moment gauge rule out either lost moment.
The centered maximizing sequence is an INTERNAL source input which the
remaining generic non-strict Riesz comparison must produce. Neither it
nor this supporting consumer is substituted for the final existence claim.
No maximizing limit, endpoint moment or ground is supplied as a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- A positive ACTUAL interaction excludes a zero root, and the frozen
original gauge supplies a legal full-class trial with the exact denominator.
Both positive moments are derived from actual nonzero original-domain roots. -/
theorem partial_density_normalizing_trial {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    0 < localLq (2 / p) rho ∧ 0 < massL2 rho ∧
      ∃ tau : Profile N, DensityClass N (2 / p) tau ∧
        rieszDensityEnergy N alpha tau = rieszDensityEnergy N alpha rho /
          AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  let v : Profile N := densityRoot p rho
  have hv : AdmissibleFunction params v := partial_root_admissible hp0 hm h2 alpha
  have hDroot : interaction params v = rieszDensityEnergy N alpha rho :=
    partial_root_interaction_eq_pair hparams hnonnegative hm h2
  have hvz : NonzeroAE v := by
    intro hz
    have hzero : interaction params v = 0 := P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
    exact hD.ne' (hDroot.symm.trans hzero)
  have hA : 0 < localLq (2 / p) rho := by
    rw [← partial_root_massL2 hp0 hnonnegative]
    exact hv.massL2_pos hvz
  have hB : 0 < massL2 rho := by
    rw [← partial_root_localLq hp0 hnonnegative]
    exact P2Mass.localLq_pos (params := params) (u := v) hv hparams.q_pos hvz
  let w : Profile N := AlphaZero.normalizedProfile params v
  let tau : Profile N := absPow (N := N) p w
  have hw : AdmissibleFunction params w := AlphaZero.normalizedProfile_admissible hparams hv hvz
  have hclass : DensityClass N (2 / p) tau :=
    Eq.mp (by rfl) (normalized_critical_density_class hparams hv hvz (by rfl))
  have hpair : interaction params w = rieszDensityEnergy N alpha tau :=
    Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hw)
  have hQ : interaction params w = rieszDensityEnergy N alpha rho /
      AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
    calc
      _ = AlphaZero.quotient params v := AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hvz
      _ = _ := by
        change interaction params (densityRoot p rho) /
          (massL2 (densityRoot p rho) ^ AlphaZero.massExponent params *
            localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent params) = _
        rw [partial_root_interaction_eq_pair hparams hnonnegative hm h2,
          partial_root_massL2 hp0 hnonnegative, partial_root_localLq hp0 hnonnegative,
          AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
        rfl
  exact ⟨hA, hB, tau, hclass, hpair.symm.trans hQ⟩

/-- Literal no-loss argument at a FIXED positive alpha. Both strictly
positive original exponents are retained, including all m<1 sectors. -/
theorem fixed_alpha_moments_eq_one_of_energy_eq_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) (hA : localLq (2 / p) rho ≤ 1)
    (h2 : MemLp rho 2 (lebesgue N)) (hB : massL2 rho ≤ 1)
    (henergy : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    localLq (2 / p) rho = 1 ∧ massL2 rho = 1 := by
  have hS : 0 < unitDensitySupremum N p alpha := (unitDensitySupremum_bounds hN hp ha haN hac).1
  have hD : 0 < rieszDensityEnergy N alpha rho := by rw [henergy]; exact hS
  obtain ⟨hApos, hBpos, tau, htau, hrestored⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hnonnegative hm h2 hD
  have hbound := htau.rieszDensityEnergy_le_supremum hN hp ha haN hac
  rw [hrestored, henergy] at hbound
  have hdenpos := AlphaZero.criticalTrialDenominator_pos N p hApos hBpos alpha
  have hdenge : 1 ≤ AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
    have hmul := (div_le_iff₀ hdenpos).mp hbound
    nlinarith
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have heA : 0 < p * alpha / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_massExponent hN hp alpha]
    exact AlphaZero.massExponent_pos hparams
  have heB : 0 < 1 - alpha / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_localExponent hN hp alpha]
    exact AlphaZero.localExponent_pos hparams
  have hAle := Real.rpow_le_one hApos.le hA heA.le
  have hBle := Real.rpow_le_one hBpos.le hB heB.le
  constructor
  · apply le_antisymm hA
    by_contra hnot
    have hAlt : localLq (2 / p) rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hApos.le hAlt heA
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha < 1 := by
      calc
        _ ≤ localLq (2 / p) rho ^ (p * alpha / ((N : ℝ) * (p - 1))) * 1 :=
          mul_le_mul_of_nonneg_left hBle (Real.rpow_nonneg hApos.le _)
        _ < 1 := by simpa only [mul_one] using hpowlt
    exact hdenlt.not_ge hdenge
  · apply le_antisymm hB
    by_contra hnot
    have hBlt : massL2 rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hBpos.le hBlt heB
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha < 1 := by
      calc
        _ ≤ 1 * massL2 rho ^ (1 - alpha / ((N : ℝ) * (p - 1))) :=
          mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg hBpos.le _)
        _ < 1 := by simpa only [one_mul] using hpowlt
    exact hdenlt.not_ge hdenge

/-- The original direct-method internal consumer: ACTUAL centered unit
maximizing sequence, ACTUAL extracted deficient limit, then BOTH recovered
moments and a maximizer against EVERY full nonradial class member.
The generic Riesz rearrangement producer remains a separate unpaid input
to the final existence theorem; it is not postulated by this declaration. -/
theorem centered_maximizing_sequence_attains_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hradial : ∀ n, CenteredRadial (f n))
    (hmax : Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
      (𝓝 (unitDensitySupremum N p alpha))) :
    ∃ rho : Profile N, CenteredRadial rho ∧ DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha ∧
      ∀ tau : Profile N, DensityClass N (2 / p) tau →
        rieszDensityEnergy N alpha tau ≤ rieszDensityEnergy N alpha rho := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm0 : 0 < 2 / p := div_pos two_pos hp0
  have hm2 : 2 / p < (2 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  obtain ⟨sigma, hsigma, rho, hradialRho, hnn, hmeas, hpoint, hm, hAm, h2, hM2, hExt⟩ :=
    centered_density_sequence_exterior_subsequence hN hm0 hm2 hclass hradial
  have hD := full_class_fixed_alpha_energy_tendsto_of_exterior hN hp ha haN hac
    (fun n => hclass (sigma n)) hnn hm h2 hM2 hExt
  have hmaxSigma : Tendsto (fun n => rieszDensityEnergy N alpha (f (sigma n))) atTop
      (𝓝 (unitDensitySupremum N p alpha)) := hmax.comp hsigma.tendsto_atTop
  have henergy : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha :=
    (tendsto_nhds_unique hmaxSigma hD).symm
  obtain ⟨hAmOne, hM2One⟩ := fixed_alpha_moments_eq_one_of_energy_eq_supremum
    hN hp ha haN hac hnn hm hAm h2 hM2 henergy
  refine ⟨rho, hradialRho, ⟨hnn, hm, h2, hAmOne, hM2One⟩, henergy, ?_⟩
  intro tau htau
  rw [henergy]
  exact htau.rieszDensityEnergy_le_supremum hN hp ha haN hac

end TfcTf000.CriticalProfile
end
end


section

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
end
end
