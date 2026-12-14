import Conjectures.Tfc.Tf039.AlphaZeroTrialRestoring
import Conjectures.Tfc.Tf039.CriticalProfileGroundNormalization
import Conjectures.Tfc.Tf039.CriticalProfileRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual original root legality and moment restoration before Lm recovery

F042 / TF029, original Section 6. The actual limit before mass recovery is NOT mislabeled
as a two-unit-moment DensityClass member. Its genuine nonnegative root has
L2 mass equal to the possibly deficient Lm moment and L2p moment equal to
its density L2 mass. Original finite-alpha integrability, nonzero root,
positive Lm moment, literal two-moment normalization and the full-real own-P
comparison are proved from these actual domains. The original Gamma Riesz
coefficient and logarithmic denominator remain literal for every p>1.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- The actual source restoring quotient, before any moment recovery. -/
def densityRestoringQuotient {N : ℕ} (p : ℝ) (rho : Profile N) (alpha : ℝ) : ℝ :=
  AlphaZero.pairEnergy (rieszKernel N alpha) rho rho /
    AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha

/-- Only finite power membership is needed at m=2/p, including m<1. -/
theorem partial_root_memLp_two {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) :
    MemLp (densityRoot p rho) 2 (lebesgue N) := by
  have he : (2 / p) / (1 / p) = (2 : ℝ) := by field_simp [hp.ne']
  have h := memLp_absPow (one_div_pos.mpr hp) hm
  simpa only [he, ENNReal.ofReal_ofNat, densityRoot] using h

theorem partial_root_memLp_2p {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (h2 : MemLp rho 2 (lebesgue N)) :
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N) := by
  have he : (2 : ℝ) / (1 / p) = 2 * p := by field_simp [hp.ne']
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using h2
  have h := memLp_absPow (N := N) (rho := rho) (r := 2) (s := 1 / p)
    (one_div_pos.mpr hp) htwo
  simpa only [he, densityRoot] using h

/-- Actual original-domain membership, without either prescribed moment. -/
theorem partial_root_admissible {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (alpha : ℝ) :
    AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) := by
  change MemLp (densityRoot p rho) 2 (lebesgue N) ∧
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N)
  exact ⟨partial_root_memLp_two hp hm, partial_root_memLp_2p hp h2⟩

theorem partial_root_massL2 {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho) :
    massL2 (densityRoot p rho) = localLq (2 / p) rho := by
  rw [← AlphaZero.density_m_moment hp]
  exact localLq_congr_ae (densityRoot_density_ae hp hnonnegative) (2 / p)

theorem partial_root_localLq {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho) :
    localLq (2 * p) (densityRoot p rho) = massL2 rho := by
  rw [← AlphaZero.density_massL2]
  exact massL2_congr_ae (densityRoot_density_ae hp hnonnegative)

/-- Unit density L2, rather than an assumed Lm equality, excludes a zero root. -/
theorem partial_root_nonzero {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho) (hM : massL2 rho = 1) :
    NonzeroAE (densityRoot p rho) := by
  intro hz
  have hB := localLq_congr_ae hz (2 * p)
  rw [partial_root_localLq hp hnonnegative, hM] at hB
  have h2p : (2 * p : ℝ) ≠ 0 := (mul_pos two_pos hp).ne'
  simp only [localLq, absPow, Pi.zero_apply, abs_zero, Real.zero_rpow h2p, integral_zero] at hB
  norm_num at hB

/-- A positive Lm integral is paid by the actual finite nonzero original root. -/
theorem partial_moment_pos {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) :
    0 < localLq (2 / p) rho := by
  have hroot := partial_root_admissible hp hm h2 0
  have hnz := partial_root_nonzero hp hnonnegative hM
  rw [← partial_root_massL2 hp hnonnegative]
  exact hroot.massL2_pos hnz

/-- The actual finite-alpha pair, for the density before mass recovery itself, is integrable
in the full original domain; no Riesz finiteness oracle is supplied. -/
theorem partial_density_riesz_pair_integrable {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hp : 0 < p := hparams.p_pos
  have hroot := partial_root_admissible hp hm h2 alpha
  have hraw : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)))
      ((lebesgue N).prod (lebesgue N)) := by
    exact (hroot.coulomb_integrable hparams).congr (Eventually.of_forall fun z => by
      change absPow p (densityRoot p rho) z.1 *
        (rieszKernel N alpha (z.1 - z.2) * absPow p (densityRoot p rho) z.2) =
        absPow p (densityRoot p rho) z.1 * rieszKernel N alpha (z.1 - z.2) *
          absPow p (densityRoot p rho) z.2
      ring)
  exact hraw.congr (pairIntegrand_congr_ae
    (densityRoot_density_ae hp hnonnegative) (rieszKernel N alpha))

theorem partial_root_interaction_eq_pair {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) :
    interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      AlphaZero.pairEnergy (rieszKernel N alpha) rho rho := by
  have hp : 0 < p := hparams.p_pos
  calc
    _ = AlphaZero.pairEnergy (rieszKernel N alpha)
        (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)) :=
      AlphaZero.interaction_eq_pairEnergy hparams (partial_root_admissible hp hm h2 alpha)
    _ = _ := integral_congr_ae (pairIntegrand_congr_ae
      (densityRoot_density_ae hp hnonnegative) (rieszKernel N alpha))

/-- Exact original two-moment normalization, including the possibly deficient
Lm moment. The actual normalized root is legal by the frozen gauge theorem. -/
theorem partial_normalized_interaction_eq_restored {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p)
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) :
    interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
      (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot p rho)) = densityRestoringQuotient p rho alpha := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv := partial_root_admissible hp0 hm h2 alpha
  have hnz := partial_root_nonzero hp0 hnonnegative hM
  rw [AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hnz]
  change interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) /
    (massL2 (densityRoot p rho) ^ AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
      localLq (2 * p) (densityRoot p rho) ^
        AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha)) = _
  rw [partial_root_interaction_eq_pair hparams hnonnegative hm h2,
    partial_root_massL2 hp0 hnonnegative, partial_root_localLq hp0 hnonnegative,
    AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
  rfl

/-- Literal centered density pair energy is the paid normalized original
interaction, with explicit original dimension transport. -/
theorem centered_density_pairEnergy_eq_interaction {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    AlphaZero.pairEnergy (rieszKernel N alpha)
      (centeredNormalizedDensity N p alpha u) (centeredNormalizedDensity N p alpha u) =
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
        (centeredNormalizedRoot N p alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hw := AlphaZero.normalizedProfile_admissible hv.isAdmissible
    hv.isPohozaevCompetitor.1 hv.isPohozaevCompetitor.2.1
  have hraw := (AlphaZero.interaction_eq_pairEnergy hv.isAdmissible hw).symm
  exact Eq.mp (by rfl) hraw

/-- Every original ground dominates the ACTUAL legal restored pre-recovery limit
trial. Neither a limiting maximizer nor a trial-legality premise is assumed. -/
theorem original_centered_pairEnergy_ge_restored {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) {u rho : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u)
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) :
    densityRestoringQuotient p rho alpha ≤ AlphaZero.pairEnergy (rieszKernel N alpha)
      (centeredNormalizedDensity N p alpha u) (centeredNormalizedDensity N p alpha u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv := partial_root_admissible hp0 hm h2 alpha
  have hnz := partial_root_nonzero hp0 hnonnegative hM
  have hground := (OriginalRearrangement.original_ground_rearrangement hu).1
  have htrial := AlphaZero.normalizedProfile_admissible hu.isAdmissible hv hnz
  have htrialA := AlphaZero.normalizedProfile_massL2 hu.isAdmissible hv hnz
  have htrialB := AlphaZero.normalizedProfile_localLq hu.isAdmissible hv hnz
  have hbound := AlphaZero.ground_normalized_interaction_ge hground htrial htrialA htrialB
  rw [partial_normalized_interaction_eq_restored hN hp hu.isAdmissible hnonnegative hm h2 hM] at hbound
  rw [centered_density_pairEnergy_eq_interaction hu]
  exact Eq.mp (by rfl) hbound

/-- The entire nonradial two-unit-moment class is a special case of the same
actual original-ground comparison, without a finite-near restriction. -/
theorem original_centered_pairEnergy_ge_every_density {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) {u tau : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u)
    (htau : DensityClass N (2 / p) tau) :
    AlphaZero.pairEnergy (rieszKernel N alpha) tau tau ≤
      AlphaZero.pairEnergy (rieszKernel N alpha)
        (centeredNormalizedDensity N p alpha u) (centeredNormalizedDensity N p alpha u) := by
  have h := original_centered_pairEnergy_ge_restored hN hp hu htau.nonnegative
    htau.memLp_m htau.memLp_two htau.moment_two
  simpa only [densityRestoringQuotient, AlphaZero.criticalTrialDenominator,
    htau.moment_m, htau.moment_two, Real.one_rpow, one_mul, div_one] using h

end TfcTf000.CriticalProfile
