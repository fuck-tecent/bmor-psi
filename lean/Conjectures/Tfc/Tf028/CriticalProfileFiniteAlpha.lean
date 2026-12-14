import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf028.AlphaZeroFixedTrialFirstOrder
import Conjectures.Tfc.Tf028.AlphaZeroInteractionBounds
import Conjectures.Tfc.Tf028.AlphaZeroTrialRestoring
import Conjectures.Tfc.Tf028.CriticalProfileFar
import Conjectures.Tfc.Tf028.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf028.CriticalProfileRadialEnvelope
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual moving-order near bound for every original ground

F042 / TF029, original Section 3 (3.1)-(3.2). A fixed legal ball trial and
the original full-real own-P comparison give the lower first-order value.
The exact original Gamma identity, scalar coefficient limits and the full
nonradial two-moment far bound then give a single near bound BEFORE choosing
any original ground. This concerns the ACTUAL positive-alpha near integral;
no uniform alpha=0 near-form bound, branch, existence or compactness premise.
The sequence corollary covers every alpha sequence, whether monotone or not.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

theorem ball_density_class {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    DensityClass N m (AlphaZero.ballTrial N) :=
  ⟨AlphaZero.ballTrial_nonnegativeAE N, AlphaZero.ballTrial_memLp N (ENNReal.ofReal m),
    AlphaZero.ballTrial_memLp N 2, AlphaZero.ballTrial_localLq hN hm, AlphaZero.ballTrial_massL2 hN⟩

/-- Uniform in ALL actual original grounds, not a selected family. -/
theorem every_original_ground_near_eventual_bound {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), ∀ u : Profile N,
      IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u →
        AlphaZero.nearTranslationIntegral alpha (centeredNormalizedDensity N p alpha u) ≤ C := by
  let S := AlphaZero.sphereCoefficient N
  let a := AlphaZero.alphaZeroWindow N p
  let c0 := 1 / (2 * S)
  let lower := c0 / 2
  let upper := 1 / S + 1
  let B := |AlphaZero.criticalTailCost N p a 1| + 1
  let L := AlphaZero.criticalForm (AlphaZero.ballTrial N) - 1
  let A := AlphaZero.firstCoefficient N + 1
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  have ha : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have hc0 : 0 < c0 := one_div_pos.mpr (mul_pos two_pos hS)
  have hlower : 0 < lower := half_pos hc0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef := AlphaZero.rieszConstant_div_alpha_tendsto hN
  have hnearcoef : Tendsto (fun alpha : ℝ => rieszConstant N alpha / (2 * alpha))
      (𝓝[>] (0 : ℝ)) (𝓝 c0) := by
    convert hcoef.div_const 2 using 1
    · funext alpha
      ring
    · dsimp only [c0, S]
      ring
  have hnearSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      lower < rieszConstant N alpha / (2 * alpha) :=
    hnearcoef.eventually (lt_mem_nhds (half_lt_self hc0))
  have hfarSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), rieszConstant N alpha / alpha < upper :=
    hcoef.eventually (gt_mem_nhds (lt_add_one (1 / S)))
  have hmassSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha < A :=
    (AlphaZero.kernelMassFactor_first_order hN).eventually
      (gt_mem_nhds (lt_add_one (AlphaZero.firstCoefficient N)))
  have hballSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      L < (AlphaZero.pairEnergy (rieszKernel N alpha) (AlphaZero.ballTrial N)
        (AlphaZero.ballTrial N) - 1) / alpha :=
    (AlphaZero.ballTrial_pairEnergy_first_order_tendsto hN).eventually
      (lt_mem_nhds (sub_lt_self (AlphaZero.criticalForm (AlphaZero.ballTrial N)) zero_lt_one))
  have hwindow : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), alpha < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine ⟨(A + upper * B - L) / lower, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hwindow, hnearSmall, hfarSmall,
    hmassSmall, hballSmall] with alpha halpha hwindow hnearSmall hfarSmall hmassSmall hballSmall
  intro u hu
  let params := AlphaZero.zeroParameters N p (2 * p) alpha
  let rho : Profile N := centeredNormalizedDensity N p alpha u
  have hclass : DensityClass N (2 / p) rho := every_original_centered_density_class hu
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hcompare := ground_pairEnergy_ge_every_density hv
    (ball_density_class hN (div_pos two_pos (zero_lt_one.trans hp)))
  have hcompareTyped : AlphaZero.pairEnergy (rieszKernel N alpha) (AlphaZero.ballTrial N)
      (AlphaZero.ballTrial N) ≤ interaction params
        (AlphaZero.normalizedProfile params (OriginalRearrangement.schwarzRearrangement (N := N) u)) :=
    Eq.mp (by rfl) hcompare
  have hDlower : L < (interaction params
      (AlphaZero.normalizedProfile params (OriginalRearrangement.schwarzRearrangement (N := N) u)) - 1) / alpha :=
    hballSmall.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hcompareTyped 1) halpha.le)
  have hidentityRaw := (AlphaZero.ground_critical_first_order_identity hv rfl).2.2
  have hidentity : (interaction params
      (AlphaZero.normalizedProfile params (OriginalRearrangement.schwarzRearrangement (N := N) u)) - 1) / alpha =
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
        (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho :=
    Eq.mp (by rfl) hidentityRaw
  have hfarAbs := (full_class_far_tail_bound hN hp hclass ha
    (AlphaZero.alphaZeroWindow_lt_N hN hp) (AlphaZero.alphaZeroWindow_lt_critical hN hp)
    hwindow.le (le_rfl : (1 : ℝ) ≤ 1)).2
  rw [criticalTailKernel_one] at hfarAbs
  have hfar : AlphaZero.farCorrelationIntegral alpha rho ≤ B :=
    (le_abs_self _).trans (hfarAbs.trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have hcoefPos : 0 < rieszConstant N alpha / alpha :=
    div_pos (rieszConstant_pos halpha hu.isAdmissible.alpha_lt_N) halpha
  have hfarProduct : (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho ≤
      upper * B :=
    (mul_le_mul_of_nonneg_left hfar hcoefPos.le).trans
      (mul_le_mul_of_nonneg_right hfarSmall.le hB)
  have hnear0 := AlphaZero.nearTranslationIntegral_nonneg alpha rho
  have hnearProduct : lower * AlphaZero.nearTranslationIntegral alpha rho ≤
      (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho :=
    mul_le_mul_of_nonneg_right hnearSmall.le hnear0
  apply (le_div_iff₀ hlower).2
  linarith

/-- This sequence bound is derived for arbitrary state choices and alpha
sequences, without inserting the target near bound among the hypotheses. -/
theorem every_original_ground_sequence_near_bound {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) (hpos : ∀ n, 0 < alpha n)
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      AlphaZero.nearTranslationIntegral (alpha n)
        (centeredNormalizedDensity N p (alpha n) (u n)) ≤ C := by
  obtain ⟨C, hC⟩ := every_original_ground_near_eventual_bound hN hp
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hpos⟩
  refine ⟨C, ?_⟩
  filter_upwards [hright.eventually hC] with n hn
  exact hn (u n) (hu n)

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual full-class finite-alpha supremum and its maximizing sequence

F042 / TF029, original Section 1. EVERY fixed alpha in the original
0 < alpha < min(N,N(p-1)) interval is retained. Actual root legality,
positive genuine Gamma-Riesz interaction and the paid near/far estimate
with a=alpha give a finite positive supremum over the ENTIRE nonradial
unit density class. Real-supremum approximation constructs an actual
maximizing sequence. No original ground, radial optimizer, HLS constant,
maximizing sequence or existence conclusion is supplied as a premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The WHOLE original fixed critical parameter interval, not only the
smaller endpoint-estimate window. -/
theorem criticalParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p alpha : ℝ}
    (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : 0 < p := zero_lt_one.trans hp
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + alpha) < 2 * p
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [div_lt_iff₀ hn]
    nlinarith
  · rw [div_lt_iff₀ (add_pos hn ha)]
    nlinarith [mul_pos ha hp0]

/-- Literal original Gamma-Riesz density interaction. All supporting
finiteness theorems below identify this actual real integral. -/
def rieszDensityEnergy (N : ℕ) (alpha : ℝ) (rho : Profile N) : ℝ :=
  AlphaZero.pairEnergy (rieszKernel N alpha) rho rho

/-- The source's full two-integral density supremum at fixed positive alpha. -/
def unitDensitySupremum (N : ℕ) (p alpha : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
    rieszDensityEnergy N alpha rho = d}

/-- Every member's interaction is genuinely finite and STRICTLY positive. -/
theorem DensityClass.rieszDensityEnergy_pos {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    0 < rieszDensityEnergy N alpha rho := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot := hrho.root_admissible hp0 alpha
  have hD := hroot.interaction_pos hparams (hrho.root_nonzero hp0)
  rw [hrho.root_interaction_eq_pair hparams] at hD
  exact hD

/-- Actual boundedness at EVERY allowed fixed alpha uses a=alpha itself;
no small-alpha restriction or sharp HLS oracle is introduced. -/
theorem DensityClass.rieszDensityEnergy_le {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    rieszDensityEnergy N alpha rho ≤ AlphaZero.kernelMassFactor N alpha +
      rieszConstant N alpha * AlphaZero.farCost N p alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hroot : AdmissibleFunction params (densityRoot p rho) := hrho.root_admissible hp0 alpha
  have hA : massL2 (densityRoot p rho) = 1 := hrho.root_massL2 hp0
  have hB : localLq params.q (densityRoot p rho) = 1 := hrho.root_localLq hp0
  have hD := AlphaZero.normalized_interaction_upper hparams hroot (le_rfl : 2 * params.p ≤ params.q)
    hA hB ha haN hac (le_rfl : params.alpha ≤ alpha)
  have hdensity : massL2 (absPow p (densityRoot p rho)) = 1 :=
    (massL2_congr_ae (densityRoot_density_ae hp0 hrho.nonnegative)).trans hrho.moment_two
  have hbound : interaction params (densityRoot p rho) ≤
      AlphaZero.kernelMassFactor N alpha * massL2 (absPow p (densityRoot p rho)) +
        rieszConstant N alpha * AlphaZero.farCost N p alpha := Eq.mp (by rfl) hD
  rw [hrho.root_interaction_eq_pair hparams, hdensity, mul_one] at hbound
  exact hbound

/-- The entire nonradial set of actual fixed-alpha interaction values is bounded. -/
theorem unit_density_energy_values_bddAbove {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    BddAbove {d : ℝ | ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = d} := by
  refine ⟨AlphaZero.kernelMassFactor N alpha + rieszConstant N alpha * AlphaZero.farCost N p alpha, ?_⟩
  rintro d ⟨rho, hrho, rfl⟩
  exact hrho.rieszDensityEnergy_le hN hp ha haN hac

/-- Exact full-class supremum comparison before ANY first ground is known. -/
theorem DensityClass.rieszDensityEnergy_le_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    rieszDensityEnergy N alpha rho ≤ unitDensitySupremum N p alpha :=
  le_csSup (unit_density_energy_values_bddAbove hN hp ha haN hac) ⟨rho, hrho, rfl⟩

/-- A legal actual ball proves strict positivity; the same full-domain bound
proves finiteness. No optimizer, original ground or Riesz inequality is assumed. -/
theorem unitDensitySupremum_bounds {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    0 < unitDensitySupremum N p alpha ∧
      unitDensitySupremum N p alpha ≤ AlphaZero.kernelMassFactor N alpha +
        rieszConstant N alpha * AlphaZero.farCost N p alpha := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : DensityClass N (2 / p) (AlphaZero.ballTrial N) :=
    ball_density_class hN (div_pos two_pos hp0)
  constructor
  · exact (hb.rieszDensityEnergy_pos hN hp ha haN hac).trans_le
      (hb.rieszDensityEnergy_le_supremum hN hp ha haN hac)
  · apply csSup_le
    · exact ⟨rieszDensityEnergy N alpha (AlphaZero.ballTrial N), AlphaZero.ballTrial N, hb, rfl⟩
    · rintro d ⟨rho, hrho, rfl⟩
      exact hrho.rieszDensityEnergy_le hN hp ha haN hac

/-- An ACTUAL full nonradial maximizing sequence exists by the finite real
supremum. Neither it nor a ground/optimizer is supplied as a premise. -/
theorem exists_unit_density_maximizing_sequence {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ f : ℕ → Profile N, (∀ n, DensityClass N (2 / p) (f n)) ∧
      Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
        (𝓝 (unitDensitySupremum N p alpha)) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbd := unit_density_energy_values_bddAbove hN hp ha haN hac
  have hb := ball_density_class (N := N) hN (div_pos two_pos hp0)
  have hne : {d : ℝ | ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = d}.Nonempty :=
    ⟨rieszDensityEnergy N alpha (AlphaZero.ballTrial N), AlphaZero.ballTrial N, hb, rfl⟩
  have hc (n : ℕ) : ∃ rho : Profile N, DensityClass N (2 / p) rho ∧
      unitDensitySupremum N p alpha - 1 / ((n : ℝ) + 1) < rieszDensityEnergy N alpha rho := by
    have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hl : unitDensitySupremum N p alpha - 1 / ((n : ℝ) + 1) <
        unitDensitySupremum N p alpha := by linarith
    obtain ⟨d, ⟨rho, hrho, rfl⟩, hd⟩ := (lt_csSup_iff hbd hne).mp hl
    exact ⟨rho, hrho, hd⟩
  choose f hf hl using hc
  refine ⟨f, hf, ?_⟩
  have hlow : Tendsto (fun n : ℕ => unitDensitySupremum N p alpha - 1 / ((n : ℝ) + 1))
      atTop (𝓝 (unitDensitySupremum N p alpha)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (hl n).le) (fun n => (hf n).rieszDensityEnergy_le_supremum hN hp ha haN hac)

end TfcTf000.CriticalProfile
end
end
