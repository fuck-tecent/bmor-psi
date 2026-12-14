import Conjectures.Tfc.Tf153.Tf000Group3
import Conjectures.Tfc.Tf153.Tf039Group1
import Conjectures.Tfc.Tf153.Tf039Group3
import Conjectures.Tfc.Tf153.Tf039Group4
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf039 by epiclolia (ef69c7130), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf039.AlphaZeroCriticalSeparation
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Uniform strong-density separation for every original critical ground

F040 / TF027, original shape-proof Section 7. The actual legal fixed trial
with its paid original restoring coefficient is compared against EVERY
original full-real own-P ground. Its true first-order limit contradicts
the already-derived upper bound under an alleged strong-density ball limit.
Failure of uniform separation would select just such an actual sequence.
The final theorem has no state-convergence, radiality, compactness, energy
improvement, logarithmic-domain or ground-existence premise. The literal
L2 seminorm is obtained from the actual original density's paid L2 domain.
Fixed N>=1,p>1,q=2p; all p>2 / m=2/p<1 sectors are retained.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

/-- No actual critical original-ground sequence can approach the normalized
ball in density L2 as alpha tends to zero. This consumes the ACTUAL original
maximization, not just two moment conditions on artificial densities. -/
theorem original_critical_sequence_no_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ¬ Tendsto (fun n => massL2 (N := N)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ)) := by
  intro hlimit
  obtain ⟨t, _, ht, himprove⟩ := exists_strictly_improving_critical_trial hN hp
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hpos⟩
  have htrial : Tendsto (fun n => (criticalTrialQuotient N p t (alpha n) - 1) / alpha n)
      atTop (𝓝 (trialRestoredCriticalForm N p t)) := by
    simpa only [Function.comp_def] using
      (criticalTrialQuotient_first_order_tendsto hN hp ht).comp hright
  have hcompare (n : ℕ) : criticalTrialQuotient N p t (alpha n) ≤
      interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) := by
    have hraw := (trialRoot_normalized_comparison (hu n) ht).2.2.2.2
    change interaction (zeroParameters N p (2 * p) (alpha n))
      (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (trialRoot N p t)) ≤
        interaction (zeroParameters N p (2 * p) (alpha n))
          (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) at hraw
    rw [criticalTrial_normalized_interaction_eq hN hp (hu n).isAdmissible ht] at hraw
    exact hraw
  let epsilon : ℝ := (trialRestoredCriticalForm N p t - criticalForm (ballTrial N)) / 3
  have hepsilon : 0 < epsilon := div_pos (sub_pos.mpr himprove) (by norm_num)
  have hgap : criticalForm (ballTrial N) + 2 * epsilon < trialRestoredCriticalForm N p t := by
    dsimp only [epsilon]
    linarith
  have hlower : ∀ᶠ n in atTop,
      criticalForm (ballTrial N) + 2 * epsilon < (criticalTrialQuotient N p t (alpha n) - 1) / alpha n :=
    htrial.eventually (lt_mem_nhds hgap)
  have hupper := original_ground_critical_first_order_upper_of_ball_limit hN hp ha hu hlimit
    epsilon hepsilon
  obtain ⟨n, hnlow, hnup⟩ := (hlower.and hupper).exists
  have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right (hcompare n) 1) (hpos n).le
  linarith

/-- The uniform original-state quantifiers are derived from the forbidden
sequence. No selected branch or existence of a ground is assumed. -/
theorem original_critical_uniform_massL2_separation {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ epsilon > 0, ∃ alpha0 > 0, ∀ (alpha : ℝ) (u : Profile N),
      0 < alpha → alpha < alpha0 → IsGroundState (zeroParameters N p (2 * p) alpha) u →
        epsilon ≤ massL2 (N := N)
          (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N) := by
  classical
  by_contra hsep
  push_neg at hsep
  have hbad : ∀ n : ℕ, ∃ a : ℝ, ∃ v : Profile N,
      0 < a ∧ a < 1 / ((n : ℝ) + 1) ∧ IsGroundState (zeroParameters N p (2 * p) a) v ∧
        massL2 (N := N)
          (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) a) v) - ballTrial N) <
            1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hsep (1 / ((n : ℝ) + 1)) hn (1 / ((n : ℝ) + 1)) hn
  choose alpha u hpos hsmall hu hdist using hbad
  have hreciprocal : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto alpha atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
      hreciprocal (fun n => (hpos n).le) (fun n => (hsmall n).le)
  have hlimit : Tendsto (fun n => massL2 (N := N)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
      hreciprocal (fun n => massL2_nonneg _) (fun n => (hdist n).le)
  exact original_critical_sequence_no_ball_limit hN hp ha hu hlimit

/-- The exact library L2 seminorm, using the original critical density's
actual paid L2 membership. Projected dimensions are transported explicitly. -/
theorem original_critical_density_difference_eLpNorm_eq {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (zeroParameters N p (2 * p) alpha) u) :
    eLpNorm (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N)
      2 (lebesgue N) =
      ENNReal.ofReal (Real.sqrt (massL2 (N := N)
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N))) := by
  let rho : Profile N := absPow (N := N) p
    (normalizedProfile (zeroParameters N p (2 * p) alpha) u)
  have hraw := (ground_normalized_density_data hu (by rfl)).1
  have hrho : MemLp rho 2 (lebesgue N) := by exact Eq.mp (by rfl) hraw
  have hdiff := hrho.sub (ballTrial_memLp N 2)
  have hdiffR : MemLp (rho - ballTrial N) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hdiff
  have hnorm := MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0 : ℝ) < 2)) ENNReal.ofReal_ne_top hdiffR
  have hout : eLpNorm (rho - ballTrial N) 2 (lebesgue N) =
      ENNReal.ofReal ((massL2 (rho - ballTrial N)) ^ (2 : ℝ)⁻¹) := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_eq_abs, Real.rpow_two, massL2] using hnorm
  change eLpNorm (rho - ballTrial N) 2 (lebesgue N) =
    ENNReal.ofReal (Real.sqrt (massL2 (rho - ballTrial N)))
  rw [hout, Real.sqrt_eq_rpow]
  simp only [one_div]

/-- The original TF027 critical conclusion: some positive epsilon and
alpha threshold work for EVERY original ground at fixed N>=1,p>1,q=2p.
This is literal strong-density L2 separation, including all m<1 sectors. -/
theorem every_original_critical_ground_uniform_density_separation {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ epsilon > 0, ∃ alpha0 > 0, ∀ (alpha : ℝ) (u : Profile N),
      0 < alpha → alpha < alpha0 → IsGroundState (zeroParameters N p (2 * p) alpha) u →
        ENNReal.ofReal epsilon ≤
          eLpNorm (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) alpha) u) - ballTrial N)
            2 (lebesgue N) := by
  obtain ⟨epsilon, hepsilon, alpha0, halpha0, hsep⟩ :=
    original_critical_uniform_massL2_separation hN hp
  refine ⟨Real.sqrt epsilon, Real.sqrt_pos.mpr hepsilon, alpha0, halpha0, ?_⟩
  intro alpha u hpos hsmall hu
  rw [original_critical_density_difference_eLpNorm_eq hu]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hsep alpha u hpos hsmall hu))

end TfcTf000.AlphaZero
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileDefinitions
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The original full critical profile class and extended energy

F042 / TF029. Definitions retain the entire nonradial two-integral class,
including infinite near form and every 0 < m < 1 sector. Functions are
represented in the AE quotient, as in the original Lp domain; MemLp at m
means finite power-integral membership and asserts no Banach structure.
The old real criticalForm is used ONLY in the finite-near branch. Actual
far finiteness and agreement with the original extended functional on this
full class are distinct analytic obligations, not supplied hypotheses.
These definitions assert neither original existence nor compactness,
attainment, maximizing-limit status or any other target conclusion.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- ALL nonnegative measurable AE classes with both prescribed finite
moments; no radiality, support or finite-near condition is imposed. -/
structure DensityClass (N : ℕ) (m : ℝ) (rho : Profile N) : Prop where
  nonnegative : NonnegativeAE rho
  memLp_m : MemLp rho (ENNReal.ofReal m) (lebesgue N)
  memLp_two : MemLp rho 2 (lebesgue N)
  moment_m : localLq m rho = 1
  moment_two : massL2 rho = 1

/-- The literal nonnegative near increment integrand at alpha=0. -/
def nearIntegrand {N : ℕ} (rho : Profile N) : Profile N :=
  fun z => AlphaZero.criticalNearKernel N 0 z * AlphaZero.translationError rho z

/-- Finite near form, without adding this restriction to DensityClass. -/
def FiniteNearForm {N : ℕ} (rho : Profile N) : Prop :=
  Integrable (nearIntegrand rho) (lebesgue N)

/-- Literal minus infinity for infinite near form. On DensityClass the far
integral must still be proved finite before identifying the finite branch. -/
def extendedEnergy {N : ℕ} (rho : Profile N) : WithBot ℝ := by
  classical
  exact if FiniteNearForm rho then (AlphaZero.criticalForm rho : WithBot ℝ) else ⊥

/-- The entire nonradial variational supremum, including bottom energies. -/
def variationalSupremum (N : ℕ) (m : ℝ) : WithBot ℝ :=
  sSup {j : WithBot ℝ | ∃ rho : Profile N, DensityClass N m rho ∧ extendedEnergy rho = j}

/-- A centered radial decreasing AE representative, with no origin bound,
continuity, support or Euler equation condition. -/
def CenteredRadial {N : ℕ} (rho : Profile N) : Prop :=
  ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ U r) ∧
    rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U

/-- Global maximization compares with EVERY nonradial DensityClass member.
Existence of such a member is a theorem target, never a premise of the final
compactness/attainment statement. -/
def IsGlobalMaximizer (N : ℕ) (m : ℝ) (rho : Profile N) : Prop :=
  DensityClass N m rho ∧ FiniteNearForm rho ∧
    ∀ f : Profile N, DensityClass N m f → extendedEnergy f ≤ extendedEnergy rho

/-- The actual nonnegative root, insensitive to null representative changes. -/
def densityRoot {N : ℕ} (p : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) (1 / p) rho

/-- Center the actual original by its paid canonical Schwarz AE class,
then apply the source's literal two-moment endpoint gauge. -/
def centeredNormalizedRoot (N : ℕ) (p alpha : ℝ) (u : Profile N) : Profile N :=
  AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha)
    (OriginalRearrangement.schwarzRearrangement (N := N) u)

def centeredNormalizedDensity (N : ℕ) (p alpha : ℝ) (u : Profile N) : Profile N :=
  absPow (N := N) p (centeredNormalizedRoot N p alpha u)

/-- Only the definitional finite branch; this does not prove near finiteness. -/
theorem extendedEnergy_eq_coe {N : ℕ} {rho : Profile N} (h : FiniteNearForm rho) :
    extendedEnergy rho = (AlphaZero.criticalForm rho : WithBot ℝ) := by
  classical
  simp only [extendedEnergy, if_pos h]

theorem extendedEnergy_eq_bot {N : ℕ} {rho : Profile N} (h : ¬ FiniteNearForm rho) :
    extendedEnergy rho = ⊥ := by
  classical
  simp only [extendedEnergy, if_neg h]

end TfcTf000.CriticalProfile
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileGroundNormalization
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every original ground supplies the literal centered two-moment density

F042 / TF029, Sections 1 and 3. The source gauge is unchanged. The existing
all-original-state rearrangement theorem is consumed at its actual scope,
then scalar positivity and the literal dilation formula produce a centered
radial nonincreasing density. No near-origin bound, support radius, branch
choice, continuity or equation condition is added to that radial witness.
This module does not assert original existence or subsequential compactness.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact critical density class follows from actual normalized root
moments for every nonzero real original-domain root. -/
theorem normalized_critical_density_class {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u)
    (hq : params.q = 2 * params.p) :
    DensityClass params.N (2 / params.p) (absPow params.p (AlphaZero.normalizedProfile params u)) := by
  have hw := AlphaZero.normalizedProfile_admissible hparams hu hnz
  have he : params.p * (2 / params.p) = 2 := by field_simp [hparams.p_pos.ne']
  have hr : 0 < 2 / params.p := div_pos two_pos hparams.p_pos
  refine ⟨Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _),
    hw.density_memLp hparams hr (by rw [he]) (by rw [he]; exact hparams.q_gt_two.le),
    AlphaZero.density_memLp_two hparams hw hq.ge, ?_, ?_⟩
  · rw [AlphaZero.density_m_moment hparams.p_pos, AlphaZero.normalizedProfile_massL2 hparams hu hnz]
  · rw [AlphaZero.density_massL2, ← hq, AlphaZero.normalizedProfile_localLq hparams hu hnz]

/-- Original canonical rearrangement plus the actual positive gauge yields
an AE centered radial witness; the null origin gets the harmless value zero. -/
theorem normalized_rearranged_density_centered {params : Parameters}
    (hparams : params.IsAdmissible) {u v : Profile params.N}
    (hv : AdmissibleFunction params v) (hvz : NonzeroAE v)
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement u v) :
    CenteredRadial (absPow params.p (AlphaZero.normalizedProfile params v)) := by
  classical
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hparams.1⟩⟩
  obtain ⟨f, hf, hfnn, hvf⟩ := hrepr.target_radial
  let c := AlphaZero.normalizingAmplitude params v
  let ell := AlphaZero.normalizingRadius params v
  have hc : 0 < c := AlphaZero.normalizingAmplitude_pos hparams hv hvz
  have hell : 0 < ell := AlphaZero.normalizingRadius_pos hparams hv hvz
  let U : ℝ → ℝ := fun r => c ^ params.p * f (ell * r) ^ params.p
  have hUnn (r : ℝ) (hr : 0 < r) : 0 ≤ U r :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hfnn _ (mul_pos hell hr)) _)
  have hU : AntitoneOn U (Ioi 0) := by
    intro a ha b hb hab
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le params.p)
    exact Real.rpow_le_rpow (hfnn _ (mul_pos hell hb))
      (hf (mul_pos hell ha) (mul_pos hell hb) (mul_le_mul_of_nonneg_left hab hell.le)) hparams.p_pos.le
  have hpoint (x : Space params.N) (hx : x ≠ 0) :
      absPow params.p (AlphaZero.normalizedProfile params v) x = U ‖x‖ := by
    rw [absPow, AlphaZero.normalizedProfile_apply]
    change |c * v (ell • x)| ^ params.p = U ‖x‖
    rw [hvf (ell • x) (smul_ne_zero hell.ne' hx), norm_smul, Real.norm_eq_abs, abs_of_pos hell]
    have hfx : 0 ≤ f (ell * ‖x‖) := hfnn _ (mul_pos hell (norm_pos_iff.mpr hx))
    rw [abs_of_nonneg (mul_nonneg hc.le hfx), Real.mul_rpow hc.le hfx]
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ (0 : Space params.N) := by
    simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨U, hU, hUnn, ?_⟩
  filter_upwards [hne] with x hx
  simpa only [OriginalRearrangement.radialRepresentative, if_neg hx] using hpoint x hx

/-- BOTH original unit-density integrals are paid for EVERY ground choice. -/
theorem every_original_centered_density_class {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    DensityClass N (2 / p) (centeredNormalizedDensity N p alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hclass := normalized_critical_density_class hv.isAdmissible
    hv.isPohozaevCompetitor.1 hv.isPohozaevCompetitor.2.1 rfl
  exact Eq.mp (by rfl) hclass

/-- Every actual original ground is centered by the paid canonical AE class,
not by a barycenter or a chosen radial ground branch. -/
theorem every_original_centered_density_radial {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    CenteredRadial (centeredNormalizedDensity N p alpha u) := by
  have hrepr := OriginalRearrangement.original_ground_rearrangement hu
  have hrad := normalized_rearranged_density_centered hrepr.1.isAdmissible
    hrepr.1.isPohozaevCompetitor.1 hrepr.1.isPohozaevCompetitor.2.1 hrepr.2.1
  exact Eq.mp (by rfl) hrad

end TfcTf000.CriticalProfile
end
end

-- Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual two-moment radial envelopes and null exceptional radii

F042 / TF029, original (1.3) and Section 3. The pointwise positive-radius
bounds are obtained from the literal ball volume and the actual power
integrals. No pointwise bound at the origin is imposed. A countable set
of radii pulls back to a null set of Euclidean spheres for EVERY N >= 1.
These are the missing inputs to the already staged real-radius Helly
selection; extraction and strong convergence are separate consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The actual Euclidean ball volume, with the original unit-ball constant. -/
theorem ball_real_eq {N : ℕ} {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) =
      R ^ N * AlphaZero.unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), AlphaZero.unitVolume]
    using congrArg ENNReal.toReal h

/-- Formula (1.3), written using the literal positive finite ball volume. -/
def radialEnvelope (N : ℕ) (r R : ℝ) : ℝ :=
  (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

theorem ball_real_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  rw [ball_real_eq hR]
  exact mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)

/-- Monotonicity pays a lower bound on the ACTUAL power integral on B_R.
Null representatives and the exceptional origin are handled explicitly. -/
theorem radial_power_integral_bound {N : ℕ} {r R : ℝ} {rho : Profile N}
    {U : ℝ → ℝ} (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) ≤ localLq r rho := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hp : Integrable (absPow r rho) (lebesgue N) := by
    change Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : Space N => U R ^ r)
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    integrableOn_const measure_ball_lt_top.ne
  have hi := hc.integrable_indicator measurableSet_ball
  have hpoint : (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) ≤ᵐ[lebesgue N]
      absPow r rho := by
    filter_upwards [hne, hrepr] with x hxne hxrep
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · rw [indicator_of_mem hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [absPow, hxrep, OriginalRearrangement.radialRepresentative, if_neg hxne,
        abs_of_nonneg (hnonneg _ hxpos)]
      exact Real.rpow_le_rpow (hnonneg _ hR) (hanti hxpos hR hxR.le) hr.le
    · rw [indicator_of_notMem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
  calc
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) =
        ∫ x, (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) x ∂lebesgue N := by
      rw [integral_indicator_const (U R ^ r) measurableSet_ball, smul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∫ x, absPow r rho x ∂lebesgue N := integral_mono_ae hi hp hpoint
    _ = localLq r rho := rfl

/-- Finite power integral at most one gives the literal original envelope. -/
theorem radial_le_envelope {N : ℕ} {r R : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N)) (hmoment : localLq r rho ≤ 1)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ≤ radialEnvelope N r R := by
  have hvol := ball_real_pos (N := N) hR
  have hpower : U R ^ r ≤ 1 / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).2 ((radial_power_integral_bound hN hr hR hmem hanti hnonneg hrepr).trans hmoment)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnonneg R hR) r) hpower
    (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (hnonneg R hR) hr.ne',
    ball_real_eq hR, radialEnvelope] using hroot

/-- BOTH bounds in (1.3), retaining the whole 0 < m < 2 range. -/
theorem DensityClass.radial_envelopes {N : ℕ} {m : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hrho : DensityClass N m rho) (hN : 1 ≤ N) (hm : 0 < m)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N m R ∧ U R ≤ radialEnvelope N 2 R := by
  intro R hR
  constructor
  · exact radial_le_envelope hN hm hR hrho.memLp_m hrho.moment_m.le hanti hnonneg hrepr
  · apply radial_le_envelope hN (by norm_num) hR
      (show MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) by simpa using hrho.memLp_two)
      _ hanti hnonneg hrepr
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.moment_two.le

/-- Every original state supplies the same source envelope, without selecting
one favorable state or assuming finite-alpha existence. -/
theorem every_original_ground_radial_envelopes {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hp : 1 < p) (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ R : ℝ, 0 < R → 0 ≤ U R) ∧
      centeredNormalizedDensity N p alpha u =ᵐ[lebesgue N]
        OriginalRearrangement.radialRepresentative (N := N) U ∧
      ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N (2 / p) R ∧ U R ≤ radialEnvelope N 2 R := by
  obtain ⟨U, hanti, hnonneg, hrepr⟩ := every_original_centered_density_radial hu
  have hclass := every_original_centered_density_class hu
  refine ⟨U, hanti, hnonneg, hrepr, ?_⟩
  exact hclass.radial_envelopes hu.isAdmissible.1 (div_pos two_pos (lt_trans zero_lt_one hp))
    hanti hnonneg hrepr

/-- A countable exceptional set of radial discontinuities is genuinely null
in the original spatial Lebesgue measure, including N = 1. -/
theorem countable_radii_null {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    lebesgue N ((fun x : Space N => ‖x‖) ⁻¹' E) = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hset : ((fun x : Space N => ‖x‖) ⁻¹' E) =
      ⋃ r ∈ E, Metric.sphere (0 : Space N) r := by
    ext x
    simp only [mem_preimage, mem_iUnion, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      exact ⟨‖x‖, hx, rfl⟩
    · rintro ⟨r, hr, hx⟩
      rw [hx]
      exact hr
  rw [hset]
  exact (measure_biUnion_null_iff hE).2 (fun r _ => Measure.addHaar_sphere (lebesgue N) 0 r)

theorem ae_norm_not_mem_countable {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    ∀ᵐ x ∂lebesgue N, ‖x‖ ∉ E :=
  measure_eq_zero_iff_ae_notMem.mp (countable_radii_null hN hE)

end TfcTf000.CriticalProfile
end
end

end TF153Prior
