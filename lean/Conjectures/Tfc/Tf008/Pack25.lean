import Conjectures.Tfc.Tf000.OriginalRearrangement
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic
import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Conjectures.Tfc.Tf008.Pack14
import Conjectures.Tfc.Tf008.Pack24

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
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
end S01

section S02
/-!
# One parameter-only admissible neighborhood and a fixed weaker weight

F043 / TF008, weighted-map Section 1. Strict original N,p,q assumptions
produce the neighborhood; alpha admissibility and the shared sigma are
conclusions. The accepted Newton exponent bounds are reused. No selected
ground state or source asymptotic enters the choices. This file does not
claim the additional strict-loss Young/finite-bootstrap choices are paid.
-/

open Filter Set
open scoped Topology

namespace TfcTf000.NearNewtonParameters

open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonSubcriticalTailInputs

/-- The original parameter tuple changes only alpha. -/
def nearParameters (N : ℕ) (p q alpha : ℝ) : Parameters :=
  { N := N, alpha := alpha, p := p, q := q }

theorem newton_admissible {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    (nearParameters N p q 2).IsAdmissible := by
  change 1 ≤ N ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) < (N : ℝ) ∧
    ((N : ℝ) + 2) / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have heq : ((N : ℝ) + 2) / (N : ℝ) = 1 + 2 / (N : ℝ) := by
    field_simp [hN0.ne'] <;> ring
  exact ⟨by omega, by norm_num, by change (2 : ℝ) < (N : ℝ); linarith,
    by simpa only [nearParameters, heq] using hpLower,
    by simpa only [nearParameters] using hq⟩

/-- All strict original inequalities hold on an actual two-sided open
neighborhood, without an alpha-admissibility premise. -/
theorem eventually_admissible_near_two {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∀ᶠ alpha : ℝ in 𝓝 2, (nearParameters N p q alpha).IsAdmissible := by
  have hp := newton_admissible hN hpLower hq
  have hden : (N : ℝ) + 2 ≠ 0 := hp.N_add_alpha_pos.ne'
  have hlo : ContinuousAt (fun alpha : ℝ => ((N : ℝ) + alpha) / (N : ℝ)) 2 := by
    fun_prop
  have hhi : ContinuousAt (fun alpha : ℝ =>
      2 * (N : ℝ) * p / ((N : ℝ) + alpha)) 2 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hden
  have hlow : ∀ᶠ alpha : ℝ in 𝓝 2, ((N : ℝ) + alpha) / (N : ℝ) < p :=
    hlo.tendsto.eventually (gt_mem_nhds hp.2.2.2.1)
  have hhigh : ∀ᶠ alpha : ℝ in 𝓝 2,
      2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q :=
    hhi.tendsto.eventually (gt_mem_nhds hq)
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 2 by norm_num),
    gt_mem_nhds (show (2 : ℝ) < (N : ℝ) from hp.2.2.1), hlow, hhigh] with alpha ha0 haN hpalpha hqalpha
  exact ⟨hp.1, ha0, haN, hpalpha, hqalpha⟩

/-- Uniformity is before alpha and before any original ground-state choice. -/
theorem exists_admissible_window {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ alpha : ℝ, |alpha - 2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible := by
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible} ∈ 𝓝 2 :=
    eventually_admissible_near_two hN hpLower hq
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, hepsilon, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

/-- The one fixed sigma needed simultaneously by the weighted Riesz map
and the actual weaker Newton-kernel consumer exists from the original source
sector. The physical exponent m is deliberately not used as the map weight. -/
theorem exists_fixed_weight_window {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon sigma : ℝ, 0 < epsilon ∧ 0 < sigma ∧ sigma < (N : ℝ) - 2 ∧
      (N : ℝ) < sigma + ((N : ℝ) - 2) * (sourceDensityExponent (nearParameters N p q 2) - 1) ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma ∧
        sigma < (N : ℝ) - alpha := by
  have hp := newton_admissible hN hpLower hq
  obtain ⟨hk, hkm⟩ := sourceDensityExponent_subcritical_bounds hp hN rfl hpUpper
  have hk0 : 0 < sourceDensityExponent (nearParameters N p q 2) := zero_lt_one.trans hk
  have hbetween : ((N : ℝ) + 2) / sourceDensityExponent (nearParameters N p q 2) < (N : ℝ) - 2 :=
    (div_lt_iff₀ hk0).mpr hkm
  obtain ⟨sigma, hslo, hshi⟩ := exists_between hbetween
  have hs0 : 0 < sigma :=
    (div_pos hp.N_add_alpha_pos hk0).trans hslo
  have hsk : (N : ℝ) + 2 < sourceDensityExponent (nearParameters N p q 2) * sigma := by
    have h := (div_lt_iff₀ hk0).mp hslo
    nlinarith
  have hgamma : (N : ℝ) < sigma + ((N : ℝ) - 2) *
      (sourceDensityExponent (nearParameters N p q 2) - 1) := by
    have hprod : 0 < ((N : ℝ) - 2 - sigma) *
        (sourceDensityExponent (nearParameters N p q 2) - 1) :=
      mul_pos (sub_pos.mpr hshi) (sub_pos.mpr hk)
    nlinarith
  have hleft : ∀ᶠ alpha : ℝ in 𝓝 2,
      (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma :=
    (continuousAt_const.add continuousAt_id).tendsto.eventually (gt_mem_nhds hsk)
  have hright : ∀ᶠ alpha : ℝ in 𝓝 2, sigma < (N : ℝ) - alpha :=
    (continuousAt_const.sub continuousAt_id).tendsto.eventually (lt_mem_nhds hshi)
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible ∧
      (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma ∧
      sigma < (N : ℝ) - alpha} ∈ 𝓝 2 := by
    filter_upwards [eventually_admissible_near_two hN hpLower hq, hleft, hright] with alpha ha hl hr
    exact ⟨ha, hl, hr⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, sigma, hepsilon, hs0, hshi, hgamma, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

end TfcTf000.NearNewtonParameters
end S02

section S03
/-!
# Return from the compact Newton IVP to the original functions

F027 / G4b. Same actual support radius gives equal ray potentials by the
proved IVP argument. The literal Newton formula gives full-space potential
equality; the frozen original branch representatives give equality of the
original ground functions almost everywhere. No assigned witness value at
zero or at its support radius is used.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompactIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonCompactIVP TfcTf000.OriginalPositiveInverse

private theorem solution_potential_eq_ray {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) :
    potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu hp hN ha w hx, rayPotential,
      solution_potential_eq_newton hu hp hN ha w hline,
      norm_positive_smul_sphere theta hn]

/-- The unchanged full-space Gamma potentials are equal, not just their
values along the chosen rays. -/
theorem ground_potential_eq_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) :
    potential params u1 = potential params u2 := by
  funext x
  calc
    potential params u1 x = rayPotential params u1 theta1 ‖x‖ :=
      solution_potential_eq_ray hu1.isSolution hu1.isAdmissible hN ha w1 theta1 x
    _ = rayPotential params u2 theta2 ‖x‖ :=
      ground_rayPotential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
        (norm_nonneg x)
    _ = potential params u2 x :=
      (solution_potential_eq_ray hu2.isSolution hu2.isAdmissible hN ha w2 theta2 x).symm

/-- G4b's original compact-profile conclusion. The same actual radius
determines one original ground function almost everywhere in both compact
p sectors, by the original proved branch selection. -/
theorem ground_eq_ae_of_supportRadius_eq {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hR : w1.supportRadius = w2.supportRadius) : u1 =ᵐ[lebesgue params.N] u2 := by
  have hV := ground_potential_eq_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR
  rcases eq_or_lt_of_le hp2 with hp | hp
  · have h1 := (ground_canonical_p_eq_two w1 hu1 hp.symm).1
    have h2 := (ground_canonical_p_eq_two w2 hu2 hp.symm).1
    have hrep : quadraticGroundRepresentative (params := params) w1 =
        quadraticGroundRepresentative (params := params) w2 := by
      simp only [quadraticGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · have h1 := (ground_canonical_p_gt_two w1 hu1 hp).1
    have h2 := (ground_canonical_p_gt_two w2 hu2 hp).1
    have hrep : jumpGroundRepresentative (params := params) w1 =
        jumpGroundRepresentative (params := params) w2 := by
      simp only [jumpGroundRepresentative, hR, hV]
    rw [hrep] at h1
    exact h1.trans h2.symm

/-- Distinct compact original ground functions therefore have different
actual support radii. This is the exact G4b exclusion used later in G5. -/
theorem ground_supportRadius_ne_of_distinct {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : w1.supportRadius ≠ w2.supportRadius := by
  intro hR
  exact hne (ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hR)

end TfcTf000.NewtonCompactIdentity
end S03

section S04
/-!
# Actual compact J/Y positivity and the one-sided free boundary

F027 / the compact part of G3. The actual Phi sign makes the actual radial
J positive from its physical center. The actual mass quotient gives Y>0.
At p=2, the literal linear ratio pays the degenerate F(beta)=0 endpoint;
at p>2, the actual interior reaction stays positive at its jump endpoint.
No J/Y positivity, boundary continuity or prescribed endpoint is assumed.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonCompactPohozaev

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonPrimitive TfcTf000.NewtonSourceSigns TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev

/-- The actual quadratic K is linear above its source level, derived from
the genuine amplitude primitive and right inverse, including all q>2. -/
theorem sourceRatio_eq_quadratic {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p = 2) {t : ℝ} (ht : 1 < t) :
    sourceRatio params t = (params.q - 2) / params.q * (t - 1) := by
  have hn : ¬ params.p < 2 := by rw [hp2]; exact lt_irrefl 2
  have hlevel : sourceLevel params = 1 := by
    simp only [sourceLevel, if_neg hn, compactLevel, if_pos hp2]
  have hs := sourceAmplitude_branch_properties hp (show sourceLevel params < t by rwa [hlevel])
  have hpow : (sourceAmplitude params t) ^ (params.q - 2) = t - 1 := by
    have h := hs.2.1
    rw [boundaryNonlinearity, hp2, sub_self, Real.rpow_zero] at h
    linarith
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  rw [sourceRatio, sourcePrimitive, sourceReaction_eq_amplitude_power, hp2, Real.rpow_ofNat]
  simp only [amplitudePrimitive, sub_self, zero_div, zero_mul, zero_add]
  rw [hqpow, hpow]
  field_simp [hs.1.ne', pow_ne_zero 2 hs.1.ne', hp.q_pos.ne'] <;> ring

/-- The literal K is continuous from the compact interior, including beta.
No exterior zero-extension of the p>2 reaction is used. -/
theorem sourceRatio_continuousOn_compact {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : 2 ≤ params.p) : ContinuousOn (sourceRatio params) (Ici (sourceLevel params)) := by
  by_cases heq : params.p = 2
  · have hlevel : sourceLevel params = 1 := by
      simp only [sourceLevel, if_neg (not_lt_of_ge hp2), compactLevel, if_pos heq]
    have hc : Continuous (fun t : ℝ => (params.q - 2) / params.q * (t - 1)) := by fun_prop
    apply hc.continuousOn.congr
    intro t ht
    rcases lt_or_eq_of_le (mem_Ici.mp ht) with hlt | heqt
    · exact sourceRatio_eq_quadratic hp heq (by rwa [hlevel] at hlt)
    · rw [← heqt, sourceRatio_at_sourceLevel hp, hlevel]
      ring
  · have hgt : 2 < params.p := lt_of_le_of_ne hp2 (Ne.symm heq)
    have hAmp : sourceAmplitude params (sourceLevel params) = jumpValue params.p params.q := by
      rw [sourceLevel, if_neg (not_lt_of_ge hp2), compactLevel, if_neg heq,
        sourceAmplitude, if_neg (not_lt_of_ge hp2), if_neg heq,
        (jump_branch_at_boundary hgt hp.q_gt_p).1]
    have hFbeta : 0 < sourceReaction params (sourceLevel params) := by
      rw [sourceReaction_eq_amplitude_power, hAmp]
      exact Real.rpow_pos_of_pos (TfcTf000.Endpoint.jumpValue_pos hgt hp.q_gt_p) _
    exact (sourcePrimitive_continuousOn hp).div (sourceReaction_continuousOn hp) (fun t ht => by
      rcases lt_or_eq_of_le (mem_Ici.mp ht) with hlt | heqt
      · exact (sourceReaction_pos hp hlt).ne'
      · rw [← heqt]
        exact hFbeta.ne')

/-- The actual radial J is continuous at the physical center. Actual
second-ray differentiability and actual scalar smoothness pay the input. -/
theorem ground_radialJ_continuousAt_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ContinuousAt (actualRadialJ params u theta) 0 := by
  have hn1 : 0 ≤ (params.N : ℝ) - 1 := by
    have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
    linarith
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hV : ContinuousAt (rayPotential params u theta) 0 :=
    ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hH : ContinuousAt (sourcePrimitive params) (rayPotential params u theta 0) := by
    simpa only [rayPotential, zero_smul] using (sourcePrimitive_hasDerivAt hu.isAdmissible hA).continuousAt
  have hK : ContinuousAt (sourceRatio params) (rayPotential params u theta 0) := by
    simpa only [rayPotential, zero_smul] using (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt
  have hw : ContinuousAt (radialSpeed params u theta) 0 :=
    (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt.neg
  have hn : ContinuousAt (fun r : ℝ => r ^ (params.N : ℝ)) 0 :=
    continuousAt_id.rpow_const (Or.inr hu.isAdmissible.N_pos_real.le)
  have hn' : ContinuousAt (fun r : ℝ => r ^ ((params.N : ℝ) - 1)) 0 :=
    continuousAt_id.rpow_const (Or.inr hn1)
  exact (hn.mul (((hw.pow 2).div_const 2).add (hH.comp hV))).sub
    (((hn'.const_mul (params.N : ℝ)).mul hw).mul (hK.comp hV))

/-- Actual compact radial J strictly increases throughout the physical
half-open support interval; its derivative sign is the proved actual Phi. -/
theorem ground_radialJ_compact_strictMonoOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    StrictMonoOn (actualRadialJ params u theta) (Ico (0 : ℝ) w.supportRadius) := by
  have hc : ContinuousOn (actualRadialJ params u theta) (Ico (0 : ℝ) w.supportRadius) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      exact (ground_radialJ_continuousAt_center hu hN ha w theta).continuousWithinAt
    · have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
      exact (ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inr hr.2)).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ico (0 : ℝ) w.supportRadius) hc
  intro r hr
  have hri : 0 < r ∧ r < w.supportRadius := by simpa only [interior_Ico, mem_Ioo] using hr
  rw [(ground_radialJ_hasDerivAt hu hN ha w theta hri.1 (Or.inr hri.2)).deriv]
  have hw : 0 < radialSpeed params u theta r :=
    neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta hri.1)
  exact mul_pos (mul_pos (mul_pos hu.isAdmissible.N_pos_real (Real.rpow_pos_of_pos hri.1 _))
    (pow_pos hw 2)) (sourcePhi_compact_pos hu.isAdmissible ha hp2
      (ground_potential_above_sourceLevel hu hN ha w theta hri.1 (Or.inr hri.2)))

/-- Actual compact J is positive at each positive interior radius. -/
theorem ground_radialJ_compact_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    0 < actualRadialJ params u theta r := by
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have h := (ground_radialJ_compact_strictMonoOn hu hN ha w hp2 theta)
    (show (0 : ℝ) ∈ Ico (0 : ℝ) w.supportRadius from ⟨le_rfl, hR⟩)
    (show r ∈ Ico (0 : ℝ) w.supportRadius from ⟨hr.le, hrR⟩) hr
  simpa only [ground_radialJ_center hu hN theta] using h

/-- The actual integrated mass quotient pays Y positivity in both compact
regimes, including all q>2 at the p=2 non-Lipschitz endpoint. -/
theorem ground_inverseY_compact_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have ht0 : 0 < t := by rw [he] at ht; exact (ground_compact_level_pos hu w hp2 theta).trans ht
  have hr := ground_inverseRadius_pos hu w theta ht0 htA
  have hrR := ground_inverseRadius_lt_support hu hN ha w hp2 theta (by rwa [he] at ht) htA
  rw [← ground_inverseJ_div_mass hu hN ha w theta ht htA]
  exact div_pos (ground_radialJ_compact_pos hu hN ha w hp2 theta hr hrR)
    (ground_inverseMass_pos hu hN ha w theta ht0 htA)

/-- The ACTUAL one-sided Y boundary limit is the fixed source value G3.3.
In particular the p=2 vanishing F endpoint is paid by the literal K above. -/
theorem ground_inverseY_tendsto_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    Tendsto (actualInverseY params u theta) (𝓝[>] sourceLevel params)
      (𝓝 (((params.N : ℝ) - 2) * sourceLevel params / 2)) := by
  have he : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hbeta : 0 < sourceLevel params := by
    rw [he]; exact ground_compact_level_pos hu w hp2 theta
  have hA : sourceLevel params < potential params u 0 := ground_center_above_sourceLevel hu hN ha w theta
  have hR := (ground_compact_boundary hu w hp2 theta).1
  have hr : Tendsto (inverseRadius params u theta) (𝓝[>] sourceLevel params)
      (𝓝 (inverseRadius params u theta (sourceLevel params))) :=
    (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta hbeta hA).hasDerivAt.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hc : ContinuousAt (fun r : ℝ => -deriv (rayPotential params u theta) r)
      (inverseRadius params u theta (sourceLevel params)) := by
    rw [he, ground_inverseRadius_compact_boundary hu hN ha w hp2 theta]
    exact (solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hR).neg
  have hw : Tendsto (inverseSpeed params u theta) (𝓝[>] sourceLevel params)
      (𝓝 (inverseSpeed params u theta (sourceLevel params))) := hc.tendsto.comp hr
  have hH : Tendsto (sourcePrimitive params) (𝓝[>] sourceLevel params)
      (𝓝 (sourcePrimitive params (sourceLevel params))) :=
    ((sourcePrimitive_continuousOn hu.isAdmissible) _ self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hK : Tendsto (sourceRatio params) (𝓝[>] sourceLevel params)
      (𝓝 (sourceRatio params (sourceLevel params))) :=
    ((sourceRatio_continuousOn_compact hu.isAdmissible hp2) _ self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h := (((hr.mul hw).div_const 2).add ((hr.mul hH).div hw
    (ground_inverseSpeed_pos hu hN ha w theta hbeta hA).ne')).sub
      (hK.const_mul (params.N : ℝ))
  change Tendsto (actualInverseY params u theta) (𝓝[>] sourceLevel params)
    (𝓝 (actualInverseY params u theta (sourceLevel params))) at h
  rwa [ground_inverseY_compact_boundary hu hN ha w hp2 theta] at h

end TfcTf000.NewtonCompactPohozaev
end S04

section S05
/-!
# Actual inverse-radius and Pohozaev differences in G5

F027 / G5.1--G5.3. Every differential input comes from the literal original
Gamma potential and its proved inverse equation. The conditional critical
point statements concern actual radius differences, not a prescribed ODE
solution. No positivity, crossing configuration, or uniqueness is assumed.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonComparisonEquations

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonPohozaev TfcTf000.NewtonLevelPohozaev

def radiusDifference (params : Parameters) (u1 u2 : Profile params.N)
    (theta1 theta2 : UnitSphere params.N) (t : ℝ) : ℝ :=
  inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t

def pohozaevDifference (params : Parameters) (u1 u2 : Profile params.N)
    (theta1 theta2 : UnitSphere params.N) (t : ℝ) : ℝ :=
  actualInverseY params u1 theta1 t - actualInverseY params u2 theta2 t

private theorem ground_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) {t : ℝ} (ht : sourceLevel params < t) : 0 < t := by
  by_cases hp2 : params.p < 2
  · simpa only [sourceLevel, if_pos hp2] using ht
  · have hbeta := ground_compact_level_pos hu w (le_of_not_gt hp2) theta
    exact hbeta.trans (by simpa only [sourceLevel, if_neg hp2] using ht)

/-- The actual d'= -1/w1 + 1/w2 identity, on the common interior. -/
theorem ground_radiusDifference_hasDerivAt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    HasDerivAt (radiusDifference params u1 u2 theta1 theta2)
      (-1 / inverseSpeed params u1 theta1 t - (-1 / inverseSpeed params u2 theta2 t)) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  exact (ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).sub
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2)

/-- The literal derivative is also the difference of the actual inverse derivatives. -/
theorem ground_radiusDifference_deriv_eq_sub {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t =
      deriv (inverseRadius params u1 theta1) t - deriv (inverseRadius params u2 theta2) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  rw [(ground_radiusDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).deriv,
    (ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv,
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 ht2).deriv]

/-- Positive actual speeds factor d' without adding a sign premise. -/
theorem ground_radiusDifference_deriv_eq_ratio {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t =
      (inverseSpeed params u1 theta1 t - inverseSpeed params u2 theta2 t) /
        (inverseSpeed params u1 theta1 t * inverseSpeed params u2 theta2 t) := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  rw [(ground_radiusDifference_hasDerivAt hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2).deriv]
  field_simp [hw1.ne', hw2.ne'] <;> ring

/-- G5's speed ordering follows from the genuine d' equation. -/
theorem ground_radiusDifference_deriv_neg_iff {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 ↔
      inverseSpeed params u1 theta1 t < inverseSpeed params u2 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  rw [ground_radiusDifference_deriv_eq_ratio hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2,
    div_lt_iff₀ (mul_pos hw1 hw2), zero_mul, sub_neg]

/-- At an actual critical point the original speeds coincide. -/
theorem ground_inverseSpeed_eq_at_radiusDifference_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    inverseSpeed params u1 theta1 t = inverseSpeed params u2 theta2 t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hw2 := ground_inverseSpeed_pos hu2 hN ha w2 theta2 ht0 ht2
  have hzero := (ground_radiusDifference_deriv_eq_ratio hu1 hu2 hN ha w1 w2 theta1 theta2
    ht ht1 ht2).symm.trans hc
  have hnum := (div_eq_iff (mul_ne_zero hw1.ne' hw2.ne')).mp hzero
  exact sub_eq_zero.mp (by simpa only [zero_mul] using hnum)

/-- Actual G5.1, proved by subtracting the two original inverse second equations. -/
theorem ground_radiusDifference_hasDerivAt_deriv_at_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    HasDerivAt (deriv (radiusDifference params u1 u2 theta1 theta2))
      (((params.N : ℝ) - 1) *
        (1 / inverseRadius params u1 theta1 t - 1 / inverseRadius params u2 theta2 t) *
        (deriv (inverseRadius params u1 theta1) t) ^ 2) t := by
  have hsame : deriv (inverseRadius params u1 theta1) t =
      deriv (inverseRadius params u2 theta2) t := by
    have h := ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2 ht ht1 ht2
    rw [hc] at h
    exact sub_eq_zero.mp h.symm
  have h : HasDerivAt (fun s : ℝ => deriv (inverseRadius params u1 theta1) s -
      deriv (inverseRadius params u2 theta2) s)
      (((params.N : ℝ) - 1) *
        (1 / inverseRadius params u1 theta1 t - 1 / inverseRadius params u2 theta2 t) *
        (deriv (inverseRadius params u1 theta1) t) ^ 2) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht ht1).sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht ht2)).congr_deriv
    rw [← hsame]
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds ht1, Iio_mem_nhds ht2] with s hs hs1 hs2
  exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2
    (mem_Ioi.mp hs) (mem_Iio.mp hs1) (mem_Iio.mp hs2)

/-- Every actual negative critical radius difference has positive second derivative. -/
theorem ground_radiusDifference_second_deriv_pos_at_negative_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : radiusDifference params u1 u2 theta1 theta2 t < 0) :
    0 < deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hr1 := ground_inverseRadius_pos hu1 w1 theta1 ht0 ht1
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hz : deriv (inverseRadius params u1 theta1) t < 0 := by
    rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) hw1
  have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
  have hlt : inverseRadius params u1 theta1 t < inverseRadius params u2 theta2 t := sub_neg.mp hd
  rw [(ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc).deriv]
  exact mul_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr (one_div_lt_one_div_of_lt hr1 hlt)))
    (sq_pos_of_ne_zero hz.ne)

/-- Every actual positive critical radius difference has negative second derivative. -/
theorem ground_radiusDifference_second_deriv_neg_at_positive_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0)
    (hd : 0 < radiusDifference params u1 u2 theta1 theta2 t) :
    deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) t < 0 := by
  have ht0 := ground_level_pos hu1 w1 theta1 ht
  have hr2 := ground_inverseRadius_pos hu2 w2 theta2 ht0 ht2
  have hw1 := ground_inverseSpeed_pos hu1 hN ha w1 theta1 ht0 ht1
  have hz : deriv (inverseRadius params u1 theta1) t < 0 := by
    rw [(ground_inverseRadius_hasDerivAt hu1 hN ha w1 theta1 ht0 ht1).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) hw1
  have hn : (1 : ℝ) < params.N := by exact_mod_cast (by omega : 1 < params.N)
  have hlt : inverseRadius params u2 theta2 t < inverseRadius params u1 theta1 t := sub_pos.mp hd
  rw [(ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc).deriv]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr (one_div_lt_one_div_of_lt hr2 hlt)))
    (sq_pos_of_ne_zero hz.ne)

/-- Actual G5.2 retains and cancels exactly the shared K term. -/
theorem ground_pohozaevDifference_eq_at_critical {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0)
    (hc : deriv (radiusDifference params u1 u2 theta1 theta2) t = 0) :
    pohozaevDifference params u1 u2 theta1 theta2 t =
      radiusDifference params u1 u2 theta1 theta2 t *
        (inverseSpeed params u1 theta1 t / 2 + sourcePrimitive params t / inverseSpeed params u1 theta1 t) := by
  have hsame := ground_inverseSpeed_eq_at_radiusDifference_critical hu1 hu2 hN ha w1 w2
    theta1 theta2 ht ht1 ht2 hc
  simp only [pohozaevDifference, actualInverseY, levelY, radiusDifference, ← hsame]
  ring

/-- Actual G5.3 consumes both proved original Y equations without introducing
an independent difference equation or dropping the common Phi term. -/
theorem ground_pohozaevDifference_hasDerivAt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (ht1 : t < potential params u1 0)
    (ht2 : t < potential params u2 0) :
    HasDerivAt (pohozaevDifference params u1 u2 theta1 theta2)
      (sourceReaction params t / (inverseSpeed params u1 theta1 t) ^ 2 *
        pohozaevDifference params u1 u2 theta1 theta2 t +
       sourceReaction params t * actualInverseY params u2 theta2 t *
        (1 / (inverseSpeed params u1 theta1 t) ^ 2 - 1 / (inverseSpeed params u2 theta2 t) ^ 2)) t := by
  exact level_difference_hasDerivAt
    (ground_inverseY_hasDerivAt hu1 hN ha w1 theta1 ht ht1)
    (ground_inverseY_hasDerivAt hu2 hN ha w2 theta2 ht ht2)

end TfcTf000.NewtonComparisonEquations
end S05

section S06
/-!
# Interior Cauchy uniqueness for the actual original inverse system

F027 / G5 prerequisite. This concerns equal actual radius/slope data at a
strictly interior level in all original p regimes. Actual continuity and
strict inverse monotonicity pay the compact-box bounds. No critical-zero
exclusion, prescribed inverse profile, or shooting uniqueness is assumed.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIVP

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompact TfcTf000.NewtonReaction
open TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonCompactIVP

private theorem ground_sourceLevel_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) : 0 ≤ sourceLevel params := by
  by_cases hp2 : params.p < 2
  · simp only [sourceLevel, if_pos hp2, le_refl]
  · simpa only [sourceLevel, if_neg hp2] using
      (ground_compact_level_pos hu w (le_of_not_gt hp2) theta).le

/-- Both actual inverse-state derivatives at every strictly interior level,
with the literal G4.2 field and no additional function-space assumption. -/
theorem ground_inverseState_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseState params u theta)
      (inverseField params t (inverseState params u theta t)) t := by
  have ht0 := (ground_sourceLevel_nonneg hu w theta).trans_lt ht
  have hr := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA).differentiableAt.hasDerivAt
  exact hr.prodMk (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta ht htA)

private theorem ground_inverseState_mem_interior_box {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {a b eps U C : ℝ} (ha0 : 0 < a) (hb : b < potential params u 0)
    (heps : eps ≤ inverseRadius params u theta b)
    (hU : inverseRadius params u theta a ≤ U)
    (hC : ∀ t ∈ Icc a b, ‖inverseState params u theta t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) :
    inverseState params u theta t ∈ Icc eps U ×ˢ Icc (-C) C := by
  have ht0 := ha0.trans_le ht.1
  have haA := (ht.1.trans ht.2).trans_lt hb
  have hb0 := ha0.trans_le (ht.1.trans ht.2)
  have hlo := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩)
    (show b ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨hb0, hb.le⟩) ht.2
  have hhi := (ground_inverseRadius_strictAntiOn hu hN ha w theta).antitoneOn
    (show a ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ha0, haA.le⟩)
    (show t ∈ Ioc (0 : ℝ) (potential params u 0) from ⟨ht0, (ht.2.trans_lt hb).le⟩) ht.1
  have hz : ‖(inverseState params u theta t).2‖ ≤ C :=
    (norm_snd_le (inverseState params u theta t)).trans (hC t ht)
  exact ⟨⟨heps.trans hlo, hhi.trans hU⟩,
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)⟩

private theorem ground_inverseState_eqOn_Icc_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {a b c : ℝ}
    (ha1 : sourceLevel params < a) (hb1 : b < potential params u1 0)
    (hb2 : b < potential params u2 0) (hc : c ∈ Ioo a b)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2) (Icc a b) := by
  have ha0 := (ground_sourceLevel_nonneg hu1 w1 theta1).trans_lt ha1
  have hc1 : ContinuousOn (inverseState params u1 theta1) (Icc a b) := by
    intro t ht
    exact (ground_inverseState_continuousAt hu1 hN ha w1 theta1 (ha0.trans_le ht.1)
      (ht.2.trans_lt hb1)).continuousWithinAt
  have hc2 : ContinuousOn (inverseState params u2 theta2) (Icc a b) := by
    intro t ht
    exact (ground_inverseState_continuousAt hu2 hN ha w2 theta2 (ha0.trans_le ht.1)
      (ht.2.trans_lt hb2)).continuousWithinAt
  have hF : ContinuousOn (sourceReaction params) (Icc a b) :=
    (sourceReaction_continuousOn hu1.isAdmissible).mono
      (fun _ ht => mem_Ici.mpr (ha1.le.trans ht.1))
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let C : ℝ := max (max CF C1) (max C2 1)
  have hFbound : ∀ t ∈ Icc a b, ‖sourceReaction params t‖ ≤ C :=
    fun t ht => (hCF t ht).trans ((le_max_left CF C1).trans (le_max_left _ _))
  have h1bound : ∀ t ∈ Icc a b, ‖inverseState params u1 theta1 t‖ ≤ C :=
    fun t ht => (hC1 t ht).trans ((le_max_right CF C1).trans (le_max_left _ _))
  have h2bound : ∀ t ∈ Icc a b, ‖inverseState params u2 theta2 t‖ ≤ C :=
    fun t ht => (hC2 t ht).trans ((le_max_left C2 1).trans (le_max_right _ _))
  let eps : ℝ := min (inverseRadius params u1 theta1 b) (inverseRadius params u2 theta2 b)
  have hb0 := ha0.trans (hc.1.trans hc.2)
  have heps : 0 < eps := lt_min
    (ground_inverseRadius_pos hu1 w1 theta1 hb0 hb1)
    (ground_inverseRadius_pos hu2 w2 theta2 hb0 hb2)
  let U : ℝ := max (inverseRadius params u1 theta1 a) (inverseRadius params u2 theta2 a)
  obtain ⟨K, hK⟩ := inverseField_lipschitzOnWith_on_box params (U := U) (C := C) heps
  have hstate1 : ∀ t ∈ Icc a b,
      inverseState params u1 theta1 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_interior_box hu1 hN ha w1 theta1 ha0 hb1 (min_le_left _ _)
      (le_max_left _ _) h1bound ht
  have hstate2 : ∀ t ∈ Icc a b,
      inverseState params u2 theta2 t ∈ Icc eps U ×ˢ Icc (-C) C := fun t ht =>
    ground_inverseState_mem_interior_box hu2 hN ha w2 theta2 ha0 hb2 (min_le_right _ _)
      (le_max_right _ _) h2bound ht
  exact ODE_solution_unique_of_mem_Icc
    (s := fun _ => Icc eps U ×ˢ Icc (-C) C)
    (fun t ht => hK t (hFbound t ⟨ht.1.le, ht.2.le⟩)) hc hc1
    (fun t ht => ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 (ha1.trans ht.1)
      (ht.2.trans hb1)) (fun t ht => hstate1 t ⟨ht.1.le, ht.2.le⟩) hc2
    (fun t ht => ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 (ha1.trans ht.1)
      (ht.2.trans hb2)) (fun t ht => hstate2 t ⟨ht.1.le, ht.2.le⟩) heq

/-- Actual interior Cauchy data determine the whole actual inverse state on
the common strict level range in all original p sectors. -/
theorem ground_inverseState_eqOn_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    EqOn (inverseState params u1 theta1) (inverseState params u2 theta2)
      (Ioo (sourceLevel params) (min (potential params u1 0) (potential params u2 0))) := by
  intro t ht
  let a : ℝ := (sourceLevel params + min c t) / 2
  let b : ℝ := (max c t + min (potential params u1 0) (potential params u2 0)) / 2
  have hmin : sourceLevel params < min c t := lt_min hc0 ht.1
  have hmax : max c t < min (potential params u1 0) (potential params u2 0) :=
    max_lt (lt_min hc1 hc2) ht.2
  have ha' : sourceLevel params < a := by dsimp only [a]; linarith
  have hac : a < c := by dsimp only [a]; linarith [min_le_left c t]
  have hat : a < t := by dsimp only [a]; linarith [min_le_right c t]
  have hbc : c < b := by dsimp only [b]; linarith [le_max_left c t]
  have hbt : t < b := by dsimp only [b]; linarith [le_max_right c t]
  have hb' : b < min (potential params u1 0) (potential params u2 0) := by
    dsimp only [b]; linarith
  exact ground_inverseState_eqOn_Icc_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2
    ha' (hb'.trans_le (min_le_left _ _)) (hb'.trans_le (min_le_right _ _))
    ⟨hac, hbc⟩ heq ⟨hat.le, hbt.le⟩

private theorem ground_center_not_lt_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c)
    (hA : potential params u1 0 < potential params u2 0) : False := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 heq
  have hbeta := ground_center_above_sourceLevel hu1 hN ha w1 theta1
  have ht0 := hu1.isSolution.potential_pos hu1.isAdmissible (0 : Space params.N)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[<] potential params u1 0]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht hbt
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨hbt, by simpa only [min_eq_left hA.le] using mem_Iio.mp ht⟩
  have hz : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0) (𝓝 0) :=
    (ground_inverseRadius_tendsto_center hu1 hN ha w1 theta1).congr' hsame
  have hv : Tendsto (inverseRadius params u2 theta2) (𝓝[<] potential params u1 0)
      (𝓝 (inverseRadius params u2 theta2 (potential params u1 0))) :=
    (ground_inverseRadius_hasDerivAt hu2 hN ha w2 theta2 ht0 hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (ground_inverseRadius_pos hu2 w2 theta2 ht0 hA).ne' (tendsto_nhds_unique hv hz)

/-- Equal actual interior radius/slope data also force the actual center
heights to coincide. This conclusion does not assume center IVP uniqueness. -/
theorem ground_center_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 0 = potential params u2 0 := by
  exact le_antisymm
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu2 hu1 hN ha w2 w1
      theta2 theta1 hc0 hc2 hc1 heq.symm h))
    (le_of_not_gt (fun h => ground_center_not_lt_of_interior_data hu1 hu2 hN ha w1 w2
      theta1 theta2 hc0 hc1 hc2 heq h))

end TfcTf000.NewtonInteriorIVP
end S06

section S07
/-!
# The actual low-p Newton Jacobi coefficient

F041 / D0-D1 and D4 of the original reviewed radial kernel proof. The
coefficient is the derivative of the already defined literal positive-branch
sourceReaction at the actual Gamma potential. Its exact endpoint coefficient
is proved by the actual inverse amplitude; no linearized tail is assumed.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelCoefficient

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonSubcriticalTailInputs
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail

def radialJacobiCoefficient (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  deriv (sourceReaction params) (rayPotential params u theta r)

/-- Exact derivative endpoint factorization, including the branch denominator. -/
theorem sourceReaction_deriv_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    deriv (sourceReaction params) t / t ^ (sourceDensityExponent params - 1) =
      params.p / (((2 - params.p) + (params.q - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2)) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1)) := by
  have hsl : sourceLevel params < t := by
    simpa only [sourceLevel, if_pos hp2] using ht
  have hs := sourceAmplitude_branch_properties hp hsl
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hs.1.le _)
  have hfac : 0 < (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) := add_pos_of_pos_of_nonneg ha0
      (mul_nonneg (sub_pos.mpr hp.q_gt_p).le (Real.rpow_nonneg hs.1.le _))
  have hpow : (sourceAmplitude params t) ^ (1 - params.p) *
      (sourceAmplitude params t) ^ (2 * params.p - 2) =
      (sourceAmplitude params t) ^ (params.p - 1) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hd : deriv (sourceReaction params) t =
      params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) *
          (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [(sourceReaction_hasDerivAt hp hsl).deriv,
      (hasDerivAt_boundaryNonlinearity hs.1).deriv,
      show -(params.p - 2) = 2 - params.p by ring]
    apply (div_eq_div_iff
      (mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne' hfac.ne') hfac.ne').mpr
    rw [← hpow]
    ring
  have hvalue : t = (sourceAmplitude params t) ^ (2 - params.p) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
    have he : (sourceAmplitude params t) ^ (2 - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2) =
        (sourceAmplitude params t) ^ (params.q - params.p) := by
      rw [← Real.rpow_add hs.1]
      congr 1
      ring
    calc
      t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
      _ = _ := by rw [boundaryNonlinearity, ← he]; ring
  have he : (2 - params.p) * (sourceDensityExponent params - 1) =
      2 * params.p - 2 := by
    unfold sourceDensityExponent
    field_simp [ha0.ne'] <;> ring
  have hden : t ^ (sourceDensityExponent params - 1) =
      (sourceAmplitude params t) ^ (2 * params.p - 2) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1) := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^
            (sourceDensityExponent params - 1) := congrArg
              (fun z : ℝ => z ^ (sourceDensityExponent params - 1)) hvalue
      _ = _ := by
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
          ← Real.rpow_mul hs.1.le, he]
  rw [hd, hden]
  calc
    _ = (params.p / (((2 - params.p) + (params.q - params.p) *
        (sourceAmplitude params t) ^ (params.q - 2)) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^
          (sourceDensityExponent params - 1))) *
        ((sourceAmplitude params t) ^ (2 * params.p - 2) /
          (sourceAmplitude params t) ^ (2 * params.p - 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [div_self (Real.rpow_pos_of_pos hs.1 (2 * params.p - 2)).ne', mul_one]

/-- The source-derived coefficient F'(t)~k*t^(k-1), with literal k=p/(2-p). -/
theorem sourceReaction_deriv_scaled_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => deriv (sourceReaction params) t /
      t ^ (sourceDensityExponent params - 1)) (𝓝[>] 0)
      (𝓝 (sourceDensityExponent params)) := by
  have hx : Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 0) :=
    (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)
  have hfac : Tendsto (fun t : ℝ => (2 - params.p) + (params.q - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 (2 - params.p)) := by
    simpa only [mul_zero, add_zero] using
      (hx.const_mul (params.q - params.p)).const_add (2 - params.p)
  have hbase : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have hden := hfac.mul
    (hbase.rpow_const (p := sourceDensityExponent params - 1) (Or.inl one_ne_zero))
  simp only [Real.one_rpow, mul_one] at hden
  have h := (tendsto_const_nhds (x := params.p)).div hden (sub_pos.mpr hp2).ne'
  change Tendsto (fun t : ℝ => params.p /
    (((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ (sourceDensityExponent params - 1)))
    (𝓝[>] 0) (𝓝 (sourceDensityExponent params)) at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_deriv_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- The actual coefficient is continuous at the center and every finite radius. -/
theorem radialJacobiCoefficient_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Continuous (radialJacobiCoefficient params u theta) := by
  have hray : Continuous (rayPotential params u theta) :=
    (hu.isSolution.potential_continuous hu.isAdmissible).comp
      (show Continuous (fun r : ℝ => r • theta.1) by fun_prop)
  apply continuous_iff_continuousAt.mpr
  intro r
  have ht : sourceLevel params < rayPotential params u theta r := by
    simpa only [sourceLevel, if_pos hp2, rayPotential] using
      hu.isSolution.potential_pos hu.isAdmissible (r • theta.1)
  have hc : ContinuousAt (deriv (sourceReaction params)) (rayPotential params u theta r) :=
    ((sourceReaction_contDiffAt hu.isAdmissible ht).derivWithin
      (m := 0) (by simp)).continuousAt
  change ContinuousAt (deriv (sourceReaction params) ∘ rayPotential params u theta) r
  exact hc.comp hray.continuousAt

/-- Positivity follows from the fixed inverse branch, not from a Jacobi sign premise. -/
theorem radialJacobiCoefficient_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p < 2) (theta : UnitSphere params.N) (r : ℝ) :
    0 < radialJacobiCoefficient params u theta r :=
  (sourceReaction_deriv_power_bounds hu.isAdmissible hp2
    (hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))).1

/-- The actual first Newton tail pays the coefficient power rate used in D1 and D4. -/
theorem ground_radialJacobiCoefficient_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
      radialJacobiCoefficient params u theta r) atTop
      (𝓝 (sourceDensityExponent params *
        (tailCoefficient params u) ^ (sourceDensityExponent params - 1))) := by
  have hright : Tendsto (rayPotential params u theta) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨ground_ray_tendsto_zero hu w theta,
      Eventually.of_forall (fun r => hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))⟩
  have hF := (sourceReaction_deriv_scaled_tendsto_zero hu.isAdmissible hp2).comp hright
  have hV := (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).rpow_const
    (p := sourceDensityExponent params - 1)
    (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  have h := hF.mul hV
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
  dsimp only [Function.comp_def, radialJacobiCoefficient]
  change deriv (sourceReaction params) (rayPotential params u theta r) /
      (rayPotential params u theta r) ^ (sourceDensityExponent params - 1) *
      (r ^ ((params.N : ℝ) - 2) * rayPotential params u theta r) ^
        (sourceDensityExponent params - 1) =
    r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
      deriv (sourceReaction params) (rayPotential params u theta r)
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hv.le, ← Real.rpow_mul hr.le]
  field_simp [(Real.rpow_pos_of_pos hv (sourceDensityExponent params - 1)).ne'] <;> ring

/-- A genuine eventual power bound, with constants extracted from the actual limit. -/
theorem ground_radialJacobiCoefficient_tail_bound {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R,
      ‖radialJacobiCoefficient params u theta r‖ ≤
        C * r ^ (-(((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))) := by
  let L : ℝ := sourceDensityExponent params *
    (tailCoefficient params u) ^ (sourceDensityExponent params - 1)
  have hL : 0 < L := mul_pos (zero_lt_one.trans
    (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).1)
    (Real.rpow_pos_of_pos (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN) _)
  have he : ∀ᶠ r : ℝ in atTop,
      r ^ (((params.N : ℝ) - 2) * (sourceDensityExponent params - 1)) *
        radialJacobiCoefficient params u theta r < L + 1 :=
    (ground_radialJacobiCoefficient_scaled_tendsto hu hN ha w hp2 theta).eventually
      (eventually_lt_nhds (lt_add_one L))
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  refine ⟨L + 1, max R 1, by linarith, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  have hb := hR r ((le_max_left R 1).trans hr)
  rw [Real.norm_eq_abs, abs_of_pos (radialJacobiCoefficient_pos hu hp2 theta r),
    Real.rpow_neg hr0.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr
  simpa only [mul_comm] using hb.le

end TfcTf000.NewtonKernelCoefficient
end S07
