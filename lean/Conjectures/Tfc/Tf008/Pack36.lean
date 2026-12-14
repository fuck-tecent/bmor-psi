import Conjectures.Tfc.Tf004.OriginalRepresentatives
import Conjectures.Tfc.Tf000.ReflectionCenter
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack16
import Conjectures.Tfc.Tf008.Pack27
import Conjectures.Tfc.Tf008.Pack29
import Conjectures.Tfc.Tf008.Pack31
import Conjectures.Tfc.Tf008.Pack32
import Conjectures.Tfc.Tf008.Pack34

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The actual original radial compactness consumer away from the origin

F042 / TF029, Section 3 through (3.3). The spatial AE and Fatou extraction
and the integrable radial exterior envelope are composed on the SAME
subsequence. Every hypothesis of the exterior DCT is paid by these actual
outputs and the sequence's original unit moments. Possible loss at zero
is retained; no unit limit moment or global strong convergence is asserted.
Original existence and the fixed-translation concentration contradiction
remain separate original obligations.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

/-- Actual common-subsequence compactness outside EVERY positive core. -/
theorem centered_density_sequence_exterior_subsequence {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hm2 : m < 2)
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N m (f n))
    (hradial : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal m) (lebesgue N) ∧ localLq m rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ delta : ℝ, 0 < delta →
        Tendsto (fun n => exteriorL2Error delta (f (sigma n)) rho) atTop (𝓝 0) := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo⟩ :=
    centered_density_sequence_ae_subsequence hN hm hclass hradial
  refine ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo, ?_⟩
  intro delta hdelta
  exact radial_exterior_l2_tendsto hN hm hm2
    (fun n => hclass (sigma n)) (fun n => hradial (sigma n))
    hrho_m hAm hrho_two hrho_radial hpoint hdelta

/-- The literal centered/gauged density of EVERY supplied original ground
choice has this common subsequence. No selected branch or limit is supplied. -/
theorem every_original_ground_exterior_subsequence {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N) ∧ localLq (2 / p) rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ delta : ℝ, 0 < delta → Tendsto
        (fun n => exteriorL2Error delta
          (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))) rho)
        atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hm2 : 2 / p < (2 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  exact centered_density_sequence_exterior_subsequence (m := 2 / p)
    (f := fun n => centeredNormalizedDensity N p (alpha n) (u n))
    hN (div_pos two_pos hp0) hm2
    (fun n => every_original_centered_density_class (hu n))
    (fun n => every_original_centered_density_radial (hu n))

end TfcTf000.CriticalProfile
end S01

section S02
/-!
# Actual original ground-state Newton anchors in the weighted space

F043 / TF008, weighted-map Sections 1 and 4. An actual full-real own-P
original ground state supplies the literal continuous positive Gamma
potential. Its already proved exact Newton tail pays the weighted norm;
its already proved inverse representative pays the signed density equation.
No fixed-point, weighted-tail or prescribed-mass input is added. This
conditional consumer does not assert ground-state existence or nearby
all-ground capture, which remain separate original source obligations.
-/

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonAnchor

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NearNewtonNonlinearMap
open TfcTf000.NearNewtonRieszMap TfcTf000.NewtonTail TfcTf000.NewtonRepresentation
open TfcTf000.OriginalPositiveInverse TfcTf000.NewtonReaction TfcTf000.ReflectionCenter
open TfcTf000.SmallSetInteraction TfcTf000.NewtonSourceAsymptotics

variable {params : Parameters} {u : Profile params.N}

/-- Orthogonal invariance of the actual potential follows from the original
AE radial density, including the source's null-origin kernel representative. -/
theorem solution_potential_radial
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x y : Space params.N} (hxy : ‖x‖ = ‖y‖) :
    potential params u x = potential params u y := by
  let rho : Profile params.N := fun z => |w.radial ‖z‖| ^ params.p
  have hrep : absPow params.p u =ᵐ[lebesgue params.N] rho := by
    filter_upwards [w.ae_eq] with z hz
    simp only [absPow, rho, hz]
  have heq : ∀ z : Space params.N,
      potential params u z = densityPotential params.N params.alpha rho z := by
    intro z
    unfold potential densityPotential
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    rw [ht]
  rw [heq x, heq y]
  exact densityPotential_radial hp.alpha_lt_N rho
    (fun z t hzt => by simp only [rho, hzt]) hxy

/-- The physical signed reaction is the actual original ground density AE;
zero or negative artificial levels play no role in this original consumer. -/
theorem ground_density_eq_signedReaction_ae
    (hu : IsGroundState params u)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) :
    absPow params.p u =ᵐ[lebesgue params.N]
      (fun x => signedReaction params (potential params u x)) := by
  obtain ⟨hae, hcont, hpos, heq⟩ := ground_canonical_p_lt_two w hu hp2
  filter_upwards [hae] with x hx
  change |u x| ^ params.p = signedReaction params (potential params u x)
  rw [signedReaction_of_pos params (hu.isSolution.potential_pos hu.isAdmissible x),
    sourceReaction, if_pos hp2, branchDensity]
  change |u x| ^ params.p = (positiveGroundRepresentative params u x) ^ params.p
  rw [hx, abs_of_pos (hpos x)]

/-- The exact actual Newton mass tail and local continuity pay the original
weighted supremum. The finite constant is derived, not supplied. -/
theorem ground_potential_physicalClass
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {sigma : ℝ} (hs : 0 ≤ sigma) (hsm : sigma < (params.N : ℝ) - 2) :
    PhysicalClass sigma (potential params u) := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  obtain ⟨hell, hlim⟩ := ground_potential_scaled_tendsto hu hN ha w theta
  have hupper : ∀ᶠ r : ℝ in atTop,
      r ^ ((params.N : ℝ) - 2) * potential params u (r • theta.1) <
        tailCoefficient params u + 1 :=
    hlim.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp hupper
  let R : ℝ := max 1 R0
  have hR1 : 1 ≤ R := le_max_left 1 R0
  have hR0R : R0 ≤ R := le_max_right 1 R0
  let g : Profile params.N := fun x => weight sigma x * potential params u x
  have hg : Continuous g :=
    (weight_continuous sigma).mul (hu.isSolution.potential_continuous hu.isAdmissible)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Space params.N) R).exists_bound_of_continuousOn
    hg.continuousOn
  let Ctail : ℝ := (2 : ℝ) ^ sigma * (tailCoefficient params u + 1)
  have hCtail : 0 ≤ Ctail :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) sigma) (by linarith)
  refine ⟨hu.isSolution.potential_continuous hu.isAdmissible,
    fun x y hxy => solution_potential_radial hu.isSolution hu.isAdmissible w hxy,
    max C0 Ctail, hCtail.trans (le_max_right C0 Ctail), ?_⟩
  intro x
  by_cases hxR : ‖x‖ ≤ R
  · have hx : x ∈ Metric.closedBall (0 : Space params.N) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
    calc
      weight sigma x * |potential params u x| = ‖g x‖ := by
        simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos sigma x)]
      _ ≤ C0 := hC0 x hx
      _ ≤ max C0 Ctail := le_max_left C0 Ctail
  · let r : ℝ := ‖x‖
    have hrR : R ≤ r := (lt_of_not_ge hxR).le
    have hr1 : 1 ≤ r := hR1.trans hrR
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hnorm : ‖r • theta.1‖ = r := norm_positive_smul_sphere theta hr
    have hpot : potential params u x = potential params u (r • theta.1) :=
      solution_potential_radial hu.isSolution hu.isAdmissible w hnorm.symm
    have hscaled : r ^ ((params.N : ℝ) - 2) * |potential params u x| ≤
        tailCoefficient params u + 1 := by
      rw [hpot, abs_of_pos (hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))]
      exact (hR0 r (hR0R.trans hrR)).le
    have hweight : (1 + r) ^ sigma ≤ (2 : ℝ) ^ sigma * r ^ sigma := by
      calc
        _ ≤ (2 * r) ^ sigma := Real.rpow_le_rpow (by positivity) (by linarith) hs
        _ = _ := Real.mul_rpow (by norm_num) hr.le
    have hsplit : r ^ sigma = r ^ (sigma - ((params.N : ℝ) - 2)) *
        r ^ ((params.N : ℝ) - 2) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hremain : r ^ (sigma - ((params.N : ℝ) - 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (sub_nonpos.mpr hsm.le)
    have hscaled0 : 0 ≤ r ^ ((params.N : ℝ) - 2) * |potential params u x| :=
      mul_nonneg (Real.rpow_nonneg hr.le _) (abs_nonneg _)
    have hinner : r ^ (sigma - ((params.N : ℝ) - 2)) *
        (r ^ ((params.N : ℝ) - 2) * |potential params u x|) ≤
          tailCoefficient params u + 1 := by
      calc
        _ ≤ 1 * (r ^ ((params.N : ℝ) - 2) * |potential params u x|) :=
          mul_le_mul_of_nonneg_right hremain hscaled0
        _ ≤ 1 * (tailCoefficient params u + 1) :=
          mul_le_mul_of_nonneg_left hscaled zero_le_one
        _ = _ := one_mul _
    calc
      weight sigma x * |potential params u x| = (1 + r) ^ sigma * |potential params u x| := rfl
      _ ≤ ((2 : ℝ) ^ sigma * r ^ sigma) * |potential params u x| :=
        mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
      _ = (2 : ℝ) ^ sigma * (r ^ (sigma - ((params.N : ℝ) - 2)) *
          (r ^ ((params.N : ℝ) - 2) * |potential params u x|)) := by rw [hsplit]; ring
      _ ≤ (2 : ℝ) ^ sigma * (tailCoefficient params u + 1) :=
        mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by norm_num) _)
      _ = Ctail := rfl
      _ ≤ max C0 Ctail := le_max_right C0 Ctail

/-- The source weighted space represents the actual Newton potential,
which is nonzero because actual source potential positivity is proved. -/
theorem ground_potential_weighted_exists
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {sigma : ℝ} (hs : 0 ≤ sigma) (hsm : sigma < (params.N : ℝ) - 2) :
    ∃ V : WeightedRadial params.N sigma,
      physical sigma V = potential params u ∧ V ≠ 0 := by
  obtain ⟨V, hV⟩ := (exists_physical_iff sigma (potential params u)).mpr
    (ground_potential_physicalClass hu hN ha w hs hsm)
  refine ⟨V, hV, ?_⟩
  intro hz
  have hzero : potential params u (0 : Space params.N) = 0 := by
    simpa only [hz, physical_zero, Pi.zero_apply] using (congrFun hV 0).symm
  exact (hu.isSolution.potential_pos hu.isAdmissible 0).ne' hzero

/-- The original own-P ground density pays the literal signed Gamma equation
at its actual alpha, so alpha=2 supplies the Newton fixed point without
inserting a new equation into the original ground-state definition. -/
theorem ground_potential_isFixedPoint
    (hu : IsGroundState params u)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma)
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + params.alpha ≤ (params.N : ℝ))
    (V : WeightedRadial params.N sigma)
    (hV : physical sigma V = potential params u) :
    nonlinearMap hu.isAdmissible hp2 sigma hs
      hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N hd hσ V = V := by
  apply physical_injective sigma
  rw [physical_nonlinearMap, hV]
  funext x
  unfold densityPotential potential
  apply integral_congr_ae
  filter_upwards [ground_density_eq_signedReaction_ae hu w hp2] with y hy
  rw [hy]
  simp only [potential]

end TfcTf000.NearNewtonAnchor
end S02

section S03
/-!
# Original arbitrary-q radial extraction with the actual two Fatou bounds

F043 / TF008, all-ground-state-compactness Section 4. The paid original
ground moments give convergent scalar moment sequences, hence real bounds
at every positive radius. The frozen positive-radius Helly theorem and
countable-sphere nullity are consumed unchanged. The necessary Fatou delta
retains varying finite original moments instead of imposing unit moments.
No positive mass, strong limit, endpoint recovery, original limit ground,
existence or weighted capture is assumed or concluded by this milestone.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonRadialExtraction

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

def momentEnvelope (N : ℕ) (r M R : ℝ) : ℝ :=
  (M / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

/-- The original ball integral pays the nonunit positive-radius envelope. -/
theorem radial_le_momentEnvelope {N : ℕ} {r M R : ℝ} {u : Profile N}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hu : MemLp u (ENNReal.ofReal r) (lebesgue N))
    (w : WeakRadialWitness u) (hM : localLq r u ≤ M) :
    w.radial R ≤ momentEnvelope N r M R := by
  have hvol := CriticalProfile.ball_real_pos (N := N) hR
  have hbound := CriticalProfile.radial_power_integral_bound hN hr hR hu
    w.antitone w.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w)
  have hpower : w.radial R ^ r ≤ M / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).mpr (hbound.trans hM)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (w.nonnegative R hR) r)
    hpower (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (w.nonnegative R hR) hr.ne',
    CriticalProfile.ball_real_eq hR, momentEnvelope] using hroot

/-- Actual finite moment convergence supplies Fatou's limiting bound; the
entire varying sequence is retained, with no unit normalization assumption. -/
theorem power_moment_fatou_of_tendsto {N : ℕ} {r M : ℝ} (hr : 0 < r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hM : Tendsto (fun n => localLq r (f n)) atTop (𝓝 M))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    MemLp v (ENNReal.ofReal r) (lebesgue N) ∧ localLq r v ≤ M := by
  let B : ℕ → Space N → ℝ≥0∞ := fun n x => ENNReal.ofReal (absPow r (f n) x)
  have hI (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr (hf n)
  have hB : ∀ n, AEMeasurable (B n) (lebesgue N) := fun n =>
    (hI n).aemeasurable.ennreal_ofReal
  have hBint (n : ℕ) : (∫⁻ x, B n x ∂lebesgue N) = ENNReal.ofReal (localLq r (f n)) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hIntlim : Tendsto (fun n => ∫⁻ x, B n x ∂lebesgue N) atTop (𝓝 (ENNReal.ofReal M)) :=
    (ENNReal.tendsto_ofReal hM).congr (fun n => (hBint n).symm)
  have hMnonneg : 0 ≤ M := ge_of_tendsto' hM (fun n => localLq_nonneg r (f n))
  have hpowcont : Continuous (fun z : ℝ => |z| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hBpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => B n x) atTop
      (𝓝 (ENNReal.ofReal (absPow r v x))) := by
    filter_upwards [hpoint] with x hx
    simpa only [B, absPow, Function.comp_def] using
      ENNReal.tendsto_ofReal ((hpowcont.tendsto (v x)).comp hx)
  have heq : (∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N) =
      ∫⁻ x, liminf (fun n => B n x) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hBpoint] with x hx
    exact hx.liminf_eq.symm
  have hbound : (∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N) ≤ ENNReal.ofReal M := by
    rw [heq]
    exact (lintegral_liminf_le' (u := atTop) hB).trans_eq hIntlim.liminf_eq
  have hmeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hpoint
  have hpmeas : AEStronglyMeasurable (absPow r v) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |v x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs] using (hmeas.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖absPow r v x‖ ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun x => by
      change ENNReal.ofReal |(|v x| ^ r)| = ENNReal.ofReal (|v x| ^ r)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hint : Integrable (absPow r v) (lebesgue N) := by
    refine ⟨hpmeas, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [hnorm]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  constructor
  · apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top).mp
    change Integrable (fun x => |v x| ^ r) (lebesgue N) at hint
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using hint
  · change (∫ x, absPow r v x ∂lebesgue N) ≤ M
    rw [integral_eq_lintegral_of_nonneg_ae (f := absPow r v)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hpmeas]
    simpa only [ENNReal.toReal_ofReal hMnonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- Every bounded original radial sequence has one actual spatial AE limit;
its two endpoint moments are only Fatou bounds at this stage. -/
theorem radial_sequence_ae_subsequence {N : ℕ} {q M2 Mq : ℝ}
    (hN : 1 ≤ N) (hq : 0 < q) {u : ℕ → Profile N}
    (w : ∀ n, WeakRadialWitness (u n))
    (hu2 : ∀ n, MemLp (u n) 2 (lebesgue N))
    (huq : ∀ n, MemLp (u n) (ENNReal.ofReal q) (lebesgue N))
    (hM2 : Tendsto (fun n => massL2 (u n)) atTop (𝓝 M2))
    (hMq : Tendsto (fun n => localLq q (u n)) atTop (𝓝 Mq)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ M2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ Mq := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨M, hM⟩ := hM2.bddAbove_range
  have hmem2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hmoment2 (n : ℕ) : localLq 2 (u n) ≤ M := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hM ⟨n, rfl⟩
  have hbound (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ n, (w n).radial R ≤ C :=
    ⟨momentEnvelope N 2 M R, fun n =>
      radial_le_momentEnvelope hN (by norm_num) hR (hmem2 n) (w n) (hmoment2 n)⟩
  obtain ⟨sigma, hsigma, F, hFanti, hFnonneg, hcountable, hlim⟩ :=
    CriticalProfile.positive_radius_helly_subsequence
      (fun n => (w n).antitone) (fun n => (w n).nonnegative) hbound
  let v : Profile N := OriginalRearrangement.radialRepresentative (N := N) F
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have heq : ∀ᵐ x ∂lebesgue N, ∀ n, u n x = (w n).radial ‖x‖ :=
    ae_all_iff.mpr (fun n => (w n).ae_eq)
  have hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hne, heq, CriticalProfile.ae_norm_not_mem_countable hN hcountable]
      with x hxne hxeq hxgood
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
      by_contra hn
      exact hxgood ⟨hxpos, hn⟩
    have htarget : v x = F ‖x‖ := by
      simp only [v, OriginalRearrangement.radialRepresentative, if_neg hxne]
    rw [htarget]
    exact (hlim ‖x‖ hxpos hc).congr (fun n => (hxeq (sigma n)).symm)
  have hrepr : v =ᵐ[lebesgue N] fun x => F ‖x‖ := by
    filter_upwards [hne] with x hxne
    simp only [v, OriginalRearrangement.radialRepresentative, if_neg hxne]
  let wv : WeakRadialWitness v := ⟨F, hFanti, hFnonneg, hrepr⟩
  have hnonnegative : NonnegativeAE v := Eventually.of_forall
    (OriginalRearrangement.radialRepresentative_nonnegative hFnonneg)
  have hmeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu2 (sigma n)).aestronglyMeasurable) hpoint
  have hM2sub : Tendsto (fun n => localLq 2 (u (sigma n))) atTop (𝓝 M2) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2, Function.comp_def] using
      hM2.comp hsigma.tendsto_atTop
  have hMqsub : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 Mq) :=
    hMq.comp hsigma.tendsto_atTop
  have hfatou2 := power_moment_fatou_of_tendsto (by norm_num : (0 : ℝ) < 2)
    (fun n => hmem2 (sigma n)) hM2sub hpoint
  have hfatouq := power_moment_fatou_of_tendsto hq
    (fun n => huq (sigma n)) hMqsub hpoint
  refine ⟨sigma, hsigma, v, wv, hnonnegative, hmeas, hpoint, ?_, ?_, hfatouq.1, hfatouq.2⟩
  · simpa only [ENNReal.ofReal_ofNat] using hfatou2.1
  · simpa only [localLq, absPow, Real.rpow_two, massL2] using hfatou2.2

/-- No favorable ground family is selected: the actual common moments pay
the extraction inputs for every original weak-radial ground sequence. -/
theorem original_ground_ae_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N p q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAcommon : Tendsto (fun n => commonMass N p q (alpha n)) atTop
      (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N p q (alpha n)) atTop
      (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  exact radial_sequence_ae_subsequence (by omega) hp2.q_pos w
    (fun n => (hu n).isPohozaevCompetitor.1.1)
    (fun n => (hu n).isPohozaevCompetitor.1.2) hA hB

end TfcTf000.NearNewtonRadialExtraction
end S03

section S04
/-!
# Actual G5 last-critical-point exclusion

The last zero of the actual derivative is selected on a genuine compact
interval, using the actual negative smaller-center derivative limit.
Its right-hand slope cannot be positive; the actual critical second
formula and original transverse-zero theorem force a positive radius
critical point, which the proved Delta propagation excludes. No critical
configuration, derivative sign, noncrossing or topology conclusion is an
input to an original-ground consumer.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonComparisonLastCritical

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIdentity
open TfcTf000.NewtonComparisonEquations TfcTf000.NewtonComparisonForcing TfcTf000.NewtonComparisonPropagation

private theorem last_zero_before_negative_endpoint {g : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hcont : ContinuousOn g (Ioo a b))
    (hneg : ∀ᶠ t in 𝓝[<] b, g t < 0) (hzero : g c = 0) :
    ∃ z ∈ Ioo a b, g z = 0 ∧ ∀ t ∈ Ioo z b, g t < 0 := by
  obtain ⟨l, hl, hln⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hc.2).mp hneg
  obtain ⟨s, hls, hsb⟩ := exists_between hl.2
  have hcs : c < s := hl.1.trans_lt hls
  have hgs : g s < 0 := hln ⟨hls, hsb⟩
  have hseg : ContinuousOn g (Icc c s) := hcont.mono
    (fun _ ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hsb⟩)
  let Z : Set ℝ := Icc c s ∩ g ⁻¹' {0}
  have hZclosed : IsClosed Z := hseg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hcZ : c ∈ Z := ⟨⟨le_rfl, hcs.le⟩, mem_singleton_iff.mpr hzero⟩
  obtain ⟨z, hz, hmax⟩ := hZcompact.exists_isMaxOn ⟨c, hcZ⟩ continuous_id.continuousOn
  have hzc : c ≤ z := hz.1.1
  have hzs : z ≤ s := hz.1.2
  have hgzero : g z = 0 := mem_singleton_iff.mp hz.2
  refine ⟨z, ⟨hc.1.trans_le hzc, hzs.trans_lt hsb⟩, hgzero, ?_⟩
  intro t ht
  by_cases hts : t ≤ s
  · by_contra hnt
    have hgt : 0 ≤ g t := le_of_not_gt hnt
    have htseg : ContinuousOn g (Icc t s) := hcont.mono
      (fun _ hu => ⟨(hc.1.trans_le hzc).trans_le (ht.1.le.trans hu.1), hu.2.trans_lt hsb⟩)
    obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc' hts htseg ⟨hgs.le, hgt⟩
    have hkZ : k ∈ Z := ⟨⟨hzc.trans (ht.1.le.trans hk.1), hk.2⟩, mem_singleton_iff.mpr hgk⟩
    have hkz : k ≤ z := hmax hkZ
    exact (ht.1.trans_le hk.1).not_ge hkz
  · exact hln ⟨hls.trans (lt_of_not_ge hts), ht.2⟩

private theorem derivative_nonpos_of_negative_on_right {g : ℝ → ℝ} {c b k : ℝ}
    (hcb : c < b) (hd : HasDerivAt g k c) (hzero : g c = 0)
    (hneg : ∀ t ∈ Ioo c b, g t < 0) : k ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htc htb
  have hct : c < t := mem_Ioi.mp htc
  rw [slope_def_field, hzero, sub_zero]
  exact (div_neg_of_neg_of_pos (hneg t ⟨hct, htb⟩) (sub_pos.mpr hct)).le

private theorem ground_radiusDifference_deriv_continuousOn {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) (hA : potential params u1 0 < potential params u2 0) :
    ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2))
      (Ioo (sourceLevel params) (potential params u1 0)) := by
  intro t ht
  have hC : ContinuousAt (deriv (radiusDifference params u1 u2 theta1 theta2)) t := by
    apply ((ground_inverseRadius_hasDerivAt_deriv hu1 hN ha w1 theta1 ht.1 ht.2).continuousAt.sub
      (ground_inverseRadius_hasDerivAt_deriv hu2 hN ha w2 theta2 ht.1 (ht.2.trans hA)).continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ground_radiusDifference_deriv_eq_sub hu1 hu2 hN ha w1 w2 theta1 theta2 hs.1 hs.2 (hs.2.trans hA)
  exact hC.continuousWithinAt

/-- The original G5 critical-point equation, actual center signs and
positive-Delta contradiction force d'<0 throughout the common interior.
This statement derives the sign rather than assuming a last zero or a
positive component of either d or d'. -/
theorem ground_radiusDifference_deriv_neg_all {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) :
    ∀ t ∈ Ioo (sourceLevel params) (potential params u1 0),
      deriv (radiusDifference params u1 u2 theta1 theta2) t < 0 := by
  have hcont := ground_radiusDifference_deriv_continuousOn hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  have hneg := ground_radiusDifference_deriv_eventually_neg_at_smaller_center hu1 hu2 hN ha w1 w2 theta1 theta2 hA
  intro t ht
  by_contra hn
  have htD : 0 ≤ deriv (radiusDifference params u1 u2 theta1 theta2) t := le_of_not_gt hn
  have hev : ∀ᶠ s in 𝓝[<] potential params u1 0,
      t < s ∧ s < potential params u1 0 ∧ deriv (radiusDifference params u1 u2 theta1 theta2) s < 0 := by
    filter_upwards [hneg, self_mem_nhdsWithin,
      (eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds] with s hs hsA hts
    exact ⟨hts, mem_Iio.mp hsA, hs⟩
  obtain ⟨s, hts, hsA, hsD⟩ := hev.exists
  have hseg : ContinuousOn (deriv (radiusDifference params u1 u2 theta1 theta2)) (Icc t s) :=
    hcont.mono (fun _ hk => ⟨ht.1.trans_le hk.1, hk.2.trans_lt hsA⟩)
  obtain ⟨c, hc, hcD⟩ := intermediate_value_Icc' hts.le hseg ⟨hsD.le, htD⟩
  have hcint : c ∈ Ioo (sourceLevel params) (potential params u1 0) :=
    ⟨ht.1.trans_le hc.1, hc.2.trans_lt hsA⟩
  obtain ⟨z, hz, hzD, hafter⟩ := last_zero_before_negative_endpoint hcint hcont hneg hcD
  have hnonpos : deriv (deriv (radiusDifference params u1 u2 theta1 theta2)) z ≤ 0 := by
    have hd := ground_radiusDifference_hasDerivAt_deriv_at_critical hu1 hu2 hN ha w1 w2 theta1 theta2
      hz.1 hz.2 (hz.2.trans hA) hzD
    exact derivative_nonpos_of_negative_on_right hz.2 hd.differentiableAt.hasDerivAt hzD hafter
  have hdpos : 0 < radiusDifference params u1 u2 theta1 theta2 z := by
    rcases lt_trichotomy (radiusDifference params u1 u2 theta1 theta2 z) 0 with hlt | heq | hgt
    · exact False.elim ((ground_radiusDifference_second_deriv_pos_at_negative_critical
        hu1 hu2 hN ha w1 w2 theta1 theta2 hz.1 hz.2 (hz.2.trans hA) hzD hlt).not_ge hnonpos)
    · have hr : inverseRadius params u1 theta1 z = inverseRadius params u2 theta2 z :=
        sub_eq_zero.mp heq
      have htrans := ground_inverseRadius_zero_transverse hu1 hu2 hN ha w1 w2 theta1 theta2
        hz.1 hz.2 (hz.2.trans hA) hne hr
      change deriv (radiusDifference params u1 u2 theta1 theta2) z ≠ 0 at htrans
      exact False.elim (htrans hzD)
    · exact hgt
  exact ground_no_positive_critical_with_deriv_neg_to_center hu1 hu2 hN ha w1 w2 theta1 theta2
    hA hz.1 hz.2 hzD hdpos hafter

/-- Original compact grounds with ordered actual centers cannot be distinct:
the derived all-interior negative derivative and the proved actual beta
integrating-factor contradiction close this original p>=2 comparison case. -/
theorem ground_compact_not_distinct_of_center_lt {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N)
    (hA : potential params u1 0 < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2) : False :=
  ground_compact_not_deriv_neg_throughout hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hA
    (ground_radiusDifference_deriv_neg_all hu1 hu2 hN ha w1 w2 theta1 theta2 hA hne)

end TfcTf000.NewtonComparisonLastCritical
end S04

section S05
/-!
# Actual normalized inverse-Jacobi center signs

F041 / D3. The signs of h and h' come from the normalized regular Jacobi
center and the actual ground inverse speed/radius limit. No center sign,
Taylor expansion, parameter family or second-derivative premise is added.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelCenterSigns

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonLevelPohozaev
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelInverse

/-- The scaled literal h' has its positive normalized center coefficient.
This proof uses the exact quotient derivative and regular first center data. -/
theorem ground_inverseVariation_deriv_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    Tendsto (fun t : ℝ => (inverseRadius params u theta t) ^ 3 *
      deriv (inverseVariation params u theta z) t) (𝓝[<] potential params u 0)
      (𝓝 ((params.N : ℝ) ^ 2 / (sourceReaction params (potential params u 0)) ^ 2)) := by
  let A : ℝ := potential params u 0
  let R := inverseRadius params u theta
  let W := inverseSpeed params u theta
  let F := sourceReaction params
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => deriv z (R t)
  have hn := hu.isAdmissible.N_pos_real
  have hFA : 0 < F A := sourceReaction_pos hu.isAdmissible
    (ground_center_above_sourceLevel hu hN ha w theta)
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp hR
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    simpa only [hz.origin_slope, Function.comp_def] using
      (hz.regular.continuous_deriv (by norm_num)).continuousAt.tendsto.comp hR
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible
      (ground_center_above_sourceLevel hu hN ha w theta)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRW := (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta).inv₀
    (div_pos hFA hn).ne'
  simp only [inv_div] at hRW
  change Tendsto (fun t : ℝ => R t / W t) (𝓝[<] A) (𝓝 ((params.N : ℝ) / F A)) at hRW
  have hd := ((((hR.mul hD).neg).mul (hRW.pow 2)).sub
    ((hZ.mul (hRW.pow 2)).const_mul ((params.N : ℝ) - 1))).add
      ((hFl.mul hZ).mul (hRW.pow 3))
  have hc : -(0 * 0) * ((params.N : ℝ) / F A) ^ 2 -
      ((params.N : ℝ) - 1) * (1 * ((params.N : ℝ) / F A) ^ 2) +
      (F A * 1) * ((params.N : ℝ) / F A) ^ 3 = (params.N : ℝ) ^ 2 / (F A) ^ 2 := by
    field_simp [hFA.ne'] <;> ring
  change Tendsto _ (𝓝[<] A) (𝓝 (-(0 * 0) * ((params.N : ℝ) / F A) ^ 2 -
    ((params.N : ℝ) - 1) * (1 * ((params.N : ℝ) / F A) ^ 2) +
    (F A * 1) * ((params.N : ℝ) / F A) ^ 3)) at hd
  rw [hc] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr : R t ≠ 0 := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  change -(R t * D t) * (R t / W t) ^ 2 -
      ((params.N : ℝ) - 1) * (Z t * (R t / W t) ^ 2) +
      (F t * Z t) * (R t / W t) ^ 3 =
    (R t) ^ 3 * deriv (inverseVariation params u theta z) t
  rw [(ground_inverseVariation_hasDerivAt hu hN ha w hp2 theta hz hODE ht0 ht).deriv]
  change _ = (R t) ^ 3 * inverseJacobiSlope (params.N : ℝ) R W F Z D t
  dsimp only [inverseJacobiSlope]
  field_simp [hr, hw] <;> ring

/-- The actual normalized h and h' are both strictly positive near the
center endpoint, as required by the original D5 comparison. -/
theorem ground_inverseVariation_eventually_pos_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    ∀ᶠ t in 𝓝[<] potential params u 0,
      0 < inverseVariation params u theta z t ∧ 0 < deriv (inverseVariation params u theta z) t := by
  have hn := hu.isAdmissible.N_pos_real
  have hF := sourceReaction_pos hu.isAdmissible (ground_center_above_sourceLevel hu hN ha w theta)
  have hlimit := (ground_inverseVariation_deriv_scaled_tendsto_center hu hN ha w hp2 theta hz hODE hcenter).eventually
    (Ioi_mem_nhds (div_pos (pow_pos hn 2) (pow_pos hF 2)))
  have hZ : Tendsto (fun t : ℝ => z (inverseRadius params u theta t))
      (𝓝[<] potential params u 0) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp
      (ground_inverseRadius_tendsto_center hu hN ha w theta)
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [hlimit, hZ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin, (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t hd hzt ht ht0
  have hr := ground_inverseRadius_pos hu w theta ht0 ht
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht0 ht
  refine ⟨div_pos hzt hw, ?_⟩
  exact (mul_pos_iff_of_pos_left (pow_pos hr 3)).mp hd

end TfcTf000.NewtonKernelCenterSigns
end S05

section S06
/-!
# Derived derivative weights of the original weak integral Jacobi class

F041 / final corollary. The signed total mass fixes the leading potential
and derivative coefficients. The actual density power tail gives the second
scaled derivative. Compact continuity then converts these finite limits into
all three original finite weights; none of those weights is an input.
-/


open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.NewtonKernelIntegralWeights

open TfcTf000.NewtonRadial TfcTf000.NewtonTail TfcTf000.NewtonRepresentation
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelCoefficient
open TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelIntegralRepresentation
open TfcTf000.NewtonKernelIntegralRegularity TfcTf000.NewtonSourceAsymptotics
open TfcTf000.SmallSetInteraction

/-- A finite genuine scaled limit and compact continuity supply the literal
finite source weight. The conclusion is a global bound on the half-line. -/
theorem weighted_bound_of_scaled_tendsto {f : ℝ → ℝ} {d L : ℝ}
    (hd : 0 ≤ d) (hc : ContinuousOn f (Ici (0 : ℝ)))
    (ht : Tendsto (fun r : ℝ => r ^ d * f r) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (1 + r) ^ d * |f r| ≤ C := by
  have he : ∀ᶠ r : ℝ in atTop, ‖r ^ d * f r‖ ≤ ‖L‖ + 1 :=
    (ht.norm.eventually (eventually_lt_nhds (lt_add_one ‖L‖))).mono (fun _ h => h.le)
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp he
  let R : ℝ := max R0 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0R : R0 ≤ R := le_max_left _ _
  have hweight : ContinuousOn (fun r : ℝ => (1 + r) ^ d * |f r|) (Icc 0 R) :=
    (((Real.continuous_rpow_const hd).comp (continuous_const.add continuous_id)).continuousOn).mul
      (hc.mono (t := Icc 0 R) (fun _ hr => mem_Ici.mpr hr.1)).abs
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hweight
  let C : ℝ := max |C0| ((2 : ℝ) ^ d * (‖L‖ + 1))
  refine ⟨C, (abs_nonneg C0).trans (le_max_left _ _), ?_⟩
  intro r hr
  by_cases hrR : r ≤ R
  · have h := hC0 r ⟨hr, hrR⟩
    have hnn : 0 ≤ (1 + r) ^ d * |f r| :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h
    exact h.trans ((le_abs_self C0).trans (le_max_left _ _))
  · have hr1 : 1 ≤ r := hR1.trans (le_of_lt (lt_of_not_ge hrR))
    have hrp : 0 < r := zero_lt_one.trans_le hr1
    have hscaled : r ^ d * |f r| ≤ ‖L‖ + 1 := by
      have h := hR0 r (hR0R.trans (le_of_lt (lt_of_not_ge hrR)))
      simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hrp.le _)] using h
    have hp : (1 + r) ^ d ≤ (2 : ℝ) ^ d * r ^ d := by
      calc
        _ ≤ ((2 : ℝ) * r) ^ d :=
          Real.rpow_le_rpow (by linarith) (by linarith) hd
        _ = _ := Real.mul_rpow (by norm_num) hrp.le
    calc
      _ ≤ ((2 : ℝ) ^ d * r ^ d) * |f r| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ = (2 : ℝ) ^ d * (r ^ d * |f r|) := by ring
      _ ≤ (2 : ℝ) ^ d * (‖L‖ + 1) :=
        mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg (by norm_num) _)
      _ ≤ C := le_max_right _ _

private theorem scaled_density_tendsto_zero_of_power_tail {rho : ℝ → ℝ} {d gamma : ℝ}
    (hg : d < gamma)
    (hb : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r ≥ R, ‖rho r‖ ≤ C * r ^ (-gamma)) :
    Tendsto (fun r : ℝ => r ^ d * rho r) atTop (𝓝 0) := by
  obtain ⟨C, R, hC, hR, hbound⟩ := hb
  have hpow : Tendsto (fun r : ℝ => C * r ^ (d - gamma)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hg)).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg (r ^ d * rho r))) _ hpow
  filter_upwards [eventually_ge_atTop R] with r hr
  have hrp : 0 < r := hR.trans_le hr
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hrp.le _)]
  calc
    _ ≤ r ^ d * (C * r ^ (-gamma)) :=
      mul_le_mul_of_nonneg_left (hbound r hr) (Real.rpow_nonneg hrp.le _)
    _ = C * r ^ (d - gamma) := by
      rw [show d - gamma = d + (-gamma) by ring, Real.rpow_add hrp]
      ring

private theorem signed_radialSlope_scaled_tendsto {N : ℕ} {rho : ℝ → ℝ}
    (hm : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1) * rho s) (Ioi 0)) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ) - 1) * radialSlope N rho r) atTop
      (𝓝 (-(∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s))) := by
  apply (radialMass_tendsto_total hm).neg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [radialSlope_eq_quotient hr]
  field_simp [(Real.rpow_pos_of_pos hr ((N : ℝ) - 1)).ne'] <;> ring

private theorem scaled_second_formula {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    r ^ (N : ℝ) * (-((N : ℝ) - 1) / r * radialSlope N rho r - rho r) =
      -((N : ℝ) - 1) * (r ^ ((N : ℝ) - 1) * radialSlope N rho r) - r ^ (N : ℝ) * rho r := by
  have hp : r ^ ((N : ℝ) - 1) * r = r ^ (N : ℝ) := by
    calc
      _ = r ^ ((N : ℝ) - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr, sub_add_cancel]
  rw [← hp]
  field_simp [hr.ne']

/-- The original weak convolution class acquires all three finite source
weights by its actual signed mass and flux limits. No derivative norm or
far-field coefficient is prescribed. -/
theorem ground_integral_variation_toWeightedC2 {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {sigma : ℝ} {Z : ℝ → ℝ}
    (hZ : WeightedContinuousVariation sigma Z) (hsigma : 0 ≤ sigma)
    (hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) * (sourceDensityExponent params - 1))
    (hIntegral : ∀ x : Space params.N, Z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u Z) x) :
    WeightedC2Variation ((params.N : ℝ) - 2) (evenProfile Z) := by
  let rho := signedEvenDensity params u theta Z
  have hreg := ground_integral_variation_contDiff_two hu hN ha w hp2 theta hZ hsigma hgamma hIntegral
  obtain ⟨hm, ht⟩ := signedEvenDensity_moments_integrable hu hN ha w hp2 theta hZ hsigma hgamma
  let M : ℝ := ∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s
  have hzero : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 2) * evenProfile Z r) atTop
      (𝓝 (M / ((params.N : ℝ) - 2))) := by
    apply (signed_radialPotential_scaled_tendsto hN hm ht).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [evenProfile_of_nonneg Z hr.le,
      ground_integral_variation_eq_radialPotential hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr]
  have hfirst : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) - 1) * deriv (evenProfile Z) r) atTop
      (𝓝 (-M)) := by
    apply (signed_radialSlope_scaled_tendsto hm).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [(ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv]
  have hdensity : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) * rho r) atTop (𝓝 0) := by
    apply scaled_density_tendsto_zero_of_power_tail hgamma
    obtain ⟨C, R, hC, hR, hb⟩ := signedRadialDensity_tail_bound hu hN ha w hp2 theta hZ hsigma
    refine ⟨C, R, hC.le, hR, ?_⟩
    intro r hr
    have hrp : 0 < r := hR.trans_le hr
    simpa only [rho, signedEvenDensity, abs_of_pos hrp] using hb r hr
  have hsecond : Tendsto (fun r : ℝ => r ^ (params.N : ℝ) * deriv (deriv (evenProfile Z)) r) atTop
      (𝓝 (((params.N : ℝ) - 1) * M)) := by
    have hlim := (hfirst.const_mul (-((params.N : ℝ) - 1))).sub hdensity
    simp only [neg_mul_neg, sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [(ground_integral_variation_hasDerivAt_deriv hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv,
      (ground_integral_variation_hasDerivAt hu hN ha w hp2 theta hZ hsigma hgamma hIntegral hr).deriv]
    exact (scaled_second_formula hr).symm
  have hn : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  obtain ⟨C0, hC0, hb0⟩ := weighted_bound_of_scaled_tendsto (by linarith : 0 ≤ (params.N : ℝ) - 2)
    hreg.1.continuous.continuousOn hzero
  obtain ⟨C1, hC1, hb1⟩ := weighted_bound_of_scaled_tendsto (by linarith : 0 ≤ (params.N : ℝ) - 1)
    (hreg.1.continuous_deriv (by norm_num)).continuousOn hfirst
  have hderivC1 : ContDiff ℝ 1 (deriv (evenProfile Z)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (evenProfile Z) from hreg.1)).2.2
  obtain ⟨C2, hC2, hb2⟩ := weighted_bound_of_scaled_tendsto (by linarith : 0 ≤ (params.N : ℝ))
    hderivC1.continuous_deriv_one.continuousOn hsecond
  refine ⟨hreg.1, hreg.2.1.deriv, C0 + C1 + C2, by linarith, ?_⟩
  intro r hr
  refine ⟨(hb0 r hr).trans (by linarith), ?_, ?_⟩
  · have he : ((params.N : ℝ) - 2) + 1 = (params.N : ℝ) - 1 := by ring
    rw [he]
    exact (hb1 r hr).trans (by linarith)
  · have he : ((params.N : ℝ) - 2) + 2 = (params.N : ℝ) := by ring
    rw [he]
    exact (hb2 r hr).trans (by linarith)

end TfcTf000.NewtonKernelIntegralWeights
end S06
