import Mathlib.Tactic.Ring
import Conjectures.Tfc.Tf001.FinalRadialJump
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Conjectures.Tfc.Tf008.Pack19

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The concrete interior trial is legal in the original L2 intersection Lq domain

F040, original Section 6. The density perturbation has its actual positive
range on a proved scalar neighborhood. Its literal 1/p root is measurable,
bounded on the same finite ball and zero outside. Direct domination pays
all Lr memberships, without using a Banach Lm argument when 2/p<1. The
original p-th density, L2 moment, critical L2p moment and Gamma interaction
are identified with their actual density quantities. Neither admissibility
nor the density/root relation is supplied as a target premise.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def trialRoot (N : ℕ) (p t : ℝ) : Profile N :=
  absPow p⁻¹ (perturbedBall N t)

/-- The actual positive range is proved only on the ball; the density is
identically zero on its exterior. This distinction is needed for m<1. -/
theorem perturbedBall_positive_range {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2)
    {x : Space N} (hx : x ∈ volumeOneBall N) :
    1 / 2 ≤ perturbedBall N t x ∧ perturbedBall N t x ≤ 3 / 2 := by
  have hproduct : |t * interiorPerturbation N x| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (interiorPerturbation_abs_le hN x) (abs_nonneg t)).trans ht
  have hb : ballTrial N x = 1 := by
    simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
      (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
  simp only [perturbedBall, Pi.add_apply, P2Mass.amplitude, hb]
  constructor <;> linarith [(abs_le.mp hproduct).1, (abs_le.mp hproduct).2]

theorem perturbedBall_integral_one {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (∫ x, perturbedBall N t x ∂lebesgue N) = 1 := by
  change (∫ x, ballTrial N x + t * interiorPerturbation N x ∂lebesgue N) = 1
  rw [integral_add (ballTrial_integrable N) ((interiorPerturbation_integrable N).const_mul t),
    integral_const_mul, interiorPerturbation_integral_zero hN, mul_zero, add_zero]
  have h := scaledBall_integral hN (by norm_num : (0 : ℝ) < 1)
  simpa only [scaledBall, one_mul, ballTrial, one_pow] using h

theorem trialRoot_measurable (N : ℕ) (p t : ℝ) : Measurable (trialRoot N p t) :=
  ((measurable_abs.comp (perturbedBall_measurable N t)).pow_const p⁻¹)

/-- The explicit original root is controlled by a constant times the actual
finite-volume ball indicator. This pays Lr membership also for r<1. -/
theorem trialRoot_memLp {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) (r : ℝ≥0∞) :
    MemLp (trialRoot N p t) r (lebesgue N) := by
  let D : ℝ := (2 : ℝ) ^ p⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (by norm_num) _
  apply ((ballTrial_memLp N r).const_mul D).mono'
    (trialRoot_measurable N p t).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ volumeOneBall N
  · have hb : ballTrial N x = 1 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_mem hx (fun _ : Space N => (1 : ℝ)))
    have hr := perturbedBall_bounds hN ht x
    have habs : |perturbedBall N t x| ≤ 2 := by rw [abs_of_nonneg hr.1]; linarith
    have hpow := Real.rpow_le_rpow (abs_nonneg (perturbedBall N t x)) habs (inv_pos.mpr hp).le
    simpa only [P2Mass.amplitude, trialRoot, absPow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _), hb, mul_one, D] using hpow
  · have hn : unitRadius N ≤ ‖x‖ := by
      simpa only [volumeOneBall, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hz := perturbedBall_zero_outside t hn
    have hb : ballTrial N x = 0 := by
      simpa only [ballTrial, TfcTf000.ballIndicator, volumeOneBall] using
        (indicator_of_notMem hx (fun _ : Space N => (1 : ℝ)))
    simp only [trialRoot, absPow, hz, abs_zero, Real.zero_rpow (inv_pos.mpr hp).ne',
      norm_zero, P2Mass.amplitude, hb, mul_zero, le_refl]

theorem trialRoot_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (hp : 0 < params.p) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    AdmissibleFunction params (trialRoot params.N params.p t) :=
  ⟨trialRoot_memLp hN hp ht 2, trialRoot_memLp hN hp ht (ENNReal.ofReal params.q)⟩

theorem trialRoot_nonnegative (N : ℕ) (p t : ℝ) (x : Space N) :
    0 ≤ trialRoot N p t x := Real.rpow_nonneg (abs_nonneg _) _

/-- The original p-th density is exactly the concrete positive perturbation. -/
theorem trialRoot_density {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    absPow (N := N) p (trialRoot N p t) = perturbedBall N t := by
  funext x
  have hnn := (perturbedBall_bounds hN ht x).1
  dsimp only [trialRoot, absPow]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
    ← Real.rpow_mul (abs_nonneg (perturbedBall N t x)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one, abs_of_nonneg hnn]

theorem trialRoot_nonzero {N : ℕ} (hN : 1 ≤ N) {p t : ℝ} (hp : 0 < p)
    (ht : |t| * interiorPerturbationBound N ≤ 1 / 2) :
    NonzeroAE (trialRoot N p t) := by
  intro hz
  have hrho : perturbedBall N t =ᵐ[lebesgue N] (0 : Profile N) := by
    filter_upwards [hz] with x hx
    have hd := congrFun (trialRoot_density hN hp ht) x
    change |trialRoot N p t x| ^ p = perturbedBall N t x at hd
    have hx0 : trialRoot N p t x = 0 := hx
    rw [hx0, abs_zero, Real.zero_rpow hp.ne'] at hd
    exact hd.symm
  have hzero : (∫ x, perturbedBall N t x ∂lebesgue N) = 0 := integral_eq_zero_of_ae hrho
  rw [perturbedBall_integral_one hN t] at hzero
  norm_num at hzero

theorem trialRoot_massL2 {N : ℕ} (p t : ℝ) :
    massL2 (trialRoot N p t) = localLq (2 / p) (perturbedBall N t) := by
  unfold massL2 localLq trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ 2 = abs (perturbedBall N t x) ^ (2 / p)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    congr 1
    ring

theorem trialRoot_critical_localLq {N : ℕ} {p t : ℝ} (hp : 0 < p) :
    localLq (2 * p) (trialRoot N p t) = massL2 (perturbedBall N t) := by
  unfold localLq massL2 trialRoot absPow
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change abs (abs (perturbedBall N t x) ^ p⁻¹) ^ (2 * p) = abs (perturbedBall N t x) ^ 2
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (perturbedBall N t x)) _),
      ← Real.rpow_mul (abs_nonneg (perturbedBall N t x))]
    have hexp : p⁻¹ * (2 * p) = (2 : ℝ) := by field_simp [hp.ne']
    rw [hexp, Real.rpow_two]

/-- The literal original Gamma interaction, after paid root admissibility,
is the actual signed-density pair quantity used by the fixed trial expansion. -/
theorem trialRoot_interaction {params : Parameters} (hparams : params.IsAdmissible)
    {t : ℝ} (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    interaction params (trialRoot params.N params.p t) =
      pairEnergy (rieszKernel params.N params.alpha)
        (perturbedBall params.N t) (perturbedBall params.N t) := by
  have hv := trialRoot_admissible hparams.1 hparams.p_pos ht
  have h := interaction_eq_pairEnergy hparams hv
  rw [trialRoot_density hparams.1 hparams.p_pos ht] at h
  exact h

/-- The concrete trial is transported by the already proved ORIGINAL
two-moment normalization and all-real own-P comparison. No constraint,
restoration or admissibility of this profile is supplied as a premise. -/
theorem trialRoot_normalized_comparison {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {t : ℝ}
    (ht : |t| * interiorPerturbationBound params.N ≤ 1 / 2) :
    let v := normalizedProfile params (trialRoot params.N params.p t)
    AdmissibleFunction params v ∧ NonzeroAE v ∧ massL2 v = 1 ∧
      localLq params.q v = 1 ∧
      interaction params v ≤ interaction params (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have hv := trialRoot_admissible hp.1 hp.p_pos ht
  have hn := trialRoot_nonzero hp.1 hp.p_pos ht
  have hA := normalizedProfile_massL2 hp hv hn
  have hB := normalizedProfile_localLq hp hv hn
  have hnorm := normalizedProfile_admissible hp hv hn
  exact ⟨hnorm, normalizedProfile_nonzero hp hv hn, hA, hB,
    ground_normalized_interaction_ge hu hnorm hA hB⟩

end TfcTf000.AlphaZero
end S01

section S02
/-!
# The actual original compact Newton exterior and boundary flux

F027 / G1.7. Frozen original support and trace theorems determine the support
radius and common level (one at p=2, the exact jump branch level at p>2).
The literal Newton integral then gives the exterior power law and boundary
flux. Strict decrease pays the center/interior level inequalities. None of
these boundary data or exterior identities is an assumption of the consumers.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCompact

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonMonotonicity
open TfcTf000.OriginalPositiveInverse TfcTf000.BoundaryScalar

/-- The fixed source compact level, determined only by the original p and q. -/
def compactLevel (params : Parameters) : ℝ :=
  if params.p = 2 then 1 else boundaryNonlinearity params.p params.q (jumpValue params.p params.q)

/-- Literal zero density outside a radius makes its actual Newton tail zero. -/
theorem radialTail_eq_zero_of_zero_outside {rho : ℝ → ℝ} {R r : ℝ}
    (hz : ∀ s > R, rho s = 0) (hRr : R ≤ r) : radialTail rho r = 0 := by
  rw [radialTail]
  calc
    _ = ∫ s in Ioi r, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [hz s (hRr.trans_lt hs), mul_zero]
    _ = _ := integral_zero ℝ ℝ

/-- Outside the actual density support, the integrated mass equals the
boundary mass. An arbitrary density value at the boundary is not used. -/
theorem radialMass_eq_of_zero_outside {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {R r : ℝ} (hR : 0 < R) (hz : ∀ s > R, rho s = 0) (hRr : R ≤ r) :
    radialMass N rho r = radialMass N rho R := by
  have hI : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (hmass.mono_set Ioc_subset_Ioi_self)
  have hsub : Ioc R r ⊆ Ioi (0 : ℝ) := fun s hs => hR.trans hs.1
  have hIR : IntervalIntegrable (fun s => s ^ ((N : ℝ) - 1) * rho s) volume R r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hRr).2 (hmass.mono_set hsub)
  have hzero : (∫ s in R..r, s ^ ((N : ℝ) - 1) * rho s) = 0 := by
    rw [intervalIntegral.integral_of_le hRr]
    calc
      _ = ∫ s in Ioc R r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        dsimp only
        rw [hz s hs.1, mul_zero]
      _ = _ := integral_zero ℝ ℝ
  simp only [radialMass]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI hIR, hzero, add_zero]

private theorem support_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) :
    0 < w.supportRadius ∧
      (∀ s > w.supportRadius, |w.radial s| ^ params.p = 0) ∧
      (∀ x : Space params.N, ‖x‖ = w.supportRadius →
        potential params u x = compactLevel params) := by
  have hp := hu.isAdmissible
  rcases eq_or_lt_of_le hp2 with heq | hgt
  · have hpEq : params.p = 2 := heq.symm
    have hs := ground_support_p_eq_two w hu hpEq
    refine ⟨hs.1, ?_, ?_⟩
    · intro s hsR
      rw [hs.2.2.1 s hsR, abs_zero]
      exact Real.zero_rpow hp.p_pos.ne'
    · intro x hx
      simpa only [compactLevel, if_pos hpEq] using hs.2.2.2.2.2 x hx
  · refine ⟨w.supportRadius_pos hp hu.isSolution hgt, ?_, ?_⟩
    · intro s hsR
      rw [w.radial_zero_outside hp hu.isSolution hgt hsR, abs_zero]
      exact Real.zero_rpow hp.p_pos.ne'
    · intro x hx
      rw [compactLevel, if_neg (ne_of_gt hgt)]
      have heq := w.potential_eq_on_support_sphere hp hu.isSolution hgt x hx
      rw [(w.jump_law_of_groundState hu hgt).2.1] at heq
      exact heq

/-- The source compact radius and boundary level are actual consequences of
the unchanged original ground class, not supplied Newton boundary data. -/
theorem ground_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) (theta : UnitSphere params.N) :
    0 < w.supportRadius ∧
      potential params u (w.supportRadius • theta.1) = compactLevel params := by
  have hs := support_inputs hu w hp2
  exact ⟨hs.1, hs.2.2 _ (norm_positive_smul_sphere theta hs.1)⟩

private theorem compactLevel_eq_mass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    compactLevel params =
      w.supportRadius ^ (2 - (params.N : ℝ)) *
        radialMass params.N (fun s => |w.radial s| ^ params.p) w.supportRadius /
          ((params.N : ℝ) - 2) := by
  have hs := support_inputs hu w hp2
  have hx : w.supportRadius • theta.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere theta hs.1]
    exact hs.1)
  calc
    _ = potential params u (w.supportRadius • theta.1) :=
      (hs.2.2 _ (norm_positive_smul_sphere theta hs.1)).symm
    _ = radialPotential params.N (fun s => |w.radial s| ^ params.p) w.supportRadius := by
      rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
        norm_positive_smul_sphere theta hs.1]
    _ = _ := by
      rw [radialPotential, radialTail_eq_zero_of_zero_outside hs.2.1 le_rfl, add_zero]

/-- G1.7 at every exterior radius, including the support sphere itself, for
the literal original Gamma potential and the exact source fixed level. -/
theorem ground_compact_exterior {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hRr : w.supportRadius ≤ r) :
    potential params u (r • theta.1) =
      compactLevel params * (w.supportRadius / r) ^ ((params.N : ℝ) - 2) := by
  have hs := support_inputs hu w hp2
  have hr : 0 < r := hs.1.trans_le hRr
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_positive_smul_sphere theta hr]
    exact hr)
  have hmu := radialMass_eq_of_zero_outside
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hs.1 hs.2.1 hRr
  have he : 2 - (params.N : ℝ) = -((params.N : ℝ) - 2) := by ring
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
    norm_positive_smul_sphere theta hr, radialPotential, hmu,
    radialTail_eq_zero_of_zero_outside hs.2.1 hRr, add_zero,
    compactLevel_eq_mass hu hN ha w hp2 theta, Real.div_rpow hs.1.le hr.le, he,
    Real.rpow_neg hr.le, Real.rpow_neg hs.1.le]
  field_simp [(Real.rpow_pos_of_pos hs.1 ((params.N : ℝ) - 2)).ne',
    (Real.rpow_pos_of_pos hr ((params.N : ℝ) - 2)).ne', (sub_pos.mpr hNr).ne'] <;> ring

/-- The actual derivative at the support sphere has the source boundary flux,
even at the p>2 jump; it is not a boundary-value premise. -/
theorem ground_compact_boundary_flux {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    deriv (fun t : ℝ => potential params u (t • theta.1)) w.supportRadius =
      -((params.N : ℝ) - 2) * compactLevel params / w.supportRadius := by
  have hR := (support_inputs hu w hp2).1
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hpow : w.supportRadius ^ (2 - (params.N : ℝ)) / w.supportRadius =
      w.supportRadius ^ (1 - (params.N : ℝ)) := by
    have he : (2 - (params.N : ℝ)) - 1 = 1 - (params.N : ℝ) := by ring
    simpa only [Real.rpow_one, he] using
      (Real.rpow_sub hR (2 - (params.N : ℝ)) 1).symm
  rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hR).deriv,
    radialSlope, compactLevel_eq_mass hu hN ha w hp2 theta, ← hpow]
  field_simp [hR.ne', (sub_pos.mpr hNr).ne'] <;> ring

/-- The actual common compact boundary level is strictly positive. -/
theorem ground_compact_level_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (hp2 : 2 ≤ params.p) (theta : UnitSphere params.N) : 0 < compactLevel params := by
  rw [← (ground_compact_boundary hu w hp2 theta).2]
  exact hu.isSolution.potential_pos hu.isAdmissible _

/-- Strict decrease pays the center height condition of the actual compact
source class, with its exact fixed boundary level. -/
theorem ground_compact_center_gt_level {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) : compactLevel params < potential params u 0 := by
  have hb := ground_compact_boundary hu w hp2 theta
  rw [← hb.2]
  exact ground_potential_center_gt hu hN ha w theta hb.1

/-- Every actual positive interior radius has potential strictly above the
fixed compact level. This is a conclusion, not an interior class hypothesis. -/
theorem ground_compact_potential_gt_level {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    compactLevel params < potential params u (r • theta.1) := by
  have hb := ground_compact_boundary hu w hp2 theta
  rw [← hb.2]
  exact (ground_potential_strictAntiOn hu hN ha w theta) hr.le hb.1.le hrR

end TfcTf000.NewtonCompact
end S02

section S03
/-!
# Actual joint gradient energy near the boundary on bounded spatial sets

F044 / TF006. The explicit kernel rows are jointly measurable. Their
already proved finite positive-height rows identify the literal spatial
and height derivatives. The actual original-ground height majorant then
pays the joint integral on every closed spatial ball and 0 < y <= 1.
Spatial infinity, large heights and full weighted energy are separate.
-/

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- The actual squared derivatives, with the source extension weight. -/
def weightedGradientEnergyDensity {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => rieszExtension alpha rho x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => rieszExtension alpha rho p.1 y) p.2‖ ^ 2)

theorem weightedGradientEnergyDensity_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 ≤ weightedGradientEnergyDensity alpha rho (x, y) := by
  exact mul_nonneg (Real.rpow_nonneg hy.le _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem joint_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

/-- Joint measurability of the literal derivatives on any positive-height measurable set.
The explicit row integrals are finite before they are substituted for derivatives. -/
theorem weightedGradientEnergyDensity_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho)
    (mu : Measure (Space N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable (weightedGradientEnergyDensity alpha rho)
      (mu.prod (volume.restrict T)) := by
  obtain ⟨hG, hD⟩ := joint_gradient_rows_stronglyMeasurable alpha hrhoC
  have hJ : Measurable (fun p : Space N × ℝ =>
      p.2 ^ (1 - alpha) *
        (‖∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N‖ ^ 2 +
          ‖∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N‖ ^ 2)) :=
    (measurable_snd.pow_const (1 - alpha)).mul
      ((hG.norm.measurable.pow_const (2 : ℕ)).add
        (hD.norm.measurable.pow_const (2 : ℕ)))
  have hAE : ∀ᵐ p : Space N × ℝ ∂mu.prod (volume.restrict T), p.2 ∈ T :=
    (Measure.ae_prod_iff_ae_ae (hT.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem hT)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedGradientEnergyDensity,
    rieszExtension_fderiv_spatial ha haN hrho p.1 (hTpos p.2 hp),
    rieszExtension_deriv_height ha haN hrho p.1 (hTpos p.2 hp)]

theorem ground_weightedGradientEnergyDensity_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (mu : Measure (Space params.N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (mu.prod (volume.restrict T)) :=
  weightedGradientEnergyDensity_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) mu hT hTpos

/-- Every original ground has finite joint near-boundary gradient energy on each spatial ball. -/
theorem ground_weightedGradientEnergy_near_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (R : ℝ) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨b, hbI, hb0, hb⟩ := ground_weighted_gradient_near_majorant hp w hu
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu (T := Ioc (0 : ℝ) 1)
    measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  apply (hbI.comp_snd mu).mono' hM
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha
      (plasmaDensity (params := params) w) p.1 (mem_Ioc.mp hp).1)]
  exact hb p.1 p.2 hp

end TfcTf000.P2Fractional
end S03
