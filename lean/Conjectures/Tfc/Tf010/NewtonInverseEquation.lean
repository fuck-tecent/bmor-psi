import Conjectures.Tfc.Tf010.NewtonInverseRadius
import Conjectures.Tfc.Tf010.NewtonReaction
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual original Newton equations in the level variable

F027 / G2.4. Genuine inverse-radius derivatives and the actual interior
reaction ODE give the level slope, second-radius equation, and mass equation.
The mass is identified with the actual integrated original density. No
inverse ODE, prescribed inverse profile, or level differential equation is
accepted as an input to an original ground consumer.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseEquation

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadial TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonMonotonicity TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius

def inverseSpeed (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  -deriv (rayPotential params u theta) (inverseRadius params u theta t)

def inverseMass (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) * inverseSpeed params u theta t

private theorem interior_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < t ∧ 0 < inverseRadius params u theta t ∧
      (params.p < 2 ∨ inverseRadius params u theta t < w.supportRadius) := by
  by_cases hp2 : params.p < 2
  · have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA, Or.inl hp2⟩
  · have hpc := le_of_not_gt hp2
    have htc : compactLevel params < t := by simpa only [sourceLevel, if_neg hp2] using ht
    have ht0 := (ground_compact_level_pos hu w hpc theta).trans htc
    exact ⟨ht0, ground_inverseRadius_pos hu w theta ht0 htA,
      Or.inr (ground_inverseRadius_lt_support hu hN ha w hpc theta htc htA)⟩

/-- The level speed is the actual strictly positive negative ray derivative. -/
theorem ground_inverseSpeed_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseSpeed params u theta t :=
  neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta
    (ground_inverseRadius_pos hu w theta ht htA))

/-- The actual level-radius derivative is -1/w. -/
theorem ground_inverseRadius_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseRadius params u theta) (-1 / inverseSpeed params u theta t) t := by
  apply (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta ht htA).hasDerivAt.congr_deriv
  simp only [inverseSpeed, div_neg, neg_div, one_div, neg_neg]

/-- Differentiate the genuine level speed using the actual original
interior equation and the already constructed inverse radius. -/
theorem ground_inverseSpeed_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseSpeed params u theta)
      (((params.N : ℝ) - 1) / inverseRadius params u theta t -
        sourceReaction params t / inverseSpeed params u theta t) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hd := ground_hasDerivAt_deriv_reaction hu hN ha w theta hi.2.1 hi.2.2
  have hir := ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA
  have heq : potential params u (inverseRadius params u theta t • theta.1) = t :=
    (ground_inverseRadius_mem_and_right hu w theta hi.1 htA.le).2
  have hn : deriv (rayPotential params u theta) (inverseRadius params u theta t) < 0 :=
    ground_potential_deriv_neg hu hN ha w theta hi.2.1
  apply (hd.neg.comp t hir).congr_deriv
  change -(-((params.N : ℝ) - 1) / inverseRadius params u theta t *
      deriv (rayPotential params u theta) (inverseRadius params u theta t) -
      sourceReaction params (potential params u (inverseRadius params u theta t • theta.1))) *
      (-1 / inverseSpeed params u theta t) = _
  rw [heq]
  simp only [inverseSpeed]
  field_simp [hn.ne, hi.2.1.ne'] <;> ring

/-- The literal constructed inverse has the genuine second derivative
specified by the source inverse ODE, at every actual interior level. -/
theorem ground_inverseRadius_hasDerivAt_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (deriv (inverseRadius params u theta))
      (((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have hg := (hasDerivAt_const t (-1 : ℝ)).div
    (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA) hw.ne'
  have hc :
      (0 * inverseSpeed params u theta t - (-1) *
        (((params.N : ℝ) - 1) / inverseRadius params u theta t -
          sourceReaction params t / inverseSpeed params u theta t)) /
          (inverseSpeed params u theta t) ^ 2 =
      ((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3 := by
    rw [(ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA).deriv]
    field_simp [hw.ne', hi.2.1.ne'] <;> ring
  apply (hg.congr_deriv hc).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hi.1, Iio_mem_nhds htA] with s hs hsA
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta (mem_Ioi.mp hs) (mem_Iio.mp hsA)).deriv

/-- The source inverse second-radius equation is a conclusion for the actual
original ground potential, not an abstract shooting-class premise. -/
theorem ground_inverseRadius_ode {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    deriv (deriv (inverseRadius params u theta)) t =
      ((params.N : ℝ) - 1) / inverseRadius params u theta t *
          (deriv (inverseRadius params u theta) t) ^ 2 +
        sourceReaction params t * (deriv (inverseRadius params u theta) t) ^ 3 :=
  (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta ht htA).deriv

/-- The level mass is the actual integrated original radial density. -/
theorem ground_inverseMass_eq_actualMass {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    inverseMass params u theta t =
      radialMass params.N (fun s => |w.radial s| ^ params.p) (inverseRadius params u theta t) := by
  have hr := ground_inverseRadius_pos hu w theta ht htA
  change (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
    -deriv (fun r : ℝ => potential params u (r • theta.1)) (inverseRadius params u theta t) = _
  rw [solution_potential_deriv hu.isSolution hu.isAdmissible hN ha w theta hr]
  field_simp [(Real.rpow_pos_of_pos hr ((params.N : ℝ) - 1)).ne'] <;> ring

/-- Positivity of the original integrated mass in the actual level variable. -/
theorem ground_inverseMass_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    0 < inverseMass params u theta t := by
  rw [ground_inverseMass_eq_actualMass hu hN ha w theta ht htA]
  exact ground_radialMass_pos hu hN w (ground_inverseRadius_pos hu w theta ht htA)

/-- The actual source mass satisfies the G2.4 level differential equation. -/
theorem ground_inverseMass_hasDerivAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (inverseMass params u theta)
      (-sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
        inverseMass params u theta t) t := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hw := ground_inverseSpeed_pos hu hN ha w theta hi.1 htA
  have hr := ground_inverseRadius_hasDerivAt hu hN ha w theta hi.1 htA
  have hp := hr.rpow_const (p := (params.N : ℝ) - 1) (Or.inl hi.2.1.ne')
  apply (hp.mul (ground_inverseSpeed_hasDerivAt hu hN ha w theta ht htA)).congr_deriv
  change ((-1 / inverseSpeed params u theta t) * ((params.N : ℝ) - 1) *
      (inverseRadius params u theta t) ^ (((params.N : ℝ) - 1) - 1)) * inverseSpeed params u theta t +
      (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
        (((params.N : ℝ) - 1) / inverseRadius params u theta t -
          sourceReaction params t / inverseSpeed params u theta t) = _
  rw [Real.rpow_sub hi.2.1, Real.rpow_one]
  simp only [inverseMass]
  field_simp [hw.ne', hi.2.1.ne'] <;> ring

/-- The exact logarithmic mass derivative used in G2.4. -/
theorem ground_inverseMass_log_deriv {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    deriv (inverseMass params u theta) t / inverseMass params u theta t =
      -sourceReaction params t / (inverseSpeed params u theta t) ^ 2 := by
  have hi := interior_inputs hu hN ha w theta ht htA
  have hm := ground_inverseMass_pos hu hN ha w theta hi.1 htA
  rw [(ground_inverseMass_hasDerivAt hu hN ha w theta ht htA).deriv]
  exact mul_div_cancel_right₀ _ hm.ne'

end TfcTf000.NewtonInverseEquation
