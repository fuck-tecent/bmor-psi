import Conjectures.Tfc.Tf010.NewtonInverseEquation
import Conjectures.Tfc.Tf010.NewtonPrimitive
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual compact Newton inverse at its lower source endpoint

F027 / G4b. The actual potential is C1 through the support sphere, so its
constructed inverse and inverse slope are continuous there. The actual
interior second-radius equation and right continuity of the inverse reaction
pay the right derivative at the compact endpoint. The p=2 reaction is not
required to be Lipschitz or differentiable in the time variable.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInverseEndpoint

open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonCompact
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEquation

/-- The literal inverse state, with its actual derivative as second coordinate. -/
def inverseState (params : Parameters) (u : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ × ℝ :=
  (inverseRadius params u theta t, deriv (inverseRadius params u theta) t)

/-- The source inverse vector field. Its time dependence is only the genuine
inverse reaction; uniqueness will require Lipschitz regularity in the state. -/
def inverseField (params : Parameters) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, ((params.N : ℝ) - 1) / y.1 * y.2 ^ 2 + sourceReaction params t * y.2 ^ 3)

/-- Actual C1 potential regularity pays continuity of the level speed even
at a compact boundary jump. -/
theorem ground_inverseSpeed_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseSpeed params u theta) t := by
  have hr := ground_inverseRadius_pos hu w theta ht htA
  have hc : ContinuousAt (deriv (rayPotential params u theta))
      (inverseRadius params u theta t) :=
    solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible hN ha w theta hr
  have hir := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt
  change ContinuousAt (fun s => -deriv (rayPotential params u theta)
    (inverseRadius params u theta s)) t
  exact (hc.comp hir).neg

/-- The derivative of the actual inverse is continuous throughout its
strict positive level range, including the compact boundary level. -/
theorem ground_inverseRadius_deriv_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (deriv (inverseRadius params u theta)) t := by
  have hw := ground_inverseSpeed_pos hu hN ha w theta ht htA
  have hc : ContinuousAt (fun s : ℝ => -1 / inverseSpeed params u theta s) t :=
    continuousAt_const.div (ground_inverseSpeed_continuousAt hu hN ha w theta ht htA) hw.ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds htA] with s hs hsA
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta hs hsA).deriv

/-- Actual continuity of both coordinates, with no presumed inverse-state
regularity supplied as a hypothesis. -/
theorem ground_inverseState_continuousAt {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : 0 < t) (htA : t < potential params u 0) :
    ContinuousAt (inverseState params u theta) t := by
  exact (ground_inverseRadius_hasDerivAt hu hN ha w theta ht htA).continuousAt.prodMk
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta ht htA)

/-- The literal second inverse-radius derivative has its original interior
right derivative at beta. No two-sided second derivative through the density
jump is asserted. -/
theorem ground_inverseRadius_hasDerivWithinAt_deriv_boundary
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    HasDerivWithinAt (deriv (inverseRadius params u theta))
      (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)
      (Ici (compactLevel params)) (compactLevel params) := by
  have hsl : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
  have hb0 := ground_compact_level_pos hu w hp2 theta
  have hbA := ground_compact_center_gt_level hu hN ha w hp2 theta
  have hr0 := ground_inverseRadius_pos hu w theta hb0 hbA
  have hr : Tendsto (inverseRadius params u theta) (𝓝[>] compactLevel params)
      (𝓝 (inverseRadius params u theta (compactLevel params))) :=
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hb0 hbA).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hz : Tendsto (deriv (inverseRadius params u theta)) (𝓝[>] compactLevel params)
      (𝓝 (deriv (inverseRadius params u theta) (compactLevel params))) :=
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta hb0 hbA).tendsto.mono_left
      nhdsWithin_le_nhds
  have hfc : ContinuousWithinAt (sourceReaction params) (Ici (compactLevel params))
      (compactLevel params) := by
    rw [← hsl]
    exact sourceReaction_continuousOn hu.isAdmissible _ (mem_Ici.mpr le_rfl)
  have hf : Tendsto (sourceReaction params) (𝓝[>] compactLevel params)
      (𝓝 (sourceReaction params (compactLevel params))) :=
    hfc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hG : Tendsto (fun s : ℝ => ((params.N : ℝ) - 1) / inverseRadius params u theta s *
        (deriv (inverseRadius params u theta) s) ^ 2 +
      sourceReaction params s * (deriv (inverseRadius params u theta) s) ^ 3)
      (𝓝[>] compactLevel params)
      (𝓝 (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)) :=
    ((tendsto_const_nhds.div hr hr0.ne').mul (hz.pow 2)).add (hf.mul (hz.pow 3))
  have hlim : Tendsto (deriv (deriv (inverseRadius params u theta)))
      (𝓝[>] compactLevel params)
      (𝓝 (((params.N : ℝ) - 1) / inverseRadius params u theta (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 2 +
        sourceReaction params (compactLevel params) *
          (deriv (inverseRadius params u theta) (compactLevel params)) ^ 3)) := by
    apply hG.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbA).filter_mono nhdsWithin_le_nhds] with s hs hsA
    have hs' : sourceLevel params < s := by simpa only [hsl] using (mem_Ioi.mp hs)
    exact (ground_inverseRadius_ode hu hN ha w theta hs' hsA).symm
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (s := Ioo (compactLevel params) (potential params u 0)) _
    (ground_inverseRadius_deriv_continuousAt hu hN ha w theta hb0 hbA).continuousWithinAt _ hlim
  · intro s hs
    have hs' : sourceLevel params < s := by simpa only [hsl] using hs.1
    exact (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta hs' hs.2).differentiableAt.differentiableWithinAt
  · exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hbA))

/-- The actual compact state solves G4.2 with a right derivative at the
lower endpoint and ordinary derivatives at all strictly interior levels. -/
theorem ground_inverseState_hasDerivWithinAt
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {t : ℝ} (ht : compactLevel params ≤ t)
    (htA : t < potential params u 0) :
    HasDerivWithinAt (inverseState params u theta)
      (inverseField params t (inverseState params u theta t)) (Ici t) t := by
  have ht0 := (ground_compact_level_pos hu w hp2 theta).trans_le ht
  have hr := (ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA).differentiableAt.hasDerivAt
  by_cases hbt : t = compactLevel params
  · subst t
    exact hr.hasDerivWithinAt.prodMk
      (ground_inverseRadius_hasDerivWithinAt_deriv_boundary hu hN ha w hp2 theta)
  · have hs : sourceLevel params < t := by
      simp only [sourceLevel, if_neg (not_lt_of_ge hp2)]
      exact lt_of_le_of_ne ht (Ne.symm hbt)
    exact (hr.prodMk (ground_inverseRadius_hasDerivAt_deriv hu hN ha w theta hs htA)).hasDerivWithinAt

/-- Actual state continuity on every compact level interval below the center. -/
theorem ground_inverseState_continuousOn {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) {b : ℝ} (hb : b < potential params u 0) :
    ContinuousOn (inverseState params u theta) (Icc (compactLevel params) b) := by
  intro t ht
  exact (ground_inverseState_continuousAt hu hN ha w theta
    ((ground_compact_level_pos hu w hp2 theta).trans_le ht.1) (ht.2.trans_lt hb)).continuousWithinAt

/-- G4b's actual common initial data are consequences of the shell flux.
The value of the second coordinate is not a prescribed shooting datum. -/
theorem ground_inverseState_compact_boundary {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : 2 ≤ params.p)
    (theta : UnitSphere params.N) :
    inverseState params u theta (compactLevel params) =
      (w.supportRadius, -w.supportRadius / (((params.N : ℝ) - 2) * compactLevel params)) := by
  have hb := ground_compact_boundary hu w hp2 theta
  have hb0 := ground_compact_level_pos hu w hp2 theta
  have hbA := ground_compact_center_gt_level hu hN ha w hp2 theta
  have hd := (ground_inverseRadius_hasStrictDerivAt hu hN ha w theta hb0 hbA).hasDerivAt.deriv
  rw [ground_inverseRadius_compact_boundary hu hN ha w hp2 theta] at hd
  change deriv (inverseRadius params u theta) (compactLevel params) =
    (deriv (fun r : ℝ => potential params u (r • theta.1)) w.supportRadius)⁻¹ at hd
  rw [ground_compact_boundary_flux hu hN ha w hp2 theta] at hd
  apply Prod.ext
  · exact ground_inverseRadius_compact_boundary hu hN ha w hp2 theta
  · change deriv (inverseRadius params u theta) (compactLevel params) = _
    rw [hd]
    have hm : 0 < (params.N : ℝ) - 2 := by
      have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
      exact sub_pos.mpr hNr
    field_simp [hb.1.ne', hb0.ne', hm.ne'] <;> ring

end TfcTf000.NewtonInverseEndpoint
