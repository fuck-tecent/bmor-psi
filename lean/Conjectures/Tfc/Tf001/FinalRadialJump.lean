import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.GroundBoundary
import Conjectures.Tfc.Tf001.GroundJump

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Original weak radial ground-state jump consumer

Claim TfcTf000-F023, consuming the independently authored physical shell composition.
The principal consumer assumes only the unchanged original ground state and a
weak positive-radius radial representative. Actual support, positive trace and
all sphere values come from GroundBoundary, not from boundary-data hypotheses.

The final literal wrapper also accepts the frozen RadialNonincreasingAtOrigin
predicate. This stronger all-radii predicate is not used as the original-source
proof route and does not establish radiality of arbitrary ground states.
-/

noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open TfcTf000.ShellAverages

/-- The actual S0 support/trace package feeds the separately proved original
shell composition with every full-real own-P competitor still available. -/
theorem WeakRadialWitness.jump_law_of_groundState {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    (w.innerTrace w.supportRadius) ^ (params.q - 2) =
      params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    w.innerTrace w.supportRadius = BoundaryScalar.jumpValue params.p params.q ∧
    w.innerTrace w.supportRadius =
      (params.q / 2) ^ (1 / (params.q - 2)) * BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < w.innerTrace w.supportRadius ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q)
      (w.innerTrace w.supportRadius) := by
  obtain ⟨hR, hlam, hzero, hut, hVinner, hVouter⟩ :=
    w.original_boundary_data hu.isAdmissible hu.isSolution hp2
  exact GroundJump.jump_law_of_boundary_traces hu hp2 hR hlam hzero hut hVinner hVouter rfl

/-- Actual conclusions of the original strict jump argument, including physical
support and genuine uniform traces. This predicate contains no hypotheses. -/
def OriginalJumpBoundary (params : Parameters) (u : Profile params.N) (R lam : ℝ) : Prop :=
  0 < R ∧ 0 < lam ∧
  (∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0) ∧
  UniformShellTrace (innerShell params.N R) u lam ∧
  UniformShellTrace (innerShell params.N R) (potential params u)
    (BoundaryScalar.boundaryNonlinearity params.p params.q lam) ∧
  UniformShellTrace (outerShell params.N R) (potential params u)
    (BoundaryScalar.boundaryNonlinearity params.p params.q lam) ∧
  (∀ x, ‖x‖ = R →
    potential params u x = BoundaryScalar.boundaryNonlinearity params.p params.q lam) ∧
  lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
  lam = BoundaryScalar.jumpValue params.p params.q ∧
  lam = (params.q / 2) ^ (1 / (params.q - 2)) * BoundaryScalar.lambdaStar params.p params.q ∧
  BoundaryScalar.lambdaStar params.p params.q < lam ∧
  0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam

/-- The source weak radial class yields an actual positive support radius and
positive jump value, with no origin-boundedness or boundary-data premise. -/
theorem WeakRadialWitness.original_jump_boundary {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    ∃ R lam, OriginalJumpBoundary params u R lam := by
  obtain ⟨hR, hlam, hzero, hut, hVinner, hVouter⟩ :=
    w.original_boundary_data hu.isAdmissible hu.isSolution hp2
  refine ⟨w.supportRadius, w.innerTrace w.supportRadius, ?_⟩
  exact ⟨hR, hlam, hzero, hut, hVinner, hVouter,
    w.potential_eq_on_support_sphere hu.isAdmissible hu.isSolution hp2,
    w.jump_law_of_groundState hu hp2⟩

/-- A literal wrapper bridge for the frozen all-radii predicate. The nonnegative
part of its radial representative preserves the original profile a.e. This
bridge is not used to claim an origin bound in the weak source theorem. -/
theorem exists_weakRadialWitness_of_radialNonincreasingAtOrigin {N : ℕ} {u : Profile N}
    (hr : RadialNonincreasingAtOrigin u) (hn : NonnegativeAE u) :
    Nonempty (WeakRadialWitness u) := by
  obtain ⟨f, hf, hrep⟩ := hr
  refine ⟨⟨fun r => max (f (Real.toNNReal r)) 0, ?_,
    fun r _ => le_max_right _ _, ?_⟩⟩
  · intro r s _ _ hrs
    exact max_le_max_right 0 (hf (Real.toNNReal_mono hrs))
  · filter_upwards [hrep, hn] with x hx hnonneg
    change u x = max (f (Real.toNNReal ‖x‖)) 0
    rw [norm_toNNReal, ← hx, max_eq_left hnonneg]

/-- Conditional literal wrapper for the original typed radial predicate. It
does not assert that every arbitrary original ground state has this predicate. -/
theorem original_jump_boundary_of_radialNonincreasingAtOrigin {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : 2 < params.p)
    (hr : RadialNonincreasingAtOrigin u) :
    ∃ R lam, OriginalJumpBoundary params u R lam := by
  obtain ⟨w⟩ :=
    exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr hu.isSolution.2.1
  exact w.original_jump_boundary hu hp2

end TfcTf000.RadialBoundary
