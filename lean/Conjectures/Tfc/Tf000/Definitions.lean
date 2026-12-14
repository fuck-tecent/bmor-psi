import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original fixed-coefficient Thomas--Fermi--Choquard definitions

Source: Greco--Huang--Liu--Moroz, JLMS 111 (2025), e70115,
pp. 2--5, in particular (TF), (1.4), (1.5), and (1.8).
The original run contract is
`runs/rigorous-open-math-research/R-20260910-tfc-newton-boundary/problem_contract.md`.

All measures below are the canonical Euclidean Lebesgue measure. Functions are
real representatives, with nonzero, nonnegative, equation, and equivalence
conditions interpreted almost everywhere. Competitors are all real L2 / Lq
functions on their own Pohozaev manifold, with no prescribed mass or additional
regularity restriction.

Mathlib's real Bochner integral is totalized. The HLS/interpolation/finiteness
bridge needed to identify these real integral expressions with the source's
finite energy on the full admissible domain is an explicit open proposition,
`AdmissibleInteractionFiniteness`, not a hypothesis added to the competitor
definition or an asserted theorem. Declaring ground states asserts no existence.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace TfcTf000

/-- The original ambient Euclidean space, equipped with its usual Euclidean norm. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A real-valued representative of an Lp equivalence class. -/
abbrev Profile (N : ℕ) := Space N → ℝ

/-- Canonical Euclidean Lebesgue measure, with orthonormal unit cells of measure one. -/
def lebesgue (N : ℕ) : Measure (Space N) := volume

/-- The measure is the image of the product of one-dimensional Lebesgue measures
under the coordinate identification with Euclidean space. -/
theorem lebesgue_eq_map_coordinate_volume (N : ℕ) :
    lebesgue N = Measure.map (WithLp.toLp 2) (volume : Measure (Fin N → ℝ)) := by
  exact (PiLp.volume_preserving_toLp (Fin N)).map_eq.symm

/-- Parameters are fixed before any quantification over ground states. -/
structure Parameters where
  N : ℕ
  alpha : ℝ
  p : ℝ
  q : ℝ

/-- The strict parameter domain of the original problem contract. -/
def Parameters.IsAdmissible (params : Parameters) : Prop :=
  1 ≤ params.N ∧
    0 < params.alpha ∧ params.alpha < (params.N : ℝ) ∧
    ((params.N : ℝ) + params.alpha) / (params.N : ℝ) < params.p ∧
    2 * (params.N : ℝ) * params.p / ((params.N : ℝ) + params.alpha) < params.q

/-- The original Gamma-normalized Riesz constant. -/
def rieszConstant (N : ℕ) (alpha : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - alpha) / 2) /
    (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ alpha * Real.Gamma (alpha / 2))

/-- A representative of the Riesz kernel with an explicitly chosen value at its
singular point. The source specifies the displayed expression away from zero. -/
def rieszKernelWithOrigin (N : ℕ) (alpha originValue : ℝ) (x : Space N) : ℝ :=
  if x = 0 then originValue else rieszConstant N alpha * ‖x‖ ^ (alpha - (N : ℝ))

/-- We use value zero at the kernel's singular point. -/
def rieszKernel (N : ℕ) (alpha : ℝ) (x : Space N) : ℝ :=
  rieszKernelWithOrigin N alpha 0 x

@[simp] theorem rieszKernel_zero (N : ℕ) (alpha : ℝ) :
    rieszKernel N alpha 0 = 0 := by
  simp [rieszKernel, rieszKernelWithOrigin]

theorem rieszKernel_eq_of_ne_zero (N : ℕ) (alpha : ℝ) {x : Space N} (hx : x ≠ 0) :
    rieszKernel N alpha x = rieszConstant N alpha * ‖x‖ ^ (alpha - (N : ℝ)) := by
  simp [rieszKernel, rieszKernelWithOrigin, hx]

/-- In positive dimension a singleton is a Lebesgue null set; changing the
kernel's origin value therefore does not change its almost-everywhere class. -/
theorem rieszKernelWithOrigin_ae_eq (N : ℕ) (hN : 0 < N) (alpha c d : ℝ) :
    rieszKernelWithOrigin N alpha c =ᵐ[lebesgue N] rieszKernelWithOrigin N alpha d := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  filter_upwards [h] with x hx
  simp [rieszKernelWithOrigin, hx]

/-- Real powers of the absolute value are used for every real competitor. -/
def absPow {N : ℕ} (r : ℝ) (u : Profile N) (x : Space N) : ℝ := |u x| ^ r

/-- The original Riesz convolution with |u|^p, as a real Bochner integral. -/
def potential (params : Parameters) (u : Profile params.N) (x : Space params.N) : ℝ :=
  ∫ y, rieszKernel params.N params.alpha (x - y) * absPow params.p u y ∂lebesgue params.N

/-- The singular point in each convolution integral is the singleton {x}.
Replacing its kernel value has no effect, even before finiteness is established. -/
theorem potential_origin_value_irrelevant (params : Parameters) (hN : 0 < params.N)
    (u : Profile params.N) (x : Space params.N) (c : ℝ) :
    potential params u x =
      ∫ y, rieszKernelWithOrigin params.N params.alpha c (x - y) *
        absPow params.p u y ∂lebesgue params.N := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hN⟩⟩
  have h : ∀ᵐ y ∂lebesgue params.N, y ≠ x := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne x
  apply integral_congr_ae
  filter_upwards [h] with y hy
  have hxy : x - y ≠ 0 := by
    intro hxy
    exact hy (sub_eq_zero.mp hxy).symm
  simp [rieszKernel, rieszKernelWithOrigin, hxy]

/-- A(u), with the source's absolute value convention for real competitors. -/
def massL2 {N : ℕ} (u : Profile N) : ℝ := ∫ x, |u x| ^ 2 ∂lebesgue N

/-- B(u), for the fixed real exponent q. -/
def localLq {N : ℕ} (q : ℝ) (u : Profile N) : ℝ :=
  ∫ x, absPow q u x ∂lebesgue N

/-- D(u), in the potential-times-density expression of the original contract. -/
def interaction (params : Parameters) (u : Profile params.N) : ℝ :=
  ∫ x, potential params u x * absPow params.p u x ∂lebesgue params.N

/-- A(u)/2 + B(u)/q, the common local part of energy and Pohozaev. -/
def localEnergy (params : Parameters) (u : Profile params.N) : ℝ :=
  massL2 u / 2 + localLq params.q u / params.q

/-- Original energy, without a gradient term or a mass constraint. -/
def energy (params : Parameters) (u : Profile params.N) : ℝ :=
  localEnergy params u - interaction params u / (2 * params.p)

/-- Original Pohozaev functional, evaluated on the function itself. -/
def pohozaev (params : Parameters) (u : Profile params.N) : ℝ :=
  (params.N : ℝ) * massL2 u / 2 + (params.N : ℝ) * localLq params.q u / params.q -
    ((params.N : ℝ) + params.alpha) * interaction params u / (2 * params.p)

theorem energy_eq_localEnergy (params : Parameters) (u : Profile params.N) :
    energy params u = localEnergy params u - interaction params u / (2 * params.p) := rfl

theorem pohozaev_eq_localEnergy (params : Parameters) (u : Profile params.N) :
    pohozaev params u = (params.N : ℝ) * localEnergy params u -
      ((params.N : ℝ) + params.alpha) * interaction params u / (2 * params.p) := by
  unfold pohozaev localEnergy
  ring

/-- Exactly real L2 intersection Lq, with the measure given explicitly. -/
def AdmissibleFunction (params : Parameters) (u : Profile params.N) : Prop :=
  MemLp u 2 (lebesgue params.N) ∧ MemLp u (ENNReal.ofReal params.q) (lebesgue params.N)

def NonnegativeAE {N : ℕ} (u : Profile N) : Prop := ∀ᵐ x ∂lebesgue N, 0 ≤ u x

/-- Nonzero in the Lp almost-everywhere quotient, not merely at one point. -/
def NonzeroAE {N : ℕ} (u : Profile N) : Prop := ¬ u =ᵐ[lebesgue N] 0

/-- The fixed-coefficient original equation for nonnegative representatives.
Nonnegativity is supplied separately by `IsSolution`; no Laplacian occurs. -/
def SatisfiesEquation (params : Parameters) (u : Profile params.N) : Prop :=
  ∀ᵐ x ∂lebesgue params.N,
    u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1)

/-- The original nonnegative, nonzero L2 / Lq solution class. -/
def IsSolution (params : Parameters) (u : Profile params.N) : Prop :=
  AdmissibleFunction params u ∧ NonnegativeAE u ∧ NonzeroAE u ∧ SatisfiesEquation params u

/-- The FULL REAL Pohozaev manifold. No sign, H1, fixed-mass, radial, or
extra interaction-finiteness restriction is imposed on a competitor. -/
def IsPohozaevCompetitor (params : Parameters) (w : Profile params.N) : Prop :=
  AdmissibleFunction params w ∧ NonzeroAE w ∧ pohozaev params w = 0

/-- A global original ground state: a nonnegative solution belonging to its
own Pohozaev manifold and minimizing over EVERY real competitor in that manifold.
Parameter admissibility is part of the original problem's fixed domain. -/
def IsGroundState (params : Parameters) (u : Profile params.N) : Prop :=
  params.IsAdmissible ∧ IsSolution params u ∧ IsPohozaevCompetitor params u ∧
    ∀ w : Profile params.N, IsPohozaevCompetitor params w → energy params u ≤ energy params w

theorem IsGroundState.isAdmissible {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) : params.IsAdmissible := h.1

theorem IsGroundState.isSolution {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) : IsSolution params u := h.2.1

theorem IsGroundState.isPohozaevCompetitor {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) : IsPohozaevCompetitor params u := h.2.2.1

theorem IsGroundState.minimizes {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) (w : Profile params.N) (hw : IsPohozaevCompetitor params w) :
    energy params u ≤ energy params w := h.2.2.2 w hw

/-- Translation is the only equivalence allowed by the original fixed coefficients. -/
def translate {N : ℕ} (a : Space N) (u : Profile N) : Profile N := fun x => u (x - a)

def TranslationEquivalent {N : ℕ} (u v : Profile N) : Prop :=
  ∃ a : Space N, u =ᵐ[lebesgue N] translate a v

theorem TranslationEquivalent.refl {N : ℕ} (u : Profile N) : TranslationEquivalent u u := by
  refine ⟨0, Filter.Eventually.of_forall ?_⟩
  intro x
  exact (congrArg u (sub_zero x)).symm

/-- Radial at the origin means an a.e. radial representative, with a nonnegative
radius argument; this adds no pointwise regularity condition. -/
def RadialAtOrigin {N : ℕ} (u : Profile N) : Prop :=
  ∃ f : ℝ≥0 → ℝ, u =ᵐ[lebesgue N] fun x => f ‖x‖₊

/-- An a.e. radial representative whose profile is nonincreasing for all radii. -/
def RadialNonincreasingAtOrigin {N : ℕ} (u : Profile N) : Prop :=
  ∃ f : ℝ≥0 → ℝ, Antitone f ∧ u =ᵐ[lebesgue N] fun x => f ‖x‖₊

theorem RadialNonincreasingAtOrigin.radial {N : ℕ} {u : Profile N}
    (h : RadialNonincreasingAtOrigin u) : RadialAtOrigin u :=
  ⟨h.choose, h.choose_spec.2⟩

/-- The exact fixed-parameter U-GLOBAL target; this definition proves nothing. -/
def GroundStateUniqueness (params : Parameters) : Prop :=
  ∀ u v : Profile params.N, IsGroundState params u → IsGroundState params v →
    TranslationEquivalent u v

/-- U-RADIAL fixes the same center and concludes a.e. equality, without dilation. -/
def RadialGroundStateUniqueness (params : Parameters) : Prop :=
  ∀ u v : Profile params.N, IsGroundState params u → IsGroundState params v →
    RadialNonincreasingAtOrigin u → RadialNonincreasingAtOrigin v →
      u =ᵐ[lebesgue params.N] v

/-- U-SYMMETRY quantifies over every ground state, not only a chosen minimizer. -/
def EveryGroundStateHasRadialTranslation (params : Parameters) : Prop :=
  ∀ u : Profile params.N, IsGroundState params u →
    ∃ a : Space params.N, RadialNonincreasingAtOrigin (translate a u)

/-- Analytic well-definedness of the convolution and interaction on a profile.
This predicate is deliberately NOT part of `AdmissibleFunction` or the
Pohozaev competitor definition. -/
def InteractionWellDefined (params : Parameters) (u : Profile params.N) : Prop :=
  (∀ᵐ x ∂lebesgue params.N,
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      (lebesgue params.N)) ∧
  Integrable (fun x => potential params u x * absPow params.p u x) (lebesgue params.N)

/-- OPEN proof obligation: HLS plus L2 / Lq interpolation must discharge this
on the exact original domain. It is a proposition to prove, must be proved. -/
def AdmissibleInteractionFiniteness : Prop :=
  ∀ params : Parameters, params.IsAdmissible →
    ∀ u : Profile params.N, AdmissibleFunction params u → InteractionWellDefined params u

end TfcTf000
