import Mathlib
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf000 by kamyururi (0190f8f44), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf000.Definitions
section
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
end
end

-- Conjectures.Tfc.Tf000.LocalIntegrability
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-domain parameter and local-energy interfaces

Claim TfcTf000-F007-local-integrability: translate the local L2 / Lq consequences
of the original GHLM (1.4) parameter range and energy definition, using the
actual pinned Mathlib `MemLp.integrable_norm_pow` / `integrable_norm_rpow`.

All profiles below may be real-valued. No regularity, sign, fixed mass, radial
condition, or nonlocal integrability assumption is added. This file does not
discharge `AdmissibleInteractionFiniteness`, the double Coulomb integral
bridge, or any original uniqueness / jump / endpoint theorem.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000

theorem Parameters.IsAdmissible.N_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.N := Nat.lt_of_lt_of_le Nat.zero_lt_one h.1

theorem Parameters.IsAdmissible.N_pos_real {params : Parameters} (h : params.IsAdmissible) :
    0 < (params.N : ℝ) := Nat.cast_pos.mpr h.N_pos

theorem Parameters.IsAdmissible.alpha_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.alpha := h.2.1

theorem Parameters.IsAdmissible.alpha_lt_N {params : Parameters} (h : params.IsAdmissible) :
    params.alpha < (params.N : ℝ) := h.2.2.1

theorem Parameters.IsAdmissible.N_add_alpha_pos {params : Parameters}
    (h : params.IsAdmissible) : 0 < (params.N : ℝ) + params.alpha := by
  exact add_pos h.N_pos_real h.alpha_pos

theorem Parameters.IsAdmissible.p_gt_one {params : Parameters} (h : params.IsAdmissible) :
    1 < params.p := by
  have hratio : 1 < ((params.N : ℝ) + params.alpha) / (params.N : ℝ) := by
    apply (lt_div_iff₀ h.N_pos_real).2
    linarith [h.alpha_pos]
  exact lt_trans hratio h.2.2.2.1

theorem Parameters.IsAdmissible.p_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.p := lt_trans zero_lt_one h.p_gt_one

theorem Parameters.IsAdmissible.q_gt_two {params : Parameters} (h : params.IsAdmissible) :
    2 < params.q := by
  have hp : (params.N : ℝ) + params.alpha < params.p * (params.N : ℝ) :=
    (div_lt_iff₀ h.N_pos_real).1 h.2.2.2.1
  have hratio : 2 < 2 * (params.N : ℝ) * params.p / ((params.N : ℝ) + params.alpha) := by
    apply (lt_div_iff₀ h.N_add_alpha_pos).2
    nlinarith [hp]
  exact lt_trans hratio h.2.2.2.2

theorem Parameters.IsAdmissible.q_pos {params : Parameters} (h : params.IsAdmissible) :
    0 < params.q := lt_trans (by norm_num : (0 : ℝ) < 2) h.q_gt_two

theorem Parameters.IsAdmissible.q_gt_p {params : Parameters} (h : params.IsAdmissible) :
    params.p < params.q := by
  have hsum : (params.N : ℝ) + params.alpha < 2 * (params.N : ℝ) := by
    linarith [h.alpha_lt_N]
  have hmul := mul_lt_mul_of_pos_right hsum h.p_pos
  have hratio : params.p <
      2 * (params.N : ℝ) * params.p / ((params.N : ℝ) + params.alpha) := by
    apply (lt_div_iff₀ h.N_add_alpha_pos).2
    nlinarith [hmul]
  exact lt_trans hratio h.2.2.2.2

/-- The actual square integrand in A is integrable on every original L2 profile. -/
theorem AdmissibleFunction.massL2_integrable {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) :
    Integrable (fun x => |u x| ^ 2) (lebesgue params.N) := by
  simpa only [Real.norm_eq_abs] using
    h.1.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

/-- Real q is converted faithfully from the exact positive original parameter. -/
theorem AdmissibleFunction.localLq_integrable {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hq : 0 < params.q) :
    Integrable (absPow params.q u) (lebesgue params.N) := by
  have hq0 : ENNReal.ofReal params.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hi := h.2.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  unfold absPow
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using hi

/-- The entire local-cost integrand is integrable, with no nonlocal premise. -/
theorem AdmissibleFunction.localEnergy_integrable {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hparams : params.IsAdmissible) :
    Integrable (fun x => |u x| ^ 2 / 2 + absPow params.q u x / params.q)
      (lebesgue params.N) := by
  exact (h.massL2_integrable.div_const 2).add
    ((h.localLq_integrable hparams.q_pos).div_const params.q)

theorem massL2_nonneg {N : ℕ} (u : Profile N) : 0 ≤ massL2 u := by
  exact integral_nonneg (fun x => sq_nonneg |u x|)

theorem localLq_nonneg {N : ℕ} (q : ℝ) (u : Profile N) : 0 ≤ localLq q u := by
  exact integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (u x)) q)

/-- Zero mass is exactly the zero a.e. class, using actual local integrability. -/
theorem AdmissibleFunction.massL2_eq_zero_iff {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) : massL2 u = 0 ↔ u =ᵐ[lebesgue params.N] 0 := by
  have hsq : (0 : Profile params.N) ≤ᵐ[lebesgue params.N] fun x => |u x| ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg |u x|)
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg_ae hsq h.massL2_integrable).1 hzero
    filter_upwards [hae] with x hx
    change |u x| ^ 2 = 0 at hx
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hu
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with x hx
    change u x = 0 at hx
    simp [hx]

theorem AdmissibleFunction.massL2_pos {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hne : NonzeroAE u) : 0 < massL2 u := by
  have hmass : massL2 u ≠ 0 := fun hz => hne (h.massL2_eq_zero_iff.mp hz)
  exact lt_of_le_of_ne (massL2_nonneg u) hmass.symm

/-- The original common local cost C = A/2 + B/q is strictly positive on
every nonzero real original-domain profile; no ground-state existence is used. -/
theorem AdmissibleFunction.localEnergy_pos {params : Parameters} {u : Profile params.N}
    (h : AdmissibleFunction params u) (hparams : params.IsAdmissible) (hne : NonzeroAE u) :
    0 < localEnergy params u := by
  exact add_pos_of_pos_of_nonneg (div_pos (h.massL2_pos hne) two_pos)
    (div_nonneg (localLq_nonneg params.q u) hparams.q_pos.le)

theorem IsPohozaevCompetitor.localEnergy_pos {params : Parameters} {u : Profile params.N}
    (h : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    0 < localEnergy params u := h.1.localEnergy_pos hparams h.2.1

theorem IsGroundState.localEnergy_pos {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) : 0 < localEnergy params u :=
  h.isPohozaevCompetitor.localEnergy_pos h.isAdmissible

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.KernelIntegrability
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The original Gamma-Riesz kernel on the original Euclidean measure

Claim TfcTf000-F008: local integrability used by the existing shell proof, S0--S2.
The literal original coefficient and origin-zero representative are retained.
The optional convolution result concerns only an a.e.-bounded compactly
supported density. It supplies no universal L2/Lq HLS finiteness theorem,
double-interaction identity, ground-state jump law, or endpoint limit.
-/

noncomputable section

open MeasureTheory Set

namespace TfcTf000

/-- Positivity of the literal source coefficient for every 0 < alpha < N. -/
theorem rieszConstant_pos {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) : 0 < rieszConstant N alpha := by
  unfold rieszConstant
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by linarith)
  · exact mul_pos
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (Real.Gamma_pos_of_pos (by linarith))

/-- The original kernel is nonnegative at every point, including its chosen origin. -/
theorem rieszKernel_nonneg {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) (x : Space N) : 0 ≤ rieszKernel N alpha x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rieszKernel_eq_of_ne_zero N alpha hx]
    exact mul_nonneg (rieszConstant_pos halpha halphaN).le
      (Real.rpow_nonneg (norm_nonneg x) _)

/-- Away from the origin, both the literal coefficient and norm power are positive. -/
theorem rieszKernel_pos_of_ne_zero {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    0 < rieszKernel N alpha x := by
  rw [rieszKernel_eq_of_ne_zero N alpha hx]
  exact mul_pos (rieszConstant_pos halpha halphaN)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)

/-- Changing the finite origin value preserves measurability of the representative. -/
theorem rieszKernelWithOrigin_measurable (N : ℕ) (alpha originValue : ℝ) :
    Measurable (rieszKernelWithOrigin N alpha originValue) := by
  unfold rieszKernelWithOrigin
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_id measurable_const
  · exact measurable_const
  · exact measurable_const.mul ((measurable_norm : Measurable fun x : Space N => ‖x‖).pow (measurable_const (a := alpha - (N : ℝ))))

theorem rieszKernel_measurable (N : ℕ) (alpha : ℝ) : Measurable (rieszKernel N alpha) :=
  rieszKernelWithOrigin_measurable N alpha 0

/-- For alpha < N, the norm power's totalized value agrees with the zero-origin kernel. -/
theorem rieszKernel_eq_norm_rpow {N : ℕ} {alpha : ℝ} (halphaN : alpha < (N : ℝ)) :
    rieszKernel N alpha = fun x => rieszConstant N alpha * ‖x‖ ^ (alpha - (N : ℝ)) := by
  funext x
  by_cases hx : x = 0
  · have hexp : alpha - (N : ℝ) ≠ 0 := by linarith
    simp [hx, Real.zero_rpow hexp]
  · exact rieszKernel_eq_of_ne_zero N alpha hx

/-- Exact norm envelope with the unmodified Gamma coefficient. -/
theorem norm_rieszKernel {N : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) (x : Space N) :
    ‖rieszKernel N alpha x‖ = rieszConstant N alpha * ‖x‖ ^ (alpha - (N : ℝ)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (rieszKernel_nonneg halpha halphaN x),
    rieszKernel_eq_norm_rpow halphaN]

/-- Local integrability of the literal source kernel, for each fixed admissible alpha. -/
theorem rieszKernel_locallyIntegrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (halpha : 0 < alpha) (halphaN : alpha < (N : ℝ)) :
    LocallyIntegrable (rieszKernel N alpha) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by
    unfold lebesgue
    infer_instance
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : (N : ℝ) - alpha < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using (by linarith : (N : ℝ) - alpha < (N : ℝ))
  apply locallyIntegrable_of_norm_le_rpow hdim hsing
    (C := rieszConstant N alpha) ?_ (rieszKernel_measurable N alpha).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [norm_rieszKernel halpha halphaN]
    simp only [neg_sub, le_refl])

/-- Every Euclidean ball has a finite absolute kernel integral, including balls at zero. -/
theorem rieszKernel_integrableOn_ball {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (halpha : 0 < alpha) (halphaN : alpha < (N : ℝ)) (r : ℝ) :
    IntegrableOn (rieszKernel N alpha) (Metric.ball 0 r) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by
    unfold lebesgue
    infer_instance
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : (N : ℝ) - alpha < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using (by linarith : (N : ℝ) - alpha < (N : ℝ))
  apply integrableOn_ball_of_norm_le_rpow hdim hsing
    (C := rieszConstant N alpha) ?_ (rieszKernel_measurable N alpha).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [norm_rieszKernel halpha halphaN]
    simp only [neg_sub, le_refl])

/-- In particular, compact-region kernel integrals are actual integrable Bochner integrals. -/
theorem rieszKernel_integrableOn_isCompact {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (halpha : 0 < alpha) (halphaN : alpha < (N : ℝ)) {K : Set (Space N)}
    (hK : IsCompact K) : IntegrableOn (rieszKernel N alpha) K (lebesgue N) :=
  (rieszKernel_locallyIntegrable hN halpha halphaN).integrableOn_isCompact hK

/-- Each bounded compact density has a finite original-kernel convolution at every point.
No continuity of the density is assumed. -/
theorem rieszKernel_convolution_integrable_of_bounded_compact_density
    {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ} (halpha : 0 < alpha)
    (halphaN : alpha < (N : ℝ)) {rho : Space N → ℝ}
    (hrho : AEStronglyMeasurable rho (lebesgue N)) (hc : HasCompactSupport rho)
    {M : ℝ} (hbound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ M) (x : Space N) :
    Integrable (fun y => rieszKernel N alpha (x - y) * rho y) (lebesgue N) := by
  letI : (lebesgue N).IsNegInvariant := by
    unfold lebesgue
    infer_instance
  letI : (lebesgue N).IsAddLeftInvariant := by
    unfold lebesgue
    infer_instance
  let K : Set (Space N) := (fun y : Space N => x - y) '' tsupport rho
  have hK : IsCompact K := hc.image (continuous_const.sub continuous_id)
  have hk : Integrable (K.indicator (rieszKernel N alpha)) (lebesgue N) :=
    (integrable_indicator_iff hK.measurableSet).2
      (rieszKernel_integrableOn_isCompact hN halpha halphaN hK)
  have hprod := (hk.comp_sub_left x).mul_bdd hrho hbound
  apply hprod.congr
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport rho
  · have hxy : x - y ∈ K := ⟨y, hy, rfl⟩
    simp only [indicator_of_mem hxy]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- The local kernel interface specialized to the exact original parameter domain. -/
theorem Parameters.IsAdmissible.rieszKernel_locallyIntegrable {params : Parameters}
    (hparams : params.IsAdmissible) :
    LocallyIntegrable (rieszKernel params.N params.alpha) (lebesgue params.N) :=
  TfcTf000.rieszKernel_locallyIntegrable hparams.1 hparams.2.1 hparams.2.2.1

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.YoungEnergy
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# A qualitative Young criterion for the original interaction

Claim TfcTf000-F012-young-energy-integrability translates the standard trilinear
Young argument. It proves product integrability from actual `MemLp` hypotheses,
using weighted AM-GM and Lebesgue-measure-preserving shears. The two real-valued
densities may differ, and the kernel need not be even or nonnegative.

This file supplies the analytic criterion for a later Riesz near/far splitting.
It does not assume `AdmissibleInteractionFiniteness`, restrict admissible profiles,
or infer uniqueness. The original Riesz kernel and parameter-domain input must
still be supplied by that consumer.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.YoungEnergy

/-- The pointwise three-factor Young domination, including zero bases. -/
private theorem weightedYoung_bound {r t x y z : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * z * y ≤
      (1 - 1 / t) * (x ^ r * y ^ r) +
      (1 / (2 * t)) * (x ^ r * z ^ t) +
      (1 / (2 * t)) * (y ^ r * z ^ t) := by
  let a : ℝ := 1 - 1 / t
  let b : ℝ := 1 / (2 * t)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hrelation : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [ne_of_gt hr, ne_of_gt ht0] at h
    nlinarith [h]
  have ha : 0 ≤ a := by
    have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by linarith)
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hsum : a + b + b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt ht0] <;> ring
  have hxy : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt ht0] <;> nlinarith [hrelation]
  have hzexp : t * b + t * b = 1 := by
    dsimp [b]
    field_simp [ne_of_gt ht0] <;> ring
  have hfactor :
      (x ^ r * y ^ r) ^ a * (x ^ r * z ^ t) ^ b * (y ^ r * z ^ t) ^ b =
        x * y * z := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r),
      Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t),
      Real.mul_rpow (Real.rpow_nonneg hy r) (Real.rpow_nonneg hz t)]
    simp_rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hz]
    calc
      x ^ (r * a) * y ^ (r * a) * (x ^ (r * b) * z ^ (t * b)) *
          (y ^ (r * b) * z ^ (t * b)) =
          (x ^ (r * a) * x ^ (r * b)) *
            (y ^ (r * a) * y ^ (r * b)) *
            (z ^ (t * b) * z ^ (t * b)) := by ring
      _ = x ^ (r * a + r * b) * y ^ (r * a + r * b) * z ^ (t * b + t * b) := by
        rw [← Real.rpow_add_of_nonneg hx (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg hy (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg hz (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb)]
      _ = x * y * z := by rw [hxy, hzexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  have hgm := Real.geom_mean_le_arith_mean3_weighted ha hb hb
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r))
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t))
    (mul_nonneg (Real.rpow_nonneg hy r) (Real.rpow_nonneg hz t)) hsum
  rw [hfactor] at hgm
  simpa only [a, b, mul_assoc, mul_left_comm, mul_comm] using hgm

/-- Core mixed trilinear criterion. All three factors are genuine `MemLp` inputs. -/
theorem trilinear_integrable_of_one_lt_t {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.1 * K (z.1 - z.2) * g z.2)
      ((lebesgue N).prod (lebesgue N)) := by
  dsimp only [lebesgue] at hf hg hK ⊢
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hfP : Integrable (fun x => |f x| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hgP : Integrable (fun x => |g x| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKP : Integrable (fun x => |K x| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hfg : Integrable (fun z : Space N × Space N => |f z.1| ^ r * |g z.2| ^ r)
      ((volume : Measure (Space N)).prod volume) := hfP.mul_prod hgP
  have hfK : Integrable
      (fun z : Space N × Space N => |f z.1| ^ r * |K (z.1 - z.2)| ^ t)
      ((volume : Measure (Space N)).prod volume) := by
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hfP.mul_prod hKP.comp_neg)
    simpa only [Function.comp_def, neg_sub] using h
  have hgK : Integrable
      (fun z : Space N × Space N => |g z.2| ^ r * |K (z.1 - z.2)| ^ t)
      ((volume : Measure (Space N)).prod volume) := by
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKP.mul_prod hgP)
    simpa only [Function.comp_def, mul_comm] using h
  have hmajorant := ((hfg.const_mul (1 - 1 / t)).add
    (hfK.const_mul (1 / (2 * t)))).add (hgK.const_mul (1 / (2 * t)))
  have hKdiff : AEStronglyMeasurable
      (fun z : Space N × Space N => K (z.1 - z.2))
      ((volume : Measure (Space N)).prod volume) :=
    hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space N)) volume)
  refine hmajorant.mono' ((hf.aestronglyMeasurable.comp_fst.mul hKdiff).mul
    hg.aestronglyMeasurable.comp_snd) ?_
  exact Filter.Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_mul, Pi.add_apply] using
      weightedYoung_bound hr ht hbalance (abs_nonneg (f z.1))
        (abs_nonneg (g z.2)) (abs_nonneg (K (z.1 - z.2)))

/-- The exponents used by the Riesz near/far split imply `1 < t`. -/
theorem one_lt_kernel_exponent {r t : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (ht : 0 < t) (hbalance : 2 / r + 1 / t = 2) : 1 < t := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hrelation : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [ne_of_gt hr0, ne_of_gt ht] at h
    nlinarith [h]
  by_contra h
  have ht1 : t ≤ 1 := le_of_not_gt h
  have hprod : 0 ≤ (1 - t) * (r - 1) :=
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr.le)
  nlinarith [hprod]

/-- Mixed Young integrability in the exponent form of the original Riesz split. -/
theorem trilinear_integrable {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (ht : 0 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.1 * K (z.1 - z.2) * g z.2)
      ((lebesgue N).prod (lebesgue N)) :=
  trilinear_integrable_of_one_lt_t (lt_trans zero_lt_one hr)
    (one_lt_kernel_exponent hr hr2 ht hbalance) hbalance hf hg hK

/-- Self-energy is a specialization of the mixed theorem, with no second proof. -/
theorem self_energy_integrable {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (ht : 0 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => rho z.1 * K (z.1 - z.2) * rho z.2)
      ((lebesgue N).prod (lebesgue N)) :=
  trilinear_integrable hr hr2 ht hbalance hrho hrho hK

end TfcTf000.YoungEnergy
end
end

-- Conjectures.Tfc.Tf000.RieszSplitLp
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Near/far Lp inputs in the original TfcTf000 parameter domain

Claim TfcTf000-F013. The literal original Gamma-Riesz kernel is split at unit
radius. Its two pieces belong to suitable finite Lp spaces, and the original
L2/Lq profile supplies both density powers by whole-space interpolation.
This file supplies inputs to the independently owned Young-energy consumer;
it does not assume universal interaction finiteness or rederive that consumer.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000

def rieszNearKernel (N : ℕ) (alpha : ℝ) : Space N → ℝ :=
  (Metric.ball 0 1).indicator (rieszKernel N alpha)

def rieszFarKernel (N : ℕ) (alpha : ℝ) : Space N → ℝ :=
  (Metric.ball 0 1)ᶜ.indicator (rieszKernel N alpha)

theorem rieszKernel_eq_near_add_far (N : ℕ) (alpha : ℝ) :
    rieszKernel N alpha = fun x => rieszNearKernel N alpha x + rieszFarKernel N alpha x := by
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Space N) 1 <;>
    simp [rieszNearKernel, rieszFarKernel, hx]

theorem rieszNearKernel_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (rieszNearKernel N alpha) :=
  (rieszKernel_measurable N alpha).indicator measurableSet_ball

theorem rieszFarKernel_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (rieszFarKernel N alpha) :=
  (rieszKernel_measurable N alpha).indicator measurableSet_ball.compl

theorem norm_rieszKernel_rpow {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (t : ℝ) (x : Space N) :
    ‖rieszKernel N alpha x‖ ^ t = (rieszConstant N alpha) ^ t *
      ‖x‖ ^ ((alpha - (N : ℝ)) * t) := by
  rw [norm_rieszKernel ha haN,
    Real.mul_rpow (rieszConstant_pos ha haN).le (Real.rpow_nonneg (norm_nonneg x) _),
    ← Real.rpow_mul (norm_nonneg x)]

theorem rieszNearKernel_memLp {N : ℕ} (hN : 1 ≤ N) {alpha t : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ht : 0 < t)
    (hnear : ((N : ℝ) - alpha) * t < (N : ℝ)) :
    MemLp (rieszNearKernel N alpha) (ENNReal.ofReal t) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : ((N : ℝ) - alpha) * t < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using hnear
  have hpow : IntegrableOn (fun x : Space N => ‖rieszKernel N alpha x‖ ^ t)
      (Metric.ball 0 1) (lebesgue N) := by
    apply integrableOn_ball_of_norm_le_rpow hdim hsing
      (C := (rieszConstant N alpha) ^ t) ?_
      (((rieszKernel_measurable N alpha).norm.pow measurable_const).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        norm_rieszKernel_rpow ha haN]
      have he : (alpha - (N : ℝ)) * t = -(((N : ℝ) - alpha) * t) := by ring
      simp only [he, le_refl])
  have hi := hpow.integrable_indicator measurableSet_ball
  have hp : Integrable (fun x : Space N => ‖rieszNearKernel N alpha x‖ ^ t)
      (lebesgue N) := by
    apply hi.congr
    filter_upwards [] with x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1 <;>
      simp [rieszNearKernel, hx, Real.zero_rpow ht.ne']
  apply (integrable_norm_rpow_iff (rieszNearKernel_measurable N alpha).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal ht.le] using hp

theorem rieszFarKernel_memLp {N : ℕ} (hN : 1 ≤ N) {alpha t : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ht : 0 < t)
    (hfar : (N : ℝ) < ((N : ℝ) - alpha) * t) :
    MemLp (rieszFarKernel N alpha) (ENNReal.ofReal t) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let e : ℝ := (alpha - (N : ℝ)) * t
  let c : ℝ := (rieszConstant N alpha) ^ t
  let f : ℝ → ℝ := (Ici 1).indicator (fun y => c * y ^ e)
  have hexp : (N : ℝ) - 1 + e < -1 := by dsimp [e]; nlinarith [hfar]
  have htail : IntegrableOn (fun y : ℝ => y ^ ((N : ℝ) - 1 + e)) (Ici 1) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one)
  have hscalar : Integrable ((Ici 1).indicator
      (fun y : ℝ => c * y ^ ((N : ℝ) - 1 + e))) volume := by
    have hscaled : IntegrableOn (fun y : ℝ => c * y ^ ((N : ℝ) - 1 + e))
        (Ici 1) volume := htail.const_mul c
    exact hscaled.integrable_indicator measurableSet_Ici
  have hweighted : IntegrableOn (fun y : ℝ => y ^ (N - 1) * f y) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    by_cases hy1 : y ∈ Ici (1 : ℝ)
    · simp only [f, indicator_of_mem hy1]
      rw [← Real.rpow_natCast y (N - 1), Nat.cast_sub hN, Nat.cast_one,
        Real.rpow_add (mem_Ioi.mp hy)]
      ring
    · simp [f, indicator_of_notMem hy1]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa [Space, smul_eq_mul] using hweighted)
  have hp : Integrable (fun x : Space N => ‖rieszFarKernel N alpha x‖ ^ t)
      (lebesgue N) := by
    apply hradial.congr
    filter_upwards [] with x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hx1 : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hn : ‖x‖ ∉ Ici (1 : ℝ) := not_le.mpr hx1
      simp [f, hn, rieszFarKernel, hx, Real.zero_rpow ht.ne']
    · have hx1 : 1 ≤ ‖x‖ := by
        have : ¬ ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        exact le_of_not_gt this
      have hn : ‖x‖ ∈ Ici (1 : ℝ) := hx1
      have hxc : x ∈ (Metric.ball (0 : Space N) 1)ᶜ := hx
      simp only [f, indicator_of_mem hn, rieszFarKernel,
        indicator_of_mem hxc, norm_rieszKernel_rpow ha haN, c, e]
  apply (integrable_norm_rpow_iff (rieszFarKernel_measurable N alpha).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal ht.le] using hp

private theorem power_between_bound {a s q : ℝ} (ha : 0 ≤ a) (hs : 2 ≤ s)
    (hsq : s ≤ q) : a ^ s ≤ a ^ 2 + a ^ q := by
  by_cases ha1 : a ≤ 1
  · have hpow := Real.rpow_le_rpow_of_exponent_ge' ha ha1 (by norm_num : (0 : ℝ) ≤ 2) hs
    rw [Real.rpow_two] at hpow
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg ha q))
  · have hpow := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge ha1)) hsq
    exact hpow.trans (le_add_of_nonneg_left (sq_nonneg a))

theorem AdmissibleFunction.absPow_integrable_between {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    {s : ℝ} (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    Integrable (absPow s u) (lebesgue params.N) := by
  have hmeas : AEStronglyMeasurable (absPow s u) (lebesgue params.N) := by
    change AEStronglyMeasurable (fun x => |u x| ^ s) (lebesgue params.N)
    simpa only [Real.norm_eq_abs] using
      (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const s).aestronglyMeasurable
  apply (hu.massL2_integrable.add (hu.localLq_integrable hp.q_pos)).mono' hmeas
  exact Filter.Eventually.of_forall (fun x => by
    rw [absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact power_between_bound (abs_nonneg (u x)) hs hsq)

theorem AdmissibleFunction.density_memLp {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible) {r : ℝ}
    (hr : 0 < r) (hlo : 2 ≤ params.p * r) (hhi : params.p * r ≤ params.q) :
    MemLp (absPow params.p u) (ENNReal.ofReal r) (lebesgue params.N) := by
  have hmeas : AEStronglyMeasurable (absPow params.p u) (lebesgue params.N) := by
    change AEStronglyMeasurable (fun x => |u x| ^ params.p) (lebesgue params.N)
    simpa only [Real.norm_eq_abs] using
      (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const params.p).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).1
  have hi := hu.absPow_integrable_between hp hlo hhi
  apply hi.congr
  filter_upwards [] with x
  simp only [absPow, ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (u x))]

/-- Choose opposite sides of the critical density exponent inside the original L2/Lq range. -/
theorem Parameters.IsAdmissible.exists_split_exponents {params : Parameters}
    (hp : params.IsAdmissible) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        2 ≤ params.p * rn ∧ params.p * rn ≤ params.q ∧
        ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ)) ∧
      (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        2 ≤ params.p * rf ∧ params.p * rf ≤ params.q ∧
        (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf) := by
  let crit : ℝ := 2 * (params.N : ℝ) / ((params.N : ℝ) + params.alpha)
  have hc1 : 1 < crit := by
    dsimp [crit]
    apply (lt_div_iff₀ hp.N_add_alpha_pos).2
    linarith [hp.alpha_lt_N]
  have hc2 : crit < 2 := by
    dsimp [crit]
    apply (div_lt_iff₀ hp.N_add_alpha_pos).2
    linarith [hp.alpha_pos]
  have hclo : 2 / params.p < crit := by
    dsimp [crit]
    apply (div_lt_div_iff₀ hp.p_pos hp.N_add_alpha_pos).2
    have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
    nlinarith [hbase]
  have hchi : crit < params.q / params.p := by
    have hbase := (div_lt_iff₀ hp.N_add_alpha_pos).1 hp.2.2.2.2
    dsimp [crit]
    apply (div_lt_div_iff₀ hp.N_add_alpha_pos hp.p_pos).2
    nlinarith [hbase]
  obtain ⟨rf, hfl, hfc⟩ := exists_between (max_lt hc1 hclo)
  obtain ⟨rn, hnc, hnu⟩ := exists_between (lt_min hc2 hchi)
  have hf1 : 1 < rf := lt_of_le_of_lt (le_max_left _ _) hfl
  have hf2 : rf < 2 := hfc.trans hc2
  have hn1 : 1 < rn := hc1.trans hnc
  have hn2 : rn < 2 := lt_of_lt_of_le hnu (min_le_left _ _)
  have hfrlo : 2 / params.p < rf := lt_of_le_of_lt (le_max_right _ _) hfl
  have hnrlo : 2 / params.p < rn := hclo.trans hnc
  have hfrhi : rf < params.q / params.p := hfc.trans hchi
  have hnrhi : rn < params.q / params.p := lt_of_lt_of_le hnu (min_le_right _ _)
  have hplo_f : 2 ≤ params.p * rf := by
    have := (div_lt_iff₀ hp.p_pos).1 hfrlo
    nlinarith
  have hplo_n : 2 ≤ params.p * rn := by
    have := (div_lt_iff₀ hp.p_pos).1 hnrlo
    nlinarith
  have hphi_f : params.p * rf ≤ params.q := by
    have := (lt_div_iff₀ hp.p_pos).1 hfrhi
    nlinarith
  have hphi_n : params.p * rn ≤ params.q := by
    have := (lt_div_iff₀ hp.p_pos).1 hnrhi
    nlinarith
  let tn : ℝ := rn / (2 * (rn - 1))
  let tf : ℝ := rf / (2 * (rf - 1))
  have hdn : 0 < 2 * (rn - 1) := mul_pos two_pos (sub_pos.mpr hn1)
  have hdf : 0 < 2 * (rf - 1) := mul_pos two_pos (sub_pos.mpr hf1)
  have htn : 1 < tn := by dsimp [tn]; exact (lt_div_iff₀ hdn).2 (by linarith)
  have htf : 1 < tf := by dsimp [tf]; exact (lt_div_iff₀ hdf).2 (by linarith)
  have hbn : 2 / rn + 1 / tn = 2 := by
    dsimp [tn]
    field_simp [ne_of_gt (lt_trans zero_lt_one hn1), (sub_pos.mpr hn1).ne'] <;> ring
  have hbf : 2 / rf + 1 / tf = 2 := by
    dsimp [tf]
    field_simp [ne_of_gt (lt_trans zero_lt_one hf1), (sub_pos.mpr hf1).ne'] <;> ring
  have hn : ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ) := by
    dsimp [tn]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hdn).2
    have hh := (div_lt_iff₀ hp.N_add_alpha_pos).1 hnc
    nlinarith [hh]
  have hf : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf := by
    dsimp [tf]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hdf).2
    have hh := (lt_div_iff₀ hp.N_add_alpha_pos).1 hfc
    nlinarith [hh]
  exact ⟨rn, rf, tn, tf, ⟨hn1, hn2, htn, hbn, hplo_n, hphi_n, hn⟩,
    ⟨hf1, hf2, htf, hbf, hplo_f, hphi_f, hf⟩⟩

/-- Both Young-consumer input packages follow from the unchanged original assumptions. -/
theorem AdmissibleFunction.exists_riesz_split_memLp {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        MemLp (absPow params.p u) (ENNReal.ofReal rn) (lebesgue params.N) ∧
        MemLp (rieszNearKernel params.N params.alpha) (ENNReal.ofReal tn) (lebesgue params.N)) ∧
      (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        MemLp (absPow params.p u) (ENNReal.ofReal rf) (lebesgue params.N) ∧
        MemLp (rieszFarKernel params.N params.alpha) (ENNReal.ofReal tf) (lebesgue params.N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hp.exists_split_exponents
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  exact ⟨rn, rf, tn, tf,
    ⟨hn1, hn2, htn, hbn, hu.density_memLp hp (lt_trans zero_lt_one hn1) hnlo hnhi,
      rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (lt_trans zero_lt_one htn) hnker⟩,
    ⟨hf1, hf2, htf, hbf, hu.density_memLp hp (lt_trans zero_lt_one hf1) hflo hfhi,
      rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (lt_trans zero_lt_one htf) hfker⟩⟩

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.UniversalIntegrability
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Universal original-domain interaction integrability

Claim TfcTf000-F014.  This file keeps the frozen Gamma-normalized Riesz kernel,
canonical Euclidean Lebesgue measure and full real L2 / Lq class.  In particular,
the bare potential is treated independently of whether the profile vanishes at
its evaluation point.  The countable-ball consumer below never cancels density.

The final original-domain consumer is assembled from the separately authored
mixed Young product criterion and near/far Riesz Lp inputs.  No additional
regularity, sign, support, mass or interaction-finiteness premise is added to
the original admissible class.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000

/-- A test density equal to one on a finite-radius Euclidean ball. -/
def ballIndicator (N : ℕ) (R : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator (fun _ => (1 : ℝ))

/-- Ball indicators belong to every Lp space; no global finite-measure
assumption is used for the Euclidean ambient space. -/
theorem ballIndicator_memLp (N : ℕ) (s : ℝ≥0∞) (R : ℝ) :
    MemLp (ballIndicator N R) s (lebesgue N) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    unfold lebesgue
    infer_instance
  exact memLp_indicator_const (μ := lebesgue N) (s := Metric.ball (0 : Space N) R)
    s measurableSet_ball.nullMeasurableSet 1 (Or.inr measure_ball_ne_top)

/-- Product integrability tested against countably many ball indicators gives
bare row integrability on all of Euclidean space up to one null set.  In
particular, this argument covers points where a separate profile density is
zero. -/
theorem ae_integrable_kernel_rows_of_ball_products {N : ℕ}
    {K rho : Profile N}
    (hprod : ∀ n : ℕ,
      Integrable (fun z : Space N × Space N =>
        ballIndicator N (n : ℝ) z.1 * (K (z.1 - z.2) * rho z.2))
        ((lebesgue N).prod (lebesgue N))) :
    ∀ᵐ x ∂lebesgue N, Integrable (fun y => K (x - y) * rho y) (lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hrows : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      Integrable (fun y => ballIndicator N (n : ℝ) x * (K (x - y) * rho y))
        (lebesgue N) :=
    ae_all_iff.2 (fun n => (hprod n).prod_right_ae)
  filter_upwards [hrows] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hxb : x ∈ Metric.ball (0 : Space N) (n : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hn
  simpa only [ballIndicator, Set.indicator_of_mem hxb, one_mul] using hx n

/-- A genuinely integrable Coulomb product gives the original outer
potential-times-density integrability by actual Fubini row integration. -/
theorem outer_integrable_of_coulomb_integrable {params : Parameters}
    {u : Profile params.N}
    (hprod : Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (fun x => potential params u x * absPow params.p u x)
      (lebesgue params.N) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  apply hprod.integral_prod_left.congr
  exact Filter.Eventually.of_forall (fun x => by
    change (∫ y, absPow params.p u x *
      (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      ∂lebesgue params.N) = potential params u x * absPow params.p u x
    rw [integral_const_mul]
    exact mul_comm _ _)

/-- The original Coulomb functional equals its finite two-point integral once
the literal two-point integrand has been proved integrable. -/
theorem interaction_eq_coulomb_of_integrable {params : Parameters}
    {u : Profile params.N}
    (hprod : Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    interaction params u =
      ∫ z : Space params.N × Space params.N,
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  rw [integral_prod _ hprod]
  unfold interaction
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change potential params u x * absPow params.p u x =
      ∫ y, absPow params.p u x *
        (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
        ∂lebesgue params.N
    rw [integral_const_mul]
    exact mul_comm _ _)

/-- Add the two actual mixed products and use the literal kernel split. -/
private theorem riesz_product_integrable_of_split {params : Parameters}
    {f g : Profile params.N}
    (hn : Integrable (fun z : Space params.N × Space params.N =>
      f z.1 * rieszNearKernel params.N params.alpha (z.1 - z.2) * g z.2)
      ((lebesgue params.N).prod (lebesgue params.N)))
    (hf : Integrable (fun z : Space params.N × Space params.N =>
      f z.1 * rieszFarKernel params.N params.alpha (z.1 - z.2) * g z.2)
      ((lebesgue params.N).prod (lebesgue params.N))) :
    Integrable (fun z : Space params.N × Space params.N =>
      f z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * g z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  apply (hn.add hf).congr
  filter_upwards [] with z
  change f z.1 * rieszNearKernel params.N params.alpha (z.1 - z.2) * g z.2 +
      f z.1 * rieszFarKernel params.N params.alpha (z.1 - z.2) * g z.2 =
    f z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * g z.2)
  rw [rieszKernel_eq_near_add_far]
  ring

/-- Every real original L2 / Lq profile has a finite literal double Coulomb
integral, by the two proven kernel/density Lp packages and mixed Young. -/
theorem AdmissibleFunction.coulomb_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hu.exists_riesz_split_memLp hp
  rcases hn with ⟨hn1, hn2, htn, hbn, hdn, hkn⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hdf, hkf⟩
  exact riesz_product_integrable_of_split (params := params)
    (YoungEnergy.self_energy_integrable hn1 hn2 (lt_trans zero_lt_one htn) hbn hdn hkn)
    (YoungEnergy.self_energy_integrable hf1 hf2 (lt_trans zero_lt_one htf) hbf hdf hkf)

/-- The same original assumptions pay all ball-test mixed products.  The
test factor is independent of the profile and equals one on its ball. -/
theorem AdmissibleFunction.ball_riesz_product_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (R : ℝ) :
    Integrable (fun z : Space params.N × Space params.N =>
      ballIndicator params.N R z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hu.exists_riesz_split_memLp hp
  rcases hn with ⟨hn1, hn2, htn, hbn, hdn, hkn⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hdf, hkf⟩
  exact riesz_product_integrable_of_split (params := params)
    (YoungEnergy.trilinear_integrable hn1 hn2 (lt_trans zero_lt_one htn) hbn
      (ballIndicator_memLp params.N (ENNReal.ofReal rn) R) hdn hkn)
    (YoungEnergy.trilinear_integrable hf1 hf2 (lt_trans zero_lt_one htf) hbf
      (ballIndicator_memLp params.N (ENNReal.ofReal rf) R) hdf hkf)

/-- Bare Riesz potential integrability almost everywhere for every real
original profile, including its zero-density set. -/
theorem AdmissibleFunction.potential_integrable_ae {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    ∀ᵐ x ∂lebesgue params.N,
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) (lebesgue params.N) :=
  ae_integrable_kernel_rows_of_ball_products
    (fun n => hu.ball_riesz_product_integrable hp (n : ℝ))

/-- The original outer integrand is finite on the whole admissible domain. -/
theorem AdmissibleFunction.outer_integrable {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    Integrable (fun x => potential params u x * absPow params.p u x)
      (lebesgue params.N) :=
  outer_integrable_of_coulomb_integrable (params := params) (hu.coulomb_integrable hp)

/-- Exact original well-definedness, derived rather than inserted as a premise. -/
theorem AdmissibleFunction.interactionWellDefined {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) : InteractionWellDefined params u :=
  ⟨hu.potential_integrable_ae hp, hu.outer_integrable hp⟩

/-- Discharge the frozen universal proposition for all admissible dimensions,
strict parameters and real L2 / Lq profiles. -/
theorem admissibleInteractionFiniteness : AdmissibleInteractionFiniteness := by
  intro params hp u hu
  exact hu.interactionWellDefined hp

/-- Finite double-integral interpretation of the original interaction on
every admissible real profile, preserving the literal kernel normalization. -/
theorem AdmissibleFunction.interaction_eq_coulomb {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) :
    interaction params u =
      ∫ z : Space params.N × Space params.N,
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) :=
  interaction_eq_coulomb_of_integrable (params := params) (hu.coulomb_integrable hp)

/-- Every unchanged full-real own-P competitor has a well-defined original
interaction; no condition is added to its predicate. -/
theorem IsPohozaevCompetitor.interactionWellDefined {params : Parameters}
    {u : Profile params.N} (hu : IsPohozaevCompetitor params u)
    (hp : params.IsAdmissible) : InteractionWellDefined params u :=
  hu.1.interactionWellDefined hp

/-- The original ground-state class inherits this universal analytic result. -/
theorem IsGroundState.interactionWellDefined {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    InteractionWellDefined params u :=
  hu.isPohozaevCompetitor.interactionWellDefined hu.isAdmissible

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.Covariance
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Exact spatial covariance of the original TfcTf000 integrals

These identities use the actual Gamma-Riesz kernel and Euclidean Lebesgue
integrals from Definitions. They do not assert HLS finiteness, competitor
admissibility or ground-state uniqueness. The totalized integral convention
is the same as in Mathlib's change-of-variables theorem.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace TfcTf000

def dilate {N : ℕ} (t : ℝ) (u : Profile N) : Profile N :=
  fun x => u (t⁻¹ • x)

theorem rieszKernel_smul {N : ℕ} (alpha : ℝ) {t : ℝ} (ht : 0 < t)
    (x : Space N) :
    rieszKernel N alpha (t • x) = t ^ (alpha - (N : ℝ)) * rieszKernel N alpha x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rieszKernel_eq_of_ne_zero N alpha (smul_ne_zero ht.ne' hx),
      rieszKernel_eq_of_ne_zero N alpha hx, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg x)]
    ring

theorem massL2_dilate {N : ℕ} (u : Profile N) {t : ℝ} (ht : 0 < t) :
    massL2 (dilate t u) = t ^ N * massL2 u := by
  simpa [massL2, dilate, lebesgue, smul_eq_mul, abs_sq] using
    (integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
      (fun x => (u x) ^ (2 : ℕ)) ht.le)

theorem localLq_dilate {N : ℕ} (q : ℝ) (u : Profile N) {t : ℝ} (ht : 0 < t) :
    localLq q (dilate t u) = t ^ N * localLq q u := by
  simpa [localLq, absPow, dilate, lebesgue, smul_eq_mul] using
    (integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
      (fun x => |u x| ^ q) ht.le)

theorem localEnergy_dilate (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) :
    localEnergy params (dilate t u) = t ^ params.N * localEnergy params u := by
  unfold localEnergy
  rw [massL2_dilate u ht, localLq_dilate params.q u ht]
  ring

private theorem rpow_sub_nat_mul_pow {t : ℝ} (ht : 0 < t) (alpha : ℝ) (N : ℕ) :
    t ^ (alpha - (N : ℝ)) * t ^ N = t ^ alpha := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  congr 1
  ring

theorem potential_dilate_smul (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) (x : Space params.N) :
    potential params (dilate t u) (t • x) = t ^ params.alpha * potential params u x := by
  have hscale (y : Space params.N) :
      t • x - y = t • (x - t⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  calc
    potential params (dilate t u) (t • x) =
        ∫ y, t ^ (params.alpha - (params.N : ℝ)) *
          (rieszKernel params.N params.alpha (x - t⁻¹ • y) *
            absPow params.p u (t⁻¹ • y)) ∂lebesgue params.N := by
      unfold potential
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hscale, rieszKernel_smul params.alpha ht]
      simp [absPow, dilate, mul_assoc]
    _ = t ^ (params.alpha - (params.N : ℝ)) *
        ∫ y, (fun z => rieszKernel params.N params.alpha (x - z) *
          absPow params.p u z) (t⁻¹ • y) ∂lebesgue params.N := by
      rw [integral_const_mul]
    _ = t ^ (params.alpha - (params.N : ℝ)) *
        (t ^ params.N * potential params u x) := by
      congr 1
      simpa [potential, lebesgue, smul_eq_mul] using
        (integral_comp_inv_smul_of_nonneg (volume : Measure (Space params.N))
          (fun z => rieszKernel params.N params.alpha (x - z) * absPow params.p u z) ht.le)
    _ = t ^ params.alpha * potential params u x := by
      rw [← mul_assoc, rpow_sub_nat_mul_pow ht]

theorem potential_dilate (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) (x : Space params.N) :
    potential params (dilate t u) x = t ^ params.alpha * potential params u (t⁻¹ • x) := by
  have h := potential_dilate_smul params u ht (t⁻¹ • x)
  simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using h

theorem interaction_dilate (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) :
    interaction params (dilate t u) = t ^ ((params.N : ℝ) + params.alpha) * interaction params u := by
  calc
    interaction params (dilate t u) =
        ∫ x, t ^ params.alpha *
          (potential params u (t⁻¹ • x) * absPow params.p u (t⁻¹ • x))
          ∂lebesgue params.N := by
      unfold interaction
      apply integral_congr_ae
      filter_upwards [] with x
      rw [potential_dilate params u ht]
      simp [absPow, dilate, mul_assoc]
    _ = t ^ params.alpha * (t ^ params.N * interaction params u) := by
      rw [integral_const_mul]
      congr 1
      simpa [interaction, lebesgue, smul_eq_mul] using
        (integral_comp_inv_smul_of_nonneg (volume : Measure (Space params.N))
          (fun x => potential params u x * absPow params.p u x) ht.le)
    _ = t ^ ((params.N : ℝ) + params.alpha) * interaction params u := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht]
      congr 2
      ring

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.Restoration
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Scalar spatial Pohozaev restoration

This file formalizes the scalar identities in shell-boundary-law.md S1 and
original-w-feasibility/design.md W2--W4. The variables `C` and `D` are positive
real numbers. The integral scaling identities and their original function-space
consumer are separate analytic obligations, separate provable statements.

In the original tuple `(N, alpha, p, q) = (3, 1, 3/2, 4)`, `C` means the
conventional cost `A/2 + B/4` before rescaling.
-/

noncomputable section

namespace TfcTf000.Restoration

def scalarEnergy (p C D : ℝ) : ℝ := C - D / (2 * p)

def scalarPohozaev (N alpha p C D : ℝ) : ℝ :=
  N * C - (N + alpha) * D / (2 * p)

def restoringRatio (N alpha p C D : ℝ) : ℝ :=
  2 * p * N * C / ((N + alpha) * D)

def restoringScale (N alpha p C D : ℝ) : ℝ :=
  (restoringRatio N alpha p C D) ^ alpha⁻¹

def restoredEnergy (N alpha p C D : ℝ) : ℝ :=
  alpha / (N + alpha) * C *
    (restoringRatio N alpha p C D) ^ (N / alpha)

theorem restoringRatio_pos {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    0 < restoringRatio N alpha p C D := by
  unfold restoringRatio
  positivity

theorem restoringScale_pos {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    0 < restoringScale N alpha p C D :=
  Real.rpow_pos_of_pos (restoringRatio_pos hN ha hp hC hD) _

theorem restoringScale_rpow {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    (restoringScale N alpha p C D) ^ alpha = restoringRatio N alpha p C D := by
  unfold restoringScale
  exact Real.rpow_inv_rpow (le_of_lt (restoringRatio_pos hN ha hp hC hD))
    (ne_of_gt ha)

/-- The exact scalar factorization after the two scaling laws are supplied. -/
theorem scalarPohozaev_scaled_factor {t : ℝ} (ht : 0 < t)
    (N alpha p C D : ℝ) :
    scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) =
      t ^ N * (N * C - (N + alpha) * t ^ alpha * D / (2 * p)) := by
  unfold scalarPohozaev
  rw [Real.rpow_add ht N alpha]
  ring

theorem scalarPohozaev_scaled_zero_iff {N alpha p C D t : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hD : 0 < D) (ht : 0 < t) :
    scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) = 0 ↔
      t ^ alpha = restoringRatio N alpha p C D := by
  rw [scalarPohozaev_scaled_factor ht]
  have htN : t ^ N ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht N)
  have hsum : N + alpha ≠ 0 := ne_of_gt (add_pos hN ha)
  rw [mul_eq_zero, or_iff_right htN]
  unfold restoringRatio
  constructor
  · intro h
    apply (eq_div_iff (mul_ne_zero hsum (ne_of_gt hD))).2
    field_simp [ne_of_gt hp] at h
    nlinarith only [h]
  · intro h
    have heq := (eq_div_iff (mul_ne_zero hsum (ne_of_gt hD))).1 h
    field_simp [ne_of_gt hp]
    nlinarith only [heq]

theorem restoringScale_pohozaev_zero {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    scalarPohozaev N alpha p
      ((restoringScale N alpha p C D) ^ N * C)
      ((restoringScale N alpha p C D) ^ (N + alpha) * D) = 0 := by
  apply (scalarPohozaev_scaled_zero_iff hN ha hp hD
    (restoringScale_pos hN ha hp hC hD)).2
  exact restoringScale_rpow hN ha hp hC hD

theorem restoringScale_unique {N alpha p C D t : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) (ht : 0 < t)
    (hP : scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) = 0) :
    t = restoringScale N alpha p C D := by
  apply (Real.rpow_left_inj (le_of_lt ht)
    (le_of_lt (restoringScale_pos hN ha hp hC hD)) (ne_of_gt ha)).1
  rw [(scalarPohozaev_scaled_zero_iff hN ha hp hD ht).1 hP,
    restoringScale_rpow hN ha hp hC hD]

/-- At any positive constraint scale the interaction term eliminates exactly. -/
theorem scalarEnergy_at_constraint_scale {N alpha p C D t : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (_ht : 0 < t)
    (hP : scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) = 0) :
    scalarEnergy p (t ^ N * C) (t ^ (N + alpha) * D) =
      alpha / (N + alpha) * t ^ N * C := by
  have hsum : N + alpha ≠ 0 := ne_of_gt (add_pos hN ha)
  unfold scalarPohozaev at hP
  unfold scalarEnergy
  field_simp [hsum, ne_of_gt hp] at hP ⊢
  nlinarith only [hP]

theorem restoringScale_rpow_dimension {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    (restoringScale N alpha p C D) ^ N =
      (restoringRatio N alpha p C D) ^ (N / alpha) := by
  unfold restoringScale
  rw [← Real.rpow_mul (le_of_lt (restoringRatio_pos hN ha hp hC hD))]
  congr 1
  ring

theorem restoringScale_energy {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    scalarEnergy p ((restoringScale N alpha p C D) ^ N * C)
      ((restoringScale N alpha p C D) ^ (N + alpha) * D) =
      restoredEnergy N alpha p C D := by
  rw [scalarEnergy_at_constraint_scale hN ha hp
    (restoringScale_pos hN ha hp hC hD)
    (restoringScale_pohozaev_zero hN ha hp hC hD),
    restoringScale_rpow_dimension hN ha hp hC hD]
  unfold restoredEnergy
  ring

def originalEnergy (C D : ℝ) : ℝ := C - D / 3

def originalPohozaev (C D : ℝ) : ℝ := 3 * C - 4 * D / 3

def originalScale (C D : ℝ) : ℝ := 9 * C / (4 * D)

def originalRestoredEnergy (C D : ℝ) : ℝ := (729 / 256 : ℝ) * C ^ 4 / D ^ 3

def originalGapRatio (C D : ℝ) : ℝ := D / (3 * C)

def originalGapCoefficient (C D : ℝ) : ℝ :=
  (16 * (originalGapRatio C D) ^ 2 + 8 * originalGapRatio C D + 3) /
    (256 * C * (originalGapRatio C D) ^ 3)

theorem originalEnergy_eq_scalarEnergy (C D : ℝ) :
    originalEnergy C D = scalarEnergy (3 / 2) C D := by
  unfold originalEnergy scalarEnergy
  norm_num

theorem originalPohozaev_eq_scalarPohozaev (C D : ℝ) :
    originalPohozaev C D = scalarPohozaev 3 1 (3 / 2) C D := by
  unfold originalPohozaev scalarPohozaev
  norm_num

theorem originalScale_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalScale C D := by
  unfold originalScale
  positivity

theorem originalRestoredEnergy_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalRestoredEnergy C D := by
  unfold originalRestoredEnergy
  positivity

theorem originalPohozaev_scaled_factor (C D t : ℝ) :
    originalPohozaev (t ^ 3 * C) (t ^ 4 * D) =
      t ^ 3 * (3 * C - 4 * t * D / 3) := by
  unfold originalPohozaev
  ring

theorem originalPohozaev_scaled_zero_iff {C D t : ℝ}
    (hD : 0 < D) (ht : 0 < t) :
    originalPohozaev (t ^ 3 * C) (t ^ 4 * D) = 0 ↔ t = originalScale C D := by
  rw [originalPohozaev_scaled_factor]
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero _ (ne_of_gt ht)
  rw [mul_eq_zero, or_iff_right ht3]
  unfold originalScale
  constructor
  · intro h
    apply (eq_div_iff (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hD))).2
    linarith
  · intro h
    have heq := (eq_div_iff
      (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hD))).1 h
    linarith

theorem originalScale_pohozaev_zero {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    originalPohozaev ((originalScale C D) ^ 3 * C)
      ((originalScale C D) ^ 4 * D) = 0 :=
  (originalPohozaev_scaled_zero_iff hD (originalScale_pos hC hD)).2 rfl

theorem originalScale_energy {C D : ℝ} (hD : 0 < D) :
    originalEnergy ((originalScale C D) ^ 3 * C)
      ((originalScale C D) ^ 4 * D) = originalRestoredEnergy C D := by
  unfold originalEnergy originalScale originalRestoredEnergy
  field_simp [ne_of_gt hD]
  ring

theorem originalRestoredEnergy_eq_scaled_cost {C D : ℝ} (hD : 0 < D) :
    originalRestoredEnergy C D = C * (originalScale C D) ^ 3 / 4 := by
  unfold originalRestoredEnergy originalScale
  field_simp [ne_of_gt hD]
  ring

theorem originalGapRatio_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalGapRatio C D := by
  unfold originalGapRatio
  positivity

theorem originalGapCoefficient_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalGapCoefficient C D := by
  have hy : 0 < originalGapRatio C D := originalGapRatio_pos hC hD
  unfold originalGapCoefficient
  positivity

/-- The source-normalized, exact positive-square correction, with no stationarity premise. -/
theorem original_energy_gap {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    originalRestoredEnergy C D - originalEnergy C D =
      (originalPohozaev C D) ^ 2 * originalGapCoefficient C D := by
  unfold originalRestoredEnergy originalEnergy originalPohozaev
    originalGapCoefficient originalGapRatio
  field_simp [ne_of_gt hC, ne_of_gt hD]
  ring

theorem originalEnergy_le_restoredEnergy {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D) :
    originalEnergy C D ≤ originalRestoredEnergy C D := by
  have hgap := original_energy_gap hC hD
  have hnonneg : 0 ≤ (originalPohozaev C D) ^ 2 * originalGapCoefficient C D :=
    mul_nonneg (sq_nonneg _) (le_of_lt (originalGapCoefficient_pos hC hD))
  linarith

theorem originalRestoredEnergy_eq_energy_iff {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D) :
    originalRestoredEnergy C D = originalEnergy C D ↔ originalPohozaev C D = 0 := by
  have hgap := original_energy_gap hC hD
  constructor
  · intro h
    rw [h, sub_self] at hgap
    have hsquare : (originalPohozaev C D) ^ 2 = 0 :=
      (mul_eq_zero.mp hgap.symm).resolve_right (ne_of_gt (originalGapCoefficient_pos hC hD))
    nlinarith only [hsquare]
  · intro h
    rw [h, zero_pow (by decide), zero_mul] at hgap
    linarith

theorem originalRestoredEnergy_spatial_invariant {C D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) :
    originalRestoredEnergy (s ^ 3 * C) (s ^ 4 * D) = originalRestoredEnergy C D := by
  unfold originalRestoredEnergy
  field_simp [ne_of_gt hD, ne_of_gt hs]

theorem originalScale_spatial_covariance {C D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) :
    originalScale (s ^ 3 * C) (s ^ 4 * D) = originalScale C D / s := by
  unfold originalScale
  field_simp [ne_of_gt hD, ne_of_gt hs]

theorem originalScale_eq_one_iff {C D : ℝ} (hD : 0 < D) :
    originalScale C D = 1 ↔ originalPohozaev C D = 0 := by
  unfold originalScale originalPohozaev
  rw [div_eq_iff
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hD))]
  constructor <;> intro h <;> linarith

theorem originalGapCoefficient_at_constraint {C D : ℝ}
    (hC : 0 < C) (hP : originalPohozaev C D = 0) :
    originalGapCoefficient C D = 1 / (6 * C) := by
  have hD : D = 9 * C / 4 := by unfold originalPohozaev at hP; linarith
  rw [hD]
  unfold originalGapCoefficient originalGapRatio
  field_simp [ne_of_gt hC]
  ring

end TfcTf000.Restoration
end
end

-- Conjectures.Tfc.Tf000.RestorationConsumer
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-function consumer of spatial restoration

This module uses the actual full-real L2/Lq competitor definition. Positive
local and interaction costs are explicit inputs; proving them in every source
class (including nonlocal well-definedness) remains a separate obligation.
No boundedness, radiality, H1, mass constraint or amplitude equivalence is added.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TfcTf000

theorem memLp_dilate {N : ℕ} {u : Profile N} {r : ℝ≥0∞}
    (hu : MemLp u r (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    MemLp (dilate t u) r (lebesgue N) := by
  have hmap : MemLp u r (Measure.map (fun x : Space N => t⁻¹ • x) (lebesgue N)) := by
    rw [lebesgue, map_addHaar_smul _ (inv_ne_zero ht.ne')]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (by fun_prop)

theorem AdmissibleFunction.dilate {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {t : ℝ} (ht : 0 < t) :
    AdmissibleFunction params (TfcTf000.dilate t u) :=
  ⟨memLp_dilate hu.1 ht, memLp_dilate hu.2 ht⟩

theorem NonzeroAE.dilate {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    {t : ℝ} (ht : 0 < t) : NonzeroAE (TfcTf000.dilate t u) := by
  intro hz
  apply hu
  have hz' : ∀ᵐ x ∂(volume : Measure (Space N)), TfcTf000.dilate t u x = 0 := hz
  have hcomp := (quasiMeasurePreserving_smul (volume : Measure (Space N)) ht.ne').ae hz'
  filter_upwards [hcomp] with x hx
  change u x = 0
  simpa only [TfcTf000.dilate, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hx

/-- Exact positive spatial restoration, not an allowed equivalence of solutions. -/
def originalRestoringScale (params : Parameters) (w : Profile params.N) : ℝ :=
  Restoration.restoringScale (params.N : ℝ) params.alpha params.p
    (localEnergy params w) (interaction params w)

theorem originalRestoringScale_pos {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    0 < originalRestoringScale params w := by
  have hN : 0 < (params.N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hparams.1)
  have hp : 0 < params.p := lt_trans
    (div_pos (add_pos hN hparams.2.1) hN) hparams.2.2.2.1
  exact Restoration.restoringScale_pos hN hparams.2.1 hp hC hD

theorem original_restoration_pohozaev {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    pohozaev params (dilate (originalRestoringScale params w) w) = 0 := by
  have hN : 0 < (params.N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hparams.1)
  have hp : 0 < params.p := lt_trans
    (div_pos (add_pos hN hparams.2.1) hN) hparams.2.2.2.1
  have ht := originalRestoringScale_pos hparams w hC hD
  rw [pohozaev_eq_localEnergy, localEnergy_dilate params w ht, interaction_dilate params w ht]
  simpa [Restoration.scalarPohozaev, originalRestoringScale, Real.rpow_natCast] using
    Restoration.restoringScale_pohozaev_zero hN hparams.2.1 hp hC hD

theorem original_restoration_energy {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    energy params (dilate (originalRestoringScale params w) w) =
      Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
        (localEnergy params w) (interaction params w) := by
  have hN : 0 < (params.N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hparams.1)
  have hp : 0 < params.p := lt_trans
    (div_pos (add_pos hN hparams.2.1) hN) hparams.2.2.2.1
  have ht := originalRestoringScale_pos hparams w hC hD
  rw [energy_eq_localEnergy, localEnergy_dilate params w ht, interaction_dilate params w ht]
  simpa [Restoration.scalarEnergy, originalRestoringScale, Real.rpow_natCast] using
    Restoration.restoringScale_energy hN hparams.2.1 hp hC hD

/-- The restored function is an actual competitor on its own constraint. -/
theorem original_restoration_competitor {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hw : AdmissibleFunction params w) (hnz : NonzeroAE w)
    (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    IsPohozaevCompetitor params (dilate (originalRestoringScale params w) w) := by
  have ht := originalRestoringScale_pos hparams w hC hD
  exact ⟨hw.dilate ht, hnz.dilate ht, original_restoration_pohozaev hparams w hC hD⟩

/-- Full-real global minimality applies to the restored original function.
The positive-cost assumptions are explicit analytic inputs, not conclusions
about every admissible profile. -/
theorem ground_le_restored_energy {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : Profile params.N)
    (hw : AdmissibleFunction params w) (hnz : NonzeroAE w)
    (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    energy params u ≤ Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params w) (interaction params w) := by
  rw [← original_restoration_energy hu.isAdmissible w hC hD]
  exact hu.minimizes _ (original_restoration_competitor hu.isAdmissible w hw hnz hC hD)

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.InteractionPositivity
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Strict positive original interaction and unrestricted restoration consumers

Claim TfcTf000-F017.  Every nonzero original admissible real L2 / Lq profile has
strictly positive interaction, using genuine universal Coulomb integrability
and the exact normalized kernel away from its null diagonal.  No equation or
Pohozaev constraint is used for this positivity result.

The actual spatial-restoration and ground-minimum consumers below obtain
their positive C,D inputs from the original hypotheses.  The frozen full-real
competitor predicate and the fixed coefficients are unchanged.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000

/-- Strict Coulomb positivity on the complete original real profile class.
Nonzero is interpreted in the almost-everywhere quotient. -/
theorem AdmissibleFunction.interaction_pos {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (hnz : NonzeroAE u) :
    0 < interaction params u := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hnonneg (z : Space params.N × Space params.N) :
      0 ≤ absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg (u z.1)) _)
      (mul_nonneg (rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N _)
        (Real.rpow_nonneg (abs_nonneg (u z.2)) _))
  have hDnonneg : 0 ≤ interaction params u := by
    rw [hu.interaction_eq_coulomb hp]
    exact integral_nonneg hnonneg
  have hDne : interaction params u ≠ 0 := by
    intro hzero
    have hproduct_zero : (fun z : Space params.N × Space params.N =>
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
        =ᵐ[(lebesgue params.N).prod (lebesgue params.N)] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hnonneg) (hu.coulomb_integrable hp)).1
      rw [← hu.interaction_eq_coulomb hp]
      exact hzero
    have hrows := MeasureTheory.Measure.ae_ae_of_ae_prod hproduct_zero
    apply hnz
    filter_upwards [hrows] with x hx
    change u x = 0
    by_contra hux
    have hfirst : 0 < absPow params.p u x :=
      Real.rpow_pos_of_pos (abs_pos.mpr hux) _
    apply hnz
    have haway : ∀ᵐ y ∂lebesgue params.N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne x
    filter_upwards [hx, haway] with y hxy_zero hyx
    change u y = 0
    by_contra huy
    have hsecond : 0 < absPow params.p u y :=
      Real.rpow_pos_of_pos (abs_pos.mpr huy) _
    have hdiff : x - y ≠ 0 := by
      intro hdiff_zero
      exact hyx (sub_eq_zero.mp hdiff_zero).symm
    have hkernel := rieszKernel_pos_of_ne_zero hp.alpha_pos hp.alpha_lt_N hdiff
    have hpositive := mul_pos hfirst (mul_pos hkernel hsecond)
    change absPow params.p u x *
      (rieszKernel params.N params.alpha (x - y) * absPow params.p u y) = 0 at hxy_zero
    exact hpositive.ne' hxy_zero
  exact lt_of_le_of_ne hDnonneg hDne.symm

/-- Every original admissible nonzero profile has a positive actual restoring
scale; both positive costs are consequences rather than added premises. -/
theorem AdmissibleFunction.restoringScale_pos {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    0 < originalRestoringScale params w :=
  originalRestoringScale_pos hp w (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- The exact restored original profile has its own Pohozaev functional zero. -/
theorem AdmissibleFunction.restoration_pohozaev {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    pohozaev params (TfcTf000.dilate (originalRestoringScale params w) w) = 0 :=
  original_restoration_pohozaev hp w
    (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- The actual restored function's energy equals the frozen scalar restored
energy on every original admissible nonzero real profile. -/
theorem AdmissibleFunction.restoration_energy {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    energy params (TfcTf000.dilate (originalRestoringScale params w) w) =
      Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
        (localEnergy params w) (interaction params w) :=
  original_restoration_energy hp w
    (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- Complete S1 legal-competitor consumer: all nonzero real original L2 / Lq
profiles restore into the unchanged full-real own-P comparison class. -/
theorem AdmissibleFunction.restoration_competitor {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    IsPohozaevCompetitor params (TfcTf000.dilate (originalRestoringScale params w) w) :=
  original_restoration_competitor hp w hw hnz
    (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- Original full-real global minimality against every restored original
admissible nonzero profile, with no separate positive-cost hypotheses. -/
theorem IsGroundState.le_restored_energy {params : Parameters}
    {u w : Profile params.N} (hu : IsGroundState params u)
    (hw : AdmissibleFunction params w) (hnz : NonzeroAE w) :
    energy params u ≤ Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params w) (interaction params w) :=
  ground_le_restored_energy hu w hw hnz
    (hw.localEnergy_pos hu.isAdmissible hnz) (hw.interaction_pos hu.isAdmissible hnz)

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.EquationEquivalence
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Signed-source and nonnegative Thomas--Fermi equation equivalence

Claim TfcTf000-F009-nonnegative-equation-equivalence, source-domain bridge WD-04.
The original GHLM (TF), p. 3, uses |u|^(q-2)u and |u|^(p-2)u. On the original
nonnegative a.e. class and strict admissible parameters these are exactly
u^(q-1) and u^(p-1), including u = 0 and 1 < p < 2.

The imported local-integrability module supplies parameter consequences only.
This file imposes no extra regularity, sign, or integrability assumption on
the original function class and proves no HLS or uniqueness statement.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000

/-- A common scalar power step, including s = 0. The exponent needs only
r > 0, so it applies both to the original p/q powers and to p-1 when 1<p<2. -/
theorem rpow_sub_one_mul_of_nonneg (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) :
    s ^ (r - 1) * s = s ^ r := by
  have he : (r - 1) + 1 ≠ 0 := by
    simpa only [sub_add_cancel] using hr.ne'
  calc
    s ^ (r - 1) * s = s ^ ((r - 1) + 1) := (Real.rpow_add_one' hs he).symm
    _ = s ^ r := by rw [sub_add_cancel]

/-- The source signed factor on a nonnegative scalar, including its zero
value and the negative intermediate exponent r-2 when 1<r<2. -/
theorem abs_rpow_sub_two_mul_of_nonneg (s r : ℝ) (hs : 0 ≤ s) (hr : 1 < r) :
    |s| ^ (r - 2) * s = s ^ (r - 1) := by
  rw [abs_of_nonneg hs]
  have he : r - 2 = (r - 1) - 1 := by ring
  rw [he]
  exact rpow_sub_one_mul_of_nonneg s (r - 1) hs (sub_pos.mpr hr)

/-- The literal signed factors of the original fixed-coefficient source (TF).
This is the same potential and explicit Lebesgue measure as the frozen core.
The source's zero nonlinear value is respected by multiplication by u itself. -/
def SatisfiesSignedEquation (params : Parameters) (u : Profile params.N) : Prop :=
  ∀ᵐ x ∂lebesgue params.N,
    u x + |u x| ^ (params.q - 2) * u x =
      potential params u x * (|u x| ^ (params.p - 2) * u x)

/-- Exact equation equivalence on the existing original nonnegative a.e.
class. It asserts no equivalence of nonnegative powers on negative profiles. -/
theorem satisfiesSignedEquation_iff {params : Parameters} {u : Profile params.N}
    (hparams : params.IsAdmissible) (hnonneg : NonnegativeAE u) :
    SatisfiesSignedEquation params u ↔ SatisfiesEquation params u := by
  have hq : 1 < params.q := lt_trans (by norm_num : (1 : ℝ) < 2) hparams.q_gt_two
  unfold SatisfiesSignedEquation SatisfiesEquation
  constructor
  · intro h
    filter_upwards [hnonneg, h] with x hx heq
    rw [abs_rpow_sub_two_mul_of_nonneg (u x) params.q hx hq,
      abs_rpow_sub_two_mul_of_nonneg (u x) params.p hx hparams.p_gt_one] at heq
    exact heq
  · intro h
    filter_upwards [hnonneg, h] with x hx heq
    rw [abs_rpow_sub_two_mul_of_nonneg (u x) params.q hx hq,
      abs_rpow_sub_two_mul_of_nonneg (u x) params.p hx hparams.p_gt_one]
    exact heq

/-- A full original-class consumer: the core solution predicate is precisely
the L2/Lq, nonnegative, nonzero a.e. class satisfying the source signed (TF). -/
theorem isSolution_iff_signedEquation {params : Parameters} {u : Profile params.N}
    (hparams : params.IsAdmissible) :
    IsSolution params u ↔
      AdmissibleFunction params u ∧ NonnegativeAE u ∧ NonzeroAE u ∧
        SatisfiesSignedEquation params u := by
  constructor
  · rintro ⟨hmem, hnonneg, hnonzero, heq⟩
    exact ⟨hmem, hnonneg, hnonzero, (satisfiesSignedEquation_iff hparams hnonneg).2 heq⟩
  · rintro ⟨hmem, hnonneg, hnonzero, heq⟩
    exact ⟨hmem, hnonneg, hnonzero, (satisfiesSignedEquation_iff hparams hnonneg).1 heq⟩

theorem IsSolution.satisfiesSignedEquation {params : Parameters} {u : Profile params.N}
    (h : IsSolution params u) (hparams : params.IsAdmissible) :
    SatisfiesSignedEquation params u :=
  (satisfiesSignedEquation_iff hparams h.2.1).2 h.2.2.2

/-- Every state in the existing original-ground predicate satisfies the literal
signed equation. Ground-state nonemptiness is neither assumed nor asserted. -/
theorem IsGroundState.satisfiesSignedEquation {params : Parameters} {u : Profile params.N}
    (h : IsGroundState params u) : SatisfiesSignedEquation params u :=
  h.isSolution.satisfiesSignedEquation h.isAdmissible

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.ConstraintConsequences
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual original-function consequences of the Pohozaev constraint

The original class, fixed coefficients and every real competitor are unchanged.
These are consumers of the already defined functionals, not existence or
uniqueness results. The universal Riesz finiteness interface remains separately
open; no undefined integral is silently asserted to be finite in this file.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000

theorem IsPohozaevCompetitor.cost_balance {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) :
    (params.N : ℝ) * localEnergy params u =
      ((params.N : ℝ) + params.alpha) * interaction params u / (2 * params.p) := by
  have hP := hu.2.2
  rw [pohozaev_eq_localEnergy] at hP
  exact sub_eq_zero.mp hP

theorem IsPohozaevCompetitor.interaction_pos {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    0 < interaction params u := by
  by_contra! hD
  have hfrac : ((params.N : ℝ) + params.alpha) * interaction params u /
      (2 * params.p) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hparams.N_add_alpha_pos.le hD)
      (mul_nonneg (by norm_num) hparams.p_pos.le)
  have hleft := mul_pos hparams.N_pos_real (hu.localEnergy_pos hparams)
  rw [hu.cost_balance] at hleft
  exact (not_lt_of_ge hfrac) hleft

theorem IsPohozaevCompetitor.outer_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    Integrable (fun x => potential params u x * absPow params.p u x) (lebesgue params.N) := by
  by_contra h
  have hz : interaction params u = 0 := integral_undef h
  exact (hu.interaction_pos hparams).ne' hz

theorem IsPohozaevCompetitor.energy_eq_local {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    energy params u = params.alpha / ((params.N : ℝ) + params.alpha) *
      localEnergy params u := by
  rw [energy_eq_localEnergy, div_mul_eq_mul_div]
  apply (eq_div_iff hparams.N_add_alpha_pos.ne').2
  calc
    (localEnergy params u - interaction params u / (2 * params.p)) *
        ((params.N : ℝ) + params.alpha) =
      ((params.N : ℝ) + params.alpha) * localEnergy params u -
        ((params.N : ℝ) + params.alpha) * interaction params u / (2 * params.p) := by ring
    _ = params.alpha * localEnergy params u := by rw [← hu.cost_balance]; ring

theorem IsPohozaevCompetitor.energy_pos {params : Parameters} {u : Profile params.N}
    (hu : IsPohozaevCompetitor params u) (hparams : params.IsAdmissible) :
    0 < energy params u := by
  rw [hu.energy_eq_local hparams]
  exact mul_pos (div_pos hparams.alpha_pos hparams.N_add_alpha_pos)
    (hu.localEnergy_pos hparams)

theorem IsGroundState.common_energy {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    energy params u = energy params v :=
  le_antisymm (hu.minimizes v hv.isPohozaevCompetitor)
    (hv.minimizes u hu.isPohozaevCompetitor)

theorem IsGroundState.common_localEnergy {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    localEnergy params u = localEnergy params v := by
  have he := hu.common_energy hv
  rw [hu.isPohozaevCompetitor.energy_eq_local hu.isAdmissible,
    hv.isPohozaevCompetitor.energy_eq_local hv.isAdmissible] at he
  exact (mul_left_cancel₀ (div_ne_zero hu.isAdmissible.alpha_pos.ne'
    hu.isAdmissible.N_add_alpha_pos.ne')) he

theorem IsGroundState.common_interaction {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    interaction params u = interaction params v := by
  have he := hu.common_energy hv
  simp only [energy_eq_localEnergy, hu.common_localEnergy hv] at he
  have hd : interaction params u / (2 * params.p) = interaction params v / (2 * params.p) :=
    by linarith only [he]
  exact (div_left_inj' (mul_ne_zero (by norm_num) hu.isAdmissible.p_pos.ne')).mp hd

/-- Multiplication of the original equation by u is legitimate a.e., including
its zero set. No differentiability or testing-class assumption is introduced. -/
theorem IsSolution.interaction_integrand_eq_local {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    (fun x => potential params u x * absPow params.p u x) =ᵐ[lebesgue params.N]
      (fun x => |u x| ^ 2 + absPow params.q u x) := by
  filter_upwards [hu.2.1, hu.2.2.2] with x hx heq
  have hm := congrArg (fun z : ℝ => z * u x) heq
  rw [add_mul, mul_assoc,
    rpow_sub_one_mul_of_nonneg (u x) params.q hx hparams.q_pos,
    rpow_sub_one_mul_of_nonneg (u x) params.p hx hparams.p_pos] at hm
  simpa only [absPow, abs_of_nonneg hx, pow_two] using hm.symm

theorem IsSolution.outer_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    Integrable (fun x => potential params u x * absPow params.p u x) (lebesgue params.N) :=
  (hu.1.massL2_integrable.add (hu.1.localLq_integrable hparams.q_pos)).congr
    (hu.interaction_integrand_eq_local hparams).symm

/-- The actual equation gives the original Nehari identity (GHLM (1.7)). -/
theorem IsSolution.nehari {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    interaction params u = massL2 u + localLq params.q u := by
  unfold interaction
  rw [integral_congr_ae (hu.interaction_integrand_eq_local hparams),
    integral_add hu.1.massL2_integrable (hu.1.localLq_integrable hparams.q_pos)]
  rfl

/-- All original ground states at one fixed parameter tuple have the same
L2 mass. This is not equality of their profiles. -/
theorem IsGroundState.common_massL2 {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) : massL2 u = massL2 v := by
  have hc := hu.common_localEnergy hv
  unfold localEnergy at hc
  field_simp [hu.isAdmissible.q_pos.ne'] at hc
  have hs : massL2 u + localLq params.q u = massL2 v + localLq params.q v := by
    rw [← hu.isSolution.nehari hu.isAdmissible, ← hv.isSolution.nehari hv.isAdmissible]
    exact hu.common_interaction hv
  have hprod : (params.q - 2) * (massL2 u - massL2 v) = 0 := by
    linear_combination hc - 2 * hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (sub_pos.mpr hu.isAdmissible.q_gt_two).ne')

theorem IsGroundState.common_localLq {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    localLq params.q u = localLq params.q v := by
  have hs : massL2 u + localLq params.q u = massL2 v + localLq params.q v := by
    rw [← hu.isSolution.nehari hu.isAdmissible, ← hv.isSolution.nehari hv.isAdmissible]
    exact hu.common_interaction hv
  rw [hu.common_massL2 hv] at hs
  exact add_left_cancel hs

/-- The equation itself excludes a totalized-zero potential wherever u is
positive. This does not assert inner finiteness on the zero set of u. -/
theorem IsSolution.potential_integrable_on_positive {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) :
    ∀ᵐ x ∂lebesgue params.N, 0 < u x →
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) (lebesgue params.N) := by
  filter_upwards [hu.2.2.2] with x heq hx
  by_contra hbad
  have hz : potential params u x = 0 := integral_undef hbad
  rw [hz, zero_mul] at heq
  have hpower := Real.rpow_nonneg hx.le (params.q - 1)
  linarith

/-- Every original solution has a genuinely integrable two-point Coulomb
integrand. At zero-density points the full row vanishes; at positive points
the equation pays inner integrability. This is not universal HLS on L2/Lq. -/
theorem IsSolution.coulomb_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    Integrable (fun z : Space params.N × Space params.N =>
      absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hrho : AEStronglyMeasurable (absPow params.p u) (lebesgue params.N) := by
    unfold absPow
    simpa only [Real.norm_eq_abs] using
      (Real.continuous_rpow_const hparams.p_pos.le).comp_aestronglyMeasurable
        hu.1.1.aestronglyMeasurable.norm
  have hk : Measurable (fun z : Space params.N × Space params.N =>
      rieszKernel params.N params.alpha (z.1 - z.2)) :=
    (rieszKernel_measurable params.N params.alpha).comp (measurable_fst.sub measurable_snd)
  have hmeas := hrho.comp_fst.mul (hk.aestronglyMeasurable.mul hrho.comp_snd)
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [hu.2.1, hu.potential_integrable_on_positive] with x hx hp
    by_cases hz : u x = 0
    · simp [absPow, hz, Real.zero_rpow hparams.p_pos.ne']
    · exact (hp (lt_of_le_of_ne hx (Ne.symm hz))).const_mul (absPow params.p u x)
  · have hnorm : (fun x => ∫ y,
        ‖absPow params.p u x *
          (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)‖
          ∂lebesgue params.N) =
        (fun x => potential params u x * absPow params.p u x) := by
      funext x
      calc
        (∫ y, ‖absPow params.p u x *
          (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)‖
          ∂lebesgue params.N) =
          ∫ y, absPow params.p u x *
            (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
            ∂lebesgue params.N := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun y => Real.norm_of_nonneg
                (mul_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)
                  (mul_nonneg (rieszKernel_nonneg hparams.alpha_pos hparams.alpha_lt_N _)
                    (Real.rpow_nonneg (abs_nonneg (u y)) _))))
        _ = absPow params.p u x * potential params u x := integral_const_mul _ _
        _ = potential params u x * absPow params.p u x := mul_comm _ _
    change Integrable (fun x => ∫ y,
      ‖absPow params.p u x *
        (rieszKernel params.N params.alpha (x - y) * absPow params.p u y)‖
      ∂lebesgue params.N) (lebesgue params.N)
    rw [hnorm]
    exact hu.outer_integrable hparams

/-- Finite-product-integral interpretation of the original Coulomb energy on
actual solutions, with the literal kernel and no diagonal modification. -/
theorem IsSolution.interaction_eq_coulomb {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hparams : params.IsAdmissible) :
    interaction params u =
      ∫ z : Space params.N × Space params.N,
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  rw [integral_prod _ (hu.coulomb_integrable hparams)]
  unfold interaction
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change potential params u x * absPow params.p u x =
      ∫ y, absPow params.p u x *
        (rieszKernel params.N params.alpha (x - y) * absPow params.p u y) ∂lebesgue params.N
    rw [integral_const_mul]
    exact mul_comm _ _)

end TfcTf000
end
end

-- Conjectures.Tfc.Tf000.FixedCostInteraction
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The original full-P minimizer maximizes interaction at fixed local cost

Claim TfcTf000-F029, source symmetry-argument.md Sections 2--3.
This is an author draft pending root promotion and an actual guarded formal check.
Every profile and competitor below is in the unchanged real L2 / Lq domain.
Interaction positivity and restoration are proved imported consequences, not
extra finiteness assumptions. No rearrangement or symmetry theorem is assumed.
-/

noncomputable section


namespace TfcTf000

/-- At positive fixed local cost, the exact restored energy decreases strictly
when the actual interaction increases. -/
theorem Restoration.restoredEnergy_lt_of_interaction_lt {N alpha p C D₁ D₂ : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (hC : 0 < C)
    (hD₁ : 0 < D₁) (hD : D₁ < D₂) :
    Restoration.restoredEnergy N alpha p C D₂ <
      Restoration.restoredEnergy N alpha p C D₁ := by
  have hsum : 0 < N + alpha := add_pos hN ha
  have hnum : 0 < 2 * p * N * C := by positivity
  have hratio : Restoration.restoringRatio N alpha p C D₂ <
      Restoration.restoringRatio N alpha p C D₁ := by
    unfold Restoration.restoringRatio
    exact div_lt_div_of_pos_left hnum (mul_pos hsum hD₁)
      (mul_lt_mul_of_pos_left hD hsum)
  have hratio₂ : 0 < Restoration.restoringRatio N alpha p C D₂ :=
    Restoration.restoringRatio_pos hN ha hp hC (lt_trans hD₁ hD)
  have hpower := Real.rpow_lt_rpow hratio₂.le hratio (div_pos hN ha)
  unfold Restoration.restoredEnergy
  exact mul_lt_mul_of_pos_left hpower (mul_pos (div_pos ha hsum) hC)

/-- A profile already on its own Pohozaev manifold has restored energy exactly
equal to its original energy, at the same fixed coefficients. -/
theorem IsPohozaevCompetitor.restoredEnergy_eq_energy {params : Parameters}
    {u : Profile params.N} (hu : IsPohozaevCompetitor params u)
    (hp : params.IsAdmissible) :
    Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = energy params u := by
  have hD : 0 < interaction params u := hu.interaction_pos hp
  have hden : ((params.N : ℝ) + params.alpha) * interaction params u ≠ 0 :=
    mul_ne_zero hp.N_add_alpha_pos.ne' hD.ne'
  have hratio : Restoration.restoringRatio (params.N : ℝ) params.alpha params.p
      (localEnergy params u) (interaction params u) = 1 := by
    unfold Restoration.restoringRatio
    apply (div_eq_one_iff_eq hden).2
    have hbalance := (eq_div_iff (mul_ne_zero two_ne_zero hp.p_pos.ne')).1
      hu.cost_balance
    nlinarith only [hbalance]
  rw [Restoration.restoredEnergy, hratio, Real.one_rpow, mul_one,
    hu.energy_eq_local hp]

/-- The full original minimizer comparison alone forces maximal interaction at
fixed C. The compared profile may be any real, nonzero L2 / Lq profile and need
not solve the equation or already lie on P. -/
theorem IsPohozaevCompetitor.interaction_le_of_localEnergy_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsPohozaevCompetitor params u)
    (hp : params.IsAdmissible)
    (hmin : ∀ w : Profile params.N, IsPohozaevCompetitor params w →
      energy params u ≤ energy params w)
    (hv : AdmissibleFunction params v) (hvzero : NonzeroAE v)
    (hC : localEnergy params v = localEnergy params u) :
    interaction params v ≤ interaction params u := by
  by_contra! hD
  have hbound : energy params u ≤ Restoration.restoredEnergy
      (params.N : ℝ) params.alpha params.p
      (localEnergy params v) (interaction params v) := by
    have h := hmin (dilate (originalRestoringScale params v) v)
      (hv.restoration_competitor hp hvzero)
    rwa [hv.restoration_energy hp hvzero] at h
  have hstrict := Restoration.restoredEnergy_lt_of_interaction_lt
    hp.N_pos_real hp.alpha_pos hp.p_pos (hu.localEnergy_pos hp)
    (hu.interaction_pos hp) hD
  rw [hC, ← hu.restoredEnergy_eq_energy hp] at hbound
  exact (not_lt_of_ge hbound) hstrict

/-- An actual original ground state maximizes its literal Gamma-Riesz
interaction against every original real nonzero profile of the same local cost.
This is source Section 3's variational core, not a rearrangement assertion. -/
theorem IsGroundState.interaction_le_of_localEnergy_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u)
    (hv : AdmissibleFunction params v) (hvzero : NonzeroAE v)
    (hC : localEnergy params v = localEnergy params u) :
    interaction params v ≤ interaction params u :=
  hu.isPohozaevCompetitor.interaction_le_of_localEnergy_eq hu.isAdmissible
    (fun w hw => hu.minimizes w hw) hv hvzero hC

end TfcTf000
end
end

end TF153Prior
