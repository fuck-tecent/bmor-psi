import Conjectures.Tfc.Tf000.LocalIntegrability
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
