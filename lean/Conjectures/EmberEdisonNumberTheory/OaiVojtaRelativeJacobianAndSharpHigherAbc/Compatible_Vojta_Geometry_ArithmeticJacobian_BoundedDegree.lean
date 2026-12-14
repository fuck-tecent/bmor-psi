import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter

section Dimension

variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField

lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

include E in
lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Module.Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]

end Dimension

lemma no_bad {ι : Type} {A : ι → Type} [∀ i, Nonempty (A i)] {u : Ultrafilter ι}
    {f : ∀ i, A i → ℝ} {B : ι → ℝ}
    (h : ∀ a : ∀ i, A i, ¬ ∀ᶠ i in u, B i < f i (a i)) :
    ∀ᶠ i in u, ∀ x, f i x ≤ B i := by
  by_contra bad
  rw [Filter.not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  exact h (fun i => Classical.epsilon fun x => B i < f i x)
    (bad.mono fun _ => Classical.epsilon_spec)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
