import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded

noncomputable section
open MvPolynomial

def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

lemma ratioField_smul (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) {t : E} (ht : t ≠ 0) :
    ratioField F (t • a) = ratioField F a := by
  simp only [ratioField, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]

namespace HigherAbc

variable {n : ℕ}

lemma avoiding (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℚ} (hP : P ≠ 0) :
    ∃ a : Fin (n + 1) → ℚ, ∑ i, a i = 0 ∧ (∀ i, a i ≠ 0) ∧ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  rw [Ne, funext_set_iff (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)] at hP
  push Not at hP
  obtain ⟨x, hx, hP⟩ := hP
  rw [map_zero] at hP
  have xpos (i) : 0 < x i := hx _ trivial
  have : NeZero n := ⟨by omega⟩
  refine ⟨Fin.snoc x (-(∑ i, x i)), ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last, neg_ne_zero]
      exact (Finset.sum_pos (fun i _ => xpos i) Finset.univ_nonempty).ne'
    · rw [Fin.snoc_castSucc]
      exact (xpos i).ne'
  · rw [aeval_eq_eval]
    simpa [Function.comp_def] using hP


end HigherAbc
end
end OAI.NumberTheory.Vojta.Unbounded
