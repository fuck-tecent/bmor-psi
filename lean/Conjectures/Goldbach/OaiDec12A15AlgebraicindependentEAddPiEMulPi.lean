import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
Sources in lean/OAI/NumberTheory/Transcendence/
  Fields/Pair.lean, Exponential/Numerical/Independence.lean and Exponential/EulerPi.lean
Changes for Goldbach A15 and 4.36.0: specialize the replacement argument
to fields in the first universe and obtain the input pair from A14 at one.
-/

namespace GoldbachSymmetricPair
open IntermediateField

variable {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}

open Polynomial in
theorem root_of_sum_product {K : IntermediateField F E}
    (ha : x + y ∈ K) (hm : x * y ∈ K) : IsAlgebraic K x := by
  refine ⟨X^2 + (C ⟨_, hm⟩ - C ⟨_, ha⟩ * X), ?_, ?_⟩
  · intro hz
    have := congrArg (fun p : Polynomial K => p.coeff 2) hz
    simp at this
  · simp
    ring

theorem sum_product (h : AlgebraicIndependent F ![x, y]) :
    AlgebraicIndependent F ![x+y, x*y] := by
  apply h.replace_finite
  let K := adjoin F (Set.range ![x+y, x*y])
  have ha : x + y ∈ K := subset_adjoin F _ ⟨0, rfl⟩
  have hm : x * y ∈ K := subset_adjoin F _ ⟨1, rfl⟩
  intro i
  fin_cases i
  · exact root_of_sum_product ha hm
  · exact root_of_sum_product ((add_comm x y) ▸ ha : y + x ∈ K) ((mul_comm x y) ▸ hm)

end GoldbachSymmetricPair


theorem Conjectures.Goldbach.OaiDec12A15AlgebraicindependentEAddPiEMulPi : (by
  classical
  exact
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)]) := by
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_one]
  exact GoldbachSymmetricPair.sum_product
    (Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi 1 (one_mem _) one_ne_zero)
