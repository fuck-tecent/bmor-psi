import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.MixedPoisson
import Conjectures.EmberEdisonNumberTheory.OaiCubicGramCharacterEstimate.Reciprocity
import Conjectures.EmberEdisonNumberTheory.OaiCubicGaussSquarefreeNorm.SquarefreeGauss

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
open scoped BigOperators
namespace OAI.CubicFirstMoment

open Classical

lemma cubicSymbol_cube_indicator {z : Eisenstein} (hz : primary z) (j : Eisenstein) :
    cubicSymbol z (j^3) = if IsCoprime z j then 1 else 0 := by
  have hpow : cubicSymbol z (j ^ 3) = cubicSymbol z j ^ 3 := by
    rw [show (j ^ 3 : Eisenstein) = (j * j) * j by ring,
      cubicSymbol_mul_upper hz (j * j) j, cubicSymbol_mul_upper hz j j] <;> ring
  rw [hpow]
  by_cases hj : IsCoprime z j
  · rw [ite_eq_left hj,cubicSymbol_cube_of_isCoprime hz j hj]
  · rw [ite_eq_right hj,cubicSymbol_eq_zero_of_not_isCoprime hz hj,zero_pow (by norm_num : (3:ℕ) ≠ 0)]

theorem cubicSymbol_sum_cube_factor
    (S : Finset Eisenstein) (hS : ∀ z ∈ S, primary z)
    (v e j : Eisenstein) (w : Eisenstein → ℂ) :
    (∑ z ∈ S.filter (fun z => IsCoprime z e), w z * cubicSymbol z (v * j^3)) =
      ∑ z ∈ S.filter (fun z => IsCoprime z (e * j)), w z * cubicSymbol z v := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  have hcop : IsCoprime z (e * j) ↔ IsCoprime z e ∧ IsCoprime z j :=
    ⟨fun h => ⟨h.of_mul_right_left, h.of_mul_right_right⟩,
      fun h => h.1.mul_right h.2⟩
  rw [cubicSymbol_mul_upper (hS z hz), cubicSymbol_cube_indicator (hS z hz)]
  by_cases he : IsCoprime z e <;> by_cases hj : IsCoprime z j <;>
    simp [hcop, he, hj]

end OAI.CubicFirstMoment
end
