import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Common.DirichletBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.BernoulliRegular.Defs

/-
Adapted from https://github.com/CBirkbeck/AINTLIB/blob/160e446617a2168c34c95bbe7a76c4105b392434/projects/FltRegularBernoulli/BernoulliRegular/LValueAtOne/DirichletBounds.lean
Apache License 2.0.
-/

section

noncomputable section

open scoped BigOperators Topology

namespace BernoulliRegular


lemma norm_sum_range_smul_le_of_antitone_of_nonneg_of_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} {z : ℕ → E} {B : ℝ}
    (ha : Antitone a) (ha_nonneg : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, ‖∑ i ∈ Finset.range n, z i‖ ≤ B) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, a i • z i‖ ≤ B * a 0 :=
  AintlibDirichlet.norm_sum_range_smul_le_of_antitone_of_nonneg_of_bounded
    ha ha_nonneg hbound n


lemma norm_sum_range_shift_le_of_bounded
    {E : Type*} [NormedAddCommGroup E]
    {z : ℕ → E} {B : ℝ}
    (hbound : ∀ n, ‖∑ i ∈ Finset.range n, z i‖ ≤ B) (m n : ℕ) :
    ‖∑ i ∈ Finset.range n, z (m + i)‖ ≤ 2 * B :=
  AintlibDirichlet.norm_sum_range_shift_le_of_bounded hbound m n


lemma norm_sum_range_shift_smul_le_of_antitone_of_nonneg_of_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} {z : ℕ → E} {B : ℝ}
    (ha : Antitone a) (ha_nonneg : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, ‖∑ i ∈ Finset.range n, z i‖ ≤ B) (m n : ℕ) :
    ‖∑ i ∈ Finset.range n, a (m + i) • z (m + i)‖ ≤ (2 * B) * a m :=
  AintlibDirichlet.norm_sum_range_shift_smul_le_of_antitone_of_nonneg_of_bounded
    ha ha_nonneg hbound m n

end BernoulliRegular
