import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Bounds.PaddingDeletionComparison

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Bounds.VariableWindowComparison

-/

namespace OAI

namespace TwoPointCorrelations

open Finset

lemma finite_interval_family_error {ι β : Type*} [Fintype β]
    (I : Finset ι) (μ : FiniteLaw β) (a N : ι → ℕ)
    (f : ι → ℤ → ℝ) (g : ι → β → ℝ) (ε : ι → ℝ)
    (h : ∀ i ∈ I, |uniformAverage (fun x : Fin (N i) => f i (a i + x.val)) -
      μ.average (g i)| ≤ ε i) :
    |(∑ i ∈ I, uniformAverage (fun x : Fin (N i) => f i (a i + x.val))) -
      μ.average (fun x => ∑ i ∈ I, g i x)| ≤ ∑ i ∈ I, ε i := by
  rw [μ.average_finset_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

lemma finset_sum_error {ι : Type*} (I : Finset ι) (f g ε : ι → ℝ)
    (h : ∀ i ∈ I, |f i - g i| ≤ ε i) :
    |(∑ i ∈ I, f i) - ∑ i ∈ I, g i| ≤ ∑ i ∈ I, ε i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

end TwoPointCorrelations

end OAI
