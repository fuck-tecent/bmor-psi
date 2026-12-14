import Conjectures.EmberEdisonNumberTheory.OaiDuffinSchaefferDyadicBlocks.Reductions

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDuffinSchaefferDyadicBlocks :
    (∀ (γ : ℝ) (ψ : ℕ → ℝ), (∀ q, 0 ≤ ψ q) →
      Filter.Tendsto (fun K : ℕ => (Finset.Icc 1 K).sum
        (fun q => (Nat.totient q : ℝ) / (q : ℝ) * ψ q)) Filter.atTop Filter.atTop →
      (¬ Filter.Eventually (fun x : ℝ =>
        Set.Infinite {q : ℕ | 0 < q ∧ ‖(((q : ℝ) * x - γ : ℝ) : UnitAddCircle)‖ < ψ q})
        (MeasureTheory.ae MeasureTheory.volume)) →
      ∀ w : ℝ, 0 < w → ∃ χ : ℕ → ℝ,
        (∀ q, 0 ≤ χ q) ∧ (∀ q, ψ q / 2 ≤ χ q ∧ χ q ≤ ψ q) ∧
        (∀ q, χ q / (q : ℝ) = 0 ∨ ∃ k : ℤ, χ q / (q : ℝ) = (2 : ℝ) ^ k) ∧
        Filter.Tendsto χ Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun K : ℕ => (Finset.Icc 1 K).sum
          (fun q => (Nat.totient q : ℝ) / (q : ℝ) * χ q)) Filter.atTop Filter.atTop ∧
        ∃ A : Set ℝ, ∃ B : ℕ → Finset ℕ,
          MeasurableSet A ∧ 0 < MeasureTheory.volume A ∧ MeasureTheory.volume A < ⊤ ∧
          (∀ j, (B j).Nonempty ∧ (∀ q ∈ B j, j ≤ q ∧ 0 < q ∧ 0 < χ q) ∧
            w ≤ (B j).sum (fun q => (Nat.totient q : ℝ) / (q : ℝ) * χ q) ∧
            (B j).sum (fun q => (Nat.totient q : ℝ) / (q : ℝ) * χ q) ≤ 2 * w) ∧
          Pairwise (fun i j => Disjoint (B i) (B j)) ∧
          (∀ ε : ℝ, 0 < ε → Filter.Eventually
            (fun j => ∀ q ∈ B j, χ q / (q : ℝ) < ε) Filter.atTop) ∧
          ∀ x ∈ A, ∀ j, ∀ q ∈ B j, ¬ ‖(((q : ℝ) * x - γ : ℝ) : UnitAddCircle)‖ < χ q) := by
  intro γ ψ hψ hdiv hfail w hw
  have h := OAI.WeakInhomogeneousDS.counterexample_reduction γ ψ hψ hdiv hfail (w := w) hw
  exact h
