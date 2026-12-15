import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG02BonferroniEstimates.Sieve.BonferroniEstimates
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG02BonferroniEstimates.Sieve.BonferroniHybrid

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/BonferroniHybrid.lean#L7
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG02BonferroniEstimates :
    ∀ (Q₁ P₂ : Finset ℕ) (n m : ℕ) (_hdisj : Disjoint Q₁ P₂),
      let dividesAll : Finset ℕ → ℕ → Prop := fun S k => ∀ p ∈ S, p ∣ k
      let coprimeTo : Finset ℕ → ℕ → Prop := fun S k => ∀ p ∈ S, ¬ p ∣ k
      (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m + 1),
        if dividesAll S₁ n ∧ dividesAll S₂ n then (-1 : ℤ) ^ (S₁.card + S₂.card) else 0) ≤
        (if coprimeTo Q₁ n ∧ coprimeTo P₂ n then (1 : ℤ) else 0) ∧
      (if coprimeTo Q₁ n ∧ coprimeTo P₂ n then (1 : ℤ) else 0) ≤
        (∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S₂ => S₂.card ≤ 2 * m),
          if dividesAll S₁ n ∧ dividesAll S₂ n then (-1 : ℤ) ^ (S₁.card + S₂.card) else 0) := by
  exact @BuchstabSwitching.bonferroni_hybrid_pointwise
