import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG01CoreSieveApi.Sieve.AbstractSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG02BonferroniEstimates.Sieve.BonferroniEstimates
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG02BonferroniEstimates.Sieve.BonferroniHybrid
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve.Sieve.BrunBlockSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve.Sieve.BrunBlockSieve.CountAndSieveBound
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve.Sieve.BrunBlockSieve.MainTermAndModulus
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve.Sieve.BrunBlockSieve.ParityDecomposition
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve.Sieve.BrunBlockSieve.SetupAndTopK

/-
SPDX-License-Identifier: Apache-2.0
Upstream Visio-Vanitas/buchstab-switching.
Source: https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/BrunBlockSieve/CountAndSieveBound.lean#L535
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureG03BrunBlockSieve :
    by
      classical
      exact
        let brunPrefix := fun (blocks : List (Finset ℕ)) (i : ℕ) => (blocks.take i).foldr (· ∪ ·) ∅
        let brunUnion := fun (blocks : List (Finset ℕ)) => blocks.foldr (· ∪ ·) ∅
        let BrunAdmissible := fun (blocks : List (Finset ℕ)) (caps : List ℕ) (S : Finset ℕ) => S ⊆ brunUnion blocks ∧ ∀ i : ℕ, i < blocks.length → (S ∩ brunPrefix blocks (i + 1)).card ≤ caps.getD i 0
        let brunAdmSubsets := fun (blocks : List (Finset ℕ)) (caps : List ℕ) => (brunUnion blocks).powerset.filter (BrunAdmissible blocks caps)
        let brunDivisors := fun (Q₁ : Finset ℕ) (blocks : List (Finset ℕ)) (caps : List ℕ) => (Q₁.powerset ×ˢ brunAdmSubsets blocks caps).image (fun S => (∏ p ∈ S.1, p) * ∏ p ∈ S.2, p)
        let brunErrorBound := fun (blocks : List (Finset ℕ)) (caps : List ℕ) (w : ℕ → ℝ) => ∑ i ∈ Finset.range blocks.length, (∑ p ∈ brunPrefix blocks (i + 1), w p) ^ (caps.getD i 0 + 1) / ((Nat.factorial (caps.getD i 0 + 1) : ℝ) * BuchstabSwitching.V2 w (brunPrefix blocks (i + 1)))
        ∀ (I Q₁ : Finset ℕ) (blocks : List (Finset ℕ)) (caps : List ℕ) (a g : ℕ → ℝ) (hdisj_Q : Disjoint Q₁ (brunUnion blocks)) (hdisj_blocks : blocks.Pairwise Disjoint) (hlen : caps.length = blocks.length) (hodd : ∀ m ∈ caps, Odd m) (hmono : ∀ i j : ℕ, i ≤ j → j < caps.length → caps.getD i 0 ≤ caps.getD j 0) (hQ₁ : ∀ p ∈ Q₁, p.Prime) (hP₂ : ∀ p ∈ brunUnion blocks, p.Prime) (hg₁ : ∀ p ∈ Q₁, g p ≤ 1) (hg₂ : ∀ p ∈ brunUnion blocks, 0 ≤ g p ∧ g p < 1) (hg_mul : ∀ S₁ ⊆ Q₁, ∀ S₂ ⊆ brunUnion blocks, g ((∏ p ∈ S₁, p) * ∏ p ∈ S₂, p) = (∏ p ∈ S₁, g p) * ∏ p ∈ S₂, g p) (ha : ∀ n ∈ I, 0 ≤ a n), BuchstabSwitching.sieveMass I a * BuchstabSwitching.V2 g Q₁ * BuchstabSwitching.V2 g (brunUnion blocks) * (1 - brunErrorBound blocks caps g) - ∑ d ∈ brunDivisors Q₁ blocks caps, |BuchstabSwitching.sieveRem I a g d| ≤ BuchstabSwitching.sieveCount I a (Q₁ ∪ brunUnion blocks) := by
  exact @BuchstabSwitching.brun_block_sieve_lower_bound
