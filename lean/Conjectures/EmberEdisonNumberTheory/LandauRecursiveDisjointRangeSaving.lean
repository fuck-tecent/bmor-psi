import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveRangeSavingSum

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean#L314
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveDisjointRangeSaving : (∀ (ι : Type) (n b steps start stop : ℕ) (pieces : Finset ι) (first len saving : ι → ℕ),
    (∀ p ∈ pieces, (Landau.recursiveCertificateDataRange n b steps (first p) (len p)).savingSum = saving p) →
    (∀ p ∈ pieces, start ≤ first p ∧ first p + len p ≤ stop) →
    (∀ p ∈ pieces, ∀ q ∈ pieces, p ≠ q → first p + len p ≤ first q ∨ first q + len q ≤ first p) →
    (∀ i ∈ Finset.Ico start stop, ∃ p ∈ pieces, i ∈ Finset.Ico (first p) (first p + len p)) →
    (∑ i ∈ Finset.Ico start stop, (Landau.recursiveCellData n b steps i).saving) =
      ∑ p ∈ pieces, saving p) := by
  intro ι n b steps start stop pieces first len saving hcert hinside hsep hcover
  classical
  let ranges (p : ι) := Finset.Ico (first p) (first p + len p)
  have hdis : (↑pieces : Set ι).PairwiseDisjoint ranges := by
    intro p hp q hq hne
    refine Finset.disjoint_left.mpr ?_
    intro i hiP hiQ
    have hp' := Finset.mem_Ico.mp hiP
    have hq' := Finset.mem_Ico.mp hiQ
    rcases hsep p hp q hq hne with hpq | hqp
    · omega
    · omega
  have hUnion : pieces.biUnion ranges = Finset.Ico start stop := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hi⟩
      have ⟨hlo, hhi⟩ := hinside p hp
      have ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨hlo.trans hil, hiu.trans_le hhi⟩
    · intro hi
      exact hcover i hi
  rw [← hUnion, Finset.sum_biUnion hdis]
  refine Finset.sum_congr rfl ?_
  intro p hp
  exact (Conjectures.EmberEdisonNumberTheory.LandauRecursiveRangeSavingSum
    n b steps (first p) (len p)).symm.trans (hcert p hp)
