import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteBins.JointDickman.Amplification.BinCounts

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/BinCounts.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteBins :
    (by
  classical
  exact
    let bin := fun (x : ℝ) (J k : ℕ) =>
      (Finset.Ioc ⌊x ^ ((k : ℝ) / J)⌋₊ ⌊x ^ (((k : ℝ) + 1) / J)⌋₊).filter Nat.Prime
    let count := fun (E : Finset ℕ) (n : ℕ) => E.sum n.factorization
    ∀ (x : ℝ), 1 ≤ x → ∀ (J r n : ℕ),
      0 < J → r ≤ J → 1 ≤ n → (n : ℝ) ≤ x →
      ((n.maxPrimeFac : ℝ) ≤ x ^ ((r : ℝ) / J) ↔
        ∀ k ∈ Finset.Ico r J, count (bin x J k) n = 0)) := by
  classical
  intro bin count x hx J r n hJ hr hn hnx
  exact OAI.JointDickman.maxPrimeFac_le_iff_higher_counts_zero hx hJ hr hn hnx
