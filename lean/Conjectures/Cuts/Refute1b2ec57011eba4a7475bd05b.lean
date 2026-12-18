import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.Main

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

theorem Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b : ¬ (by
  classical
  exact
    let L := fun n : ℕ => sInf {r : ℕ | ∃ c : List ℕ, (c.head? = some 1 ∧ c.Pairwise (· < ·) ∧
     ∀ x ∈ c, x ≠ 1 → ∃ y ∈ c, ∃ z ∈ c, x=y+z) ∧ c.getLast? = some n ∧ c.length = r+1}
    ∀ n : ℕ, 0 < n → L (2^n-1) ≤ n-1+L n) := by
  exact Scholz.not_scholz
