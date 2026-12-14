import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.BrunUpperSieve

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/BrunUpperSieve.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve :
    (by
  classical
  exact
    ∀ κ A : ℝ, 0 < κ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] (P : Finset ℕ) (E : X → Finset ℕ)
        (w : X → ℝ) (M z : ℝ) (g : ℕ → ℝ),
        2 ≤ z → 0 ≤ M → (∀ x, 0 ≤ w x) →
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) →
        (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
        (∀ y v : ℝ, 2 ≤ y → y ≤ v → v ≤ z →
          ((P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)).prod (fun p => (1 - g p)⁻¹)) ≤
            (Real.log v / Real.log y) ^ κ * Real.exp (A / Real.log y)) →
        (Finset.univ.sum (fun x => w x * (if Disjoint P (E x) then 1 else 0))) ≤
          C * M * P.prod (fun p => 1 - g p) +
          (P.powerset.filter (fun D => ((D.prod id : ℕ) : ℝ) ≤ z)).sum (fun D =>
            |(Finset.univ.sum (fun x => if D ⊆ E x then w x else 0)) - M * D.prod g|)) := by
  exact OAI.JointDickman.fordUpperSieveInput
