import Conjectures.Goldbach.BealAbcEffective.Rules
import Conjectures.Goldbach.BealAbcEffective.Part3

namespace OAI.NumberTheory.Transcendence.Arith.Scl
open OAI.NumberTheory.ABC.Effective
noncomputable def spow (x : ℝ) (n : ℕ) := x ^ Classical.choose (show ∃ i, i = n from ⟨n,rfl⟩)
theorem spow_eq (x : ℝ) (n : ℕ) : spow x n = x ^ n :=
  congrArg (fun i : ℕ => x ^ i) (Classical.choose_spec (show ∃ i, i = n from ⟨n,rfl⟩))
theorem slit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ spow x n) ∧ (0 < x → 0 < spow x n) ∧
    Rules.L b (spow x n) = (RealTerm.scale n (Rules.L b x)) ∧
    (0 ≤ x → x ≤ 0 → spow x n = 0) := by
  rw [spow_eq]
  exact Rules.npowLit b x n hn
theorem seven (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ spow x n ∧ (x < 0 → 0 < spow x n) := by
  rw [spow_eq]
  exact Rules.powEvenRules x n hn
theorem boundsSafe (P : Params) :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    Real.exp (spow P.s 300) ≤ P.k ∧
    Real.exp (spow P.k 10000) ≤ P.X ∧
    P.H = spow P.X 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3 := by
  simp only [spow_eq]
  exact P.bounds
end OAI.NumberTheory.Transcendence.Arith.Scl
