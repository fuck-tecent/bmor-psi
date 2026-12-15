import Mathlib
import Conjectures.Erdos.P323.Solution
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
open scoped Classical

lemma count323 : (fun (k m x : ℕ) => ((Finset.range (x+1)).filter
    (fun n => ∃ a : Fin m → ℕ, n = ∑ i, a i ^ k)).card) = JSP269.f := by
  funext k m x
  rw [← Set.ncard_coe_finset, JSP269.f]
  congr 1
  ext n
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]

theorem Conjectures.Erdos.P323 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (k m x : ℕ) := ((Finset.range (x+1)).filter (fun n => ∃ a : Fin m → ℕ, n = ∑ i, a i ^ k)).card;
(∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))) ∧
(∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ)))
) := by
  have h := JSP269.erdos_323
  rw [← count323] at h
  exact h
