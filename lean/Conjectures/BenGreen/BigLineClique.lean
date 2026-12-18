import Mathlib
import Conjectures.BenGreen.BigLineClique.Audit

/-!
# Big Line or Big Clique (Ben Green, 100 Open Problems, Problem 70)

Adapted from Scott Duke Kominers's proof of the Big Line or Big Clique Conjecture
(*A Proof of the Big Line or Big Clique Conjecture*, Hexagon 2612.01532v1, Dec 2026)
and its formalization (`scduko/Big-Line-or-Big-Clique`).

We bridge `BLBC.Audit.big_line_big_clique_mathlib` to the exact Goldbach platform
statement by unfolding `r ∈ openSegment ℝ x y`.
-/

theorem Conjectures.BenGreen.BigLineClique : (by
  classical
  exact
    ∀ k l : ℕ, ∃ M : ℕ, ∀ P : Finset (ℝ × ℝ), M ≤ P.card → (∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ S.card=k ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨ ∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ S.card=l ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z ∈ P, ∀ a b : ℝ, 0<a → 0<b → a+b=1 → a • x + b • y ≠ z) := by
  classical
  intro k l
  obtain ⟨M, hM⟩ := BLBC.Audit.big_line_big_clique_mathlib k l
  refine ⟨M, fun P hP => ?_⟩
  rcases hM P hP with hLine | ⟨S, hSP, hcard, hVis⟩
  · exact Or.inl hLine
  · refine Or.inr ⟨S, hSP, hcard, fun x hx y hy hxy z hz a b ha hb hab hcomb => ?_⟩
    exact hVis x hx y hy hxy z hz ⟨a, b, ha, hb, hab, hcomb⟩
