import Mathlib
import Conjectures.ArxivProblems.OrderedTriples.Assembly
-- Adapted from Aydin Heugh, 2026-12-06, lts/LohLTS.lean.
-- https://doi.org/10.5281/zenodo.24913374 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/)
-- Port to version 4.36.0, omit TWY corollaries and specialize to the finite list inequality.

theorem Conjectures.ArxivProblems.OrderedTriples : (
by
  classical
  exact
    ∀ n : ℕ, ∀ s : List (Fin 3 → ℕ), (∀ x ∈ s, ∀ i, 1 ≤ x i ∧ x i ≤ n) → s.Pairwise (fun x y => ∃ i j, i ≠ j ∧ x i  <  y i ∧ x j  <  y j) → s.length^2 ≤ n^3
) := by
  intro n s hr hi
  let S : LohBlueprint.Seq3 s.length := fun i => ((s[i] : Fin 3 → ℕ) 0, (s[i] : Fin 3 → ℕ) 1, (s[i] : Fin 3 → ℕ) 2)
  have hS : LohBlueprint.TwoInc S := by
    intro i j hij
    have h := List.pairwise_iff_getElem.1 hi i j i.isLt j.isLt hij
    obtain ⟨a, b, hab, ha, hb⟩ := h
    simp only [S, LohBlueprint.cx, LohBlueprint.cy, LohBlueprint.cz]
    fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;> tauto
  have hb := LohBlueprint.box_bound S hS
  have hv (a : Fin 3) : LohBlueprint.nvals (fun i : Fin s.length => (s[i] : Fin 3 → ℕ) a) ≤ n :=
    LohBlueprint.nvals_le _ n fun i => Finset.mem_Icc.mpr (hr _ (List.getElem_mem i.isLt) a)
  rw [show n ^ 3 = n * n * n by ring]
  exact hb.trans (Nat.mul_le_mul (Nat.mul_le_mul (hv 0) (hv 1)) (hv 2))
