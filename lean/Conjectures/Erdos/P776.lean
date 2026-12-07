import Conjectures.Erdos.P776.UniformB

/-
Erdos Problem 776 (Threshold for r-fold antichains with n-3 distinct set sizes)
Adapted from lefttosolve2/open-math-agents (commit 7971efbe87a31156644158706d42d8b286ac02ff,
file proofs/erdos-776.lean), Copyright 2026 The Left to Solve Contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Split into modular files and adapted for v4.36.0 and Conjectures.Erdos.P776.
-/

open Finset Erdos776.Antichain Erdos776.Uniform

private theorem p776_occupiedLevels_eq_image_card {n : ℕ} (F : Family (Fin n)) :
    occupiedLevels F = F.image Finset.card := by
  ext i
  simp only [mem_occupiedLevels, Finset.mem_image]
  constructor
  · rintro ⟨_, s, hslevel⟩
    exact ⟨s, (mem_level.mp hslevel).1, (mem_level.mp hslevel).2⟩
  · rintro ⟨s, hsF, rfl⟩
    have hle : s.card ≤ n := by
      have hle' := card_le_card (subset_univ s)
      simpa using hle'
    exact ⟨hle, s, mem_level.mpr ⟨hsF, rfl⟩⟩

private theorem p776_exists_ge_378 {r n : ℕ} (hr : 378 ≤ r) (hn : 2 * r + 5 < n) :
    ∃ A : Finset (Finset (Fin n)),
      ((∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ⊆ b) ∧
       (∀ t : ℕ, (∃ a ∈ A, a.card = t) → r ≤ (A.filter (fun a => a.card = t)).card)) ∧
      (A.image Finset.card).card = n - 3 := by
  have hfull := (fullMiddleProfileThreshold_of_ge_378 r hr).2 n (by omega)
  have hocc := (occupiedMiddleProfileExists_iff_fullMiddleProfileExists
    (n := n) (r := r) (by omega) (by omega)).mpr hfull
  rcases hocc with ⟨F, ⟨hanti, hmult⟩, hcard⟩
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    exact hanti ha hb hab
  · rintro t ⟨a, haF, rfl⟩
    have hocc_t : a.card ∈ occupiedLevels F := by
      rw [mem_occupiedLevels]
      have hle : a.card ≤ n := by
        have hle' := card_le_card (subset_univ a)
        simpa using hle'
      exact ⟨hle, a, mem_level.mpr ⟨haF, rfl⟩⟩
    simpa [level] using hmult a.card hocc_t
  · rw [← p776_occupiedLevels_eq_image_card F]
    exact hcard

theorem Conjectures.Erdos.P776 : (
letI := Classical.propDecidable;
let IsETFam {n : ℕ} (r : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ⊆ b) ∧
  (∀ t : ℕ, (∃ a ∈ A, a.card = t) → r ≤ (A.filter (fun a => a.card = t)).card);
∃ C : ℕ, ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, 2 * r + C < n →
  ∃ A : Finset (Finset (Fin n)),
    IsETFam r A ∧ (A.image Finset.card).card = n - 3
) := by
  dsimp only
  refine ⟨761, fun r hr n hn => ?_⟩
  by_cases hbig : 378 ≤ r
  · obtain ⟨A, ⟨hanti, hmult⟩, hcard⟩ :=
      p776_exists_ge_378 (r := r) (n := n) hbig (by omega)
    exact ⟨A, ⟨hanti, fun t ht => by convert hmult t ht⟩, by convert hcard⟩
  · obtain ⟨A, ⟨hanti, hmult⟩, hcard⟩ :=
      p776_exists_ge_378 (r := 378) (n := n) (by omega) (by omega)
    exact ⟨A, ⟨hanti, fun t ht => le_trans (show r ≤ 378 by omega) (by convert hmult t ht)⟩, by convert hcard⟩
