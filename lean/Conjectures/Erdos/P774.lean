import Mathlib
import Conjectures.Erdos.P774.MainFinite

theorem Conjectures.Erdos.P774 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let dissociated (A : Set ℕ) := ∀ X Y : Finset ℕ, (X : Set ℕ) ⊆ A → (Y : Set ℕ) ⊆ A →
  X.sum id = Y.sum id → X = Y;
∀ A : Set ℕ, A.Infinite →
  (∃ c : ℝ, 0 < c ∧ ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
    ∃ S ⊆ B, c * B.card ≤ (S.card : ℝ) ∧ dissociated (S : Set ℕ)) →
  ∃ T : Finset (Set ℕ), (∀ B ∈ T, dissociated B) ∧ A = ⋃₀ (T : Set (Set ℕ))
)) := by
  dsimp only
  intro A _ ⟨c, hc, hA⟩
  let δ : ℝ := min c 1
  have hδ0 : 0 < δ := lt_min hc zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδc : δ ≤ c := min_le_left _ _
  obtain ⟨hQ, hfin⟩ := Conjectures.Erdos.P774.finite_dissociated_coloring δ hδ0 hδ1
  apply Conjectures.Erdos.P774.compactness_dissociated_cover A _ hQ
  intro B hBA
  apply hfin B
  intro W hWB
  obtain ⟨S, hSW, hsize, hd⟩ := hA W (fun _ hx => hBA (hWB hx))
  exact ⟨S, hSW, (mul_le_mul_of_nonneg_right hδc (Nat.cast_nonneg _)).trans hsize, hd⟩
