import Mathlib

/- Uses IsAntichain.sperner from Mathlib.Combinatorics.SetFamily.LYM,
   pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. -/

theorem Conjectures.Goldbach.Sperner1928AntichainMaxSize : (letI := Classical.propDecidable;
∀ (n : ℕ) (F : Finset (Finset (Fin n))),
  (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) →
  F.card ≤ Nat.choose n (n / 2)) := by
  intro n F hF
  have hanti : IsAntichain (fun A B : Finset (Fin n) => A ⊆ B) (F : Set (Finset (Fin n))) := by
    intro A hA B hB hne hsub
    exact hne (hF A hA B hB hsub)
  simpa only [Fintype.card_fin] using hanti.sperner
