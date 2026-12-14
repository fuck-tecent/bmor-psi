import Mathlib

theorem Conjectures.Goldbach.Hall1935BipartiteMarriageTheorem : (letI := Classical.propDecidable;
∀ (n : ℕ) (A : Fin n → Finset ℕ),
  (∀ S : Finset (Fin n), S.card ≤ (S.biUnion A).card) →
  ∃ (f : Fin n → ℕ), Function.Injective f ∧ ∀ i : Fin n, f i ∈ A i) := by
  intro n A h
  exact (@Finset.all_card_le_biUnion_card_iff_existsInjective' (Fin n) ℕ _ (fun a b => Classical.propDecidable (a = b)) A).mp h
