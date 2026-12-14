import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.AcantDensityS10 : (by
  classical
  exact ∀ (n : ℕ) (A B : Set ℕ), ((Finset.Icc 1 n).filter (fun k => k ∈ A ∪ B)).card ≤ ((Finset.Icc 1 n).filter (fun k => k ∈ A)).card + ((Finset.Icc 1 n).filter (fun k => k ∈ B)).card) := by
  classical
  intro n A B
  have hsub : (Finset.Icc 1 n).filter (fun k => k ∈ A ∪ B) ⊆
      ((Finset.Icc 1 n).filter (fun k => k ∈ A)) ∪ ((Finset.Icc 1 n).filter (fun k => k ∈ B)) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkA | hkB⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkI, hkA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkI, hkB⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
