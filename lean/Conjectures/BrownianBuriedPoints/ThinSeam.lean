import Mathlib
import Conjectures.BrownianBuriedPoints.ThinSeam.Planar

theorem Conjectures.BrownianBuriedPoints.ThinSeam : (by
  classical
  exact
    let sus (S : Set ℂ) := ∀ A : Set (Set ℂ), (∀ C ∈ A, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ ¬C.Subsingleton) → (∀ C ∈ A, ∀ B ∈ A, C ≠ B → Disjoint C B) → A.Countable
    (∃ A B C : Set ℂ, IsCompact A ∧ IsCompact B ∧ C ⊆ A ∪ B ∧ closure C = A ∪ B ∧
    IsConnected C ∧ IsGδ C ∧ (C \ A).Nonempty ∧ (C \ B).Nonempty ∧
    let J := A ∩ B
    (C ∩ J).Countable ∧ (C ∩ J).Infinite ∧ ¬J.Countable ∧
    IsTotallyDisconnected ((C ∩ A) ∪ J) ∧ IsTotallyDisconnected ((C ∩ B) ∪ J) ∧
    (∀ d : ℝ, 1/3 < d → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∃ U : Finset ℂ, (U.card:ℝ) ≤ r^(-d) ∧ ∀ x ∈ J, ∃ z ∈ U, dist x z < r) ∧ ¬sus (A ∪ B)
    ) ∧
    (∃ H : Type, ∃ met : MetricSpace H, letI := met
    IsCompact (Set.univ : Set H) ∧
    (∀ S : Set (Set H), (∀ U ∈ S, IsCompact U ∧ IsConnected U ∧ ¬U.Subsingleton) →
    (∀ U ∈ S, ∀ V ∈ S, U ≠ V → Disjoint U V) → S.Countable) ∧
    ∃ A B C : Set H, IsCompact A ∧ IsCompact B ∧ A ∪ B = Set.univ ∧ Dense C ∧
    IsConnected C ∧ IsGδ C ∧ (C \ A).Nonempty ∧ (C \ B).Nonempty ∧
    let J := A ∩ B
    (C ∩ J).Countable ∧ (C ∩ J).Infinite ∧ ¬J.Countable ∧
    IsTotallyDisconnected ((C ∩ A) ∪ J) ∧ IsTotallyDisconnected ((C ∩ B) ∪ J))) := by
  exact ⟨BrownianBuriedPointsThinSeam.thin_seam_part1, BrownianBuriedPointsThinSeam.thin_seam_part2⟩
