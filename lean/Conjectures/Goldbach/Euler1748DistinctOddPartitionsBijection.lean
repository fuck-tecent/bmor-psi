import Mathlib

theorem Conjectures.Goldbach.Euler1748DistinctOddPartitionsBijection : (letI := Classical.propDecidable;
∀ (n : ℕ), Fintype.card { p : Nat.Partition n // p.parts.Nodup } =
  Fintype.card { p : Nat.Partition n // ∀ k ∈ p.parts, k % 2 = 1 }) := by
  intro n
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have h1 : (Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup)) =
      Nat.Partition.distincts n := rfl
  have h2 : (Finset.univ.filter (fun p : Nat.Partition n => ∀ k ∈ p.parts, k % 2 = 1)) =
      Nat.Partition.odds n := by
    rw [Nat.Partition.odds, Nat.Partition.restricted]
    apply Finset.filter_congr
    intro p _
    constructor
    · intro h i hi
      exact Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (h i hi))
    · intro h k hk
      exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (h k hk))
  rw [h1, h2]
  exact (Nat.Partition.card_odds_eq_card_distincts n).symm
