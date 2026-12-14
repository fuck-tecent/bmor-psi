import Mathlib

theorem Conjectures.Goldbach.Glaisher1883PartitionCongruenceGeneralization : (letI := Classical.propDecidable;
∀ (n d : ℕ), 2 ≤ d →
  Fintype.card { p : Nat.Partition n // ∀ k, p.parts.count k < d } =
  Fintype.card { p : Nat.Partition n // ∀ k ∈ p.parts, ¬ d ∣ k }) := by
  classical
  intro n d hd
  have hpos : 0 < d := by omega
  have hiff (p : Nat.Partition n) :
      (∀ k ∈ p.parts, p.parts.count k < d) ↔ (∀ k, p.parts.count k < d) := by
    constructor
    · intro h k
      by_cases hk : k ∈ p.parts
      · exact h k hk
      · simpa [Multiset.count_eq_zero.mpr hk] using hpos
    · exact fun h k _ => h k
  have h := (Nat.Partition.card_restricted_eq_card_countRestricted n hpos).symm
  simp only [Nat.Partition.countRestricted, Nat.Partition.restricted, hiff,
    Fintype.card_subtype] at h ⊢
  convert h using 1 <;> congr 1 <;> ext p <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> congr!
