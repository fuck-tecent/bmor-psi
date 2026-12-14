import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.InverseAntichains : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Anti : Rel → Prop := fun A => ∀ i j, i ≠ j → ∃ v, A i v ∧ ¬ A j v
    (∀ A C, Inverse A C → Anti A ∧ Anti (Rev A))) := by
  classical
  dsimp only
  intro k V _ _ A C ⟨hRight, hLeft, hNonneg⟩
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hno
    have hsub : Finset.univ.filter (A i) ⊆ Finset.univ.filter (A j) := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.byContradiction (fun hn => hno ⟨v, (Finset.mem_filter.mp hv).2, hn⟩)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hNonneg t i)
    have hle_k : (k : ℚ) * ∑ t ∈ Finset.univ.filter (A i), C t i - ∑ t : V, C t i ≤ (k : ℚ) * ∑ t ∈ Finset.univ.filter (A j), C t i - ∑ t : V, C t i := sub_le_sub_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)) _
    have hri := hRight i i
    have hrj := hRight j i
    rw [if_pos rfl] at hri
    rw [if_neg hij.symm] at hrj
    rw [hri, hrj] at hle_k
    exact not_lt_of_ge hle_k zero_lt_one
  · intro i j hij
    by_contra hno
    have hsub : Finset.univ.filter (fun w => A w i) ⊆ Finset.univ.filter (fun w => A w j) := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.byContradiction (fun hn => hno ⟨v, (Finset.mem_filter.mp hv).2, hn⟩)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hNonneg i t)
    have hle_k : (k : ℚ) * ∑ t ∈ Finset.univ.filter (fun w => A w i), C i t - ∑ t : V, C i t ≤ (k : ℚ) * ∑ t ∈ Finset.univ.filter (fun w => A w j), C i t - ∑ t : V, C i t := sub_le_sub_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)) _
    have hli := hLeft i i
    have hlj := hLeft i j
    rw [if_pos rfl] at hli
    rw [if_neg hij] at hlj
    rw [hli, hlj] at hle_k
    exact not_lt_of_ge hle_k zero_lt_one
