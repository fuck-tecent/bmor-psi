import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.DenseResponseRigidity : (by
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
    let Cover : Table → Prop := fun C => ∀ i j, 0 < C i j
    (∀ A C, Inverse A C → Cover C → ∀ z : Vec, (∀ i, 0 ≤ Act A z i) → (∃ i, z i ≠ 0) → ∀ i, 0 < z i)) := by
  classical
  dsimp only
  intro k V _ _ A C ⟨hRight, hLeft, hNonneg⟩ hCov z hz_act ⟨i0, hi0⟩
  have hrec : ∀ i : V, ∑ j : V, C i j * ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), z t) - ∑ t : V, z t) = z i := by
    intro i
    have h1 : ∀ j : V, C i j * ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), z t) - ∑ t : V, z t) = (∑ t : V, if A j t then (k : ℚ) * C i j * z t else 0) - ∑ t : V, C i j * z t := by
      intro j
      rw [mul_sub, ← mul_assoc (C i j) (k : ℚ) _, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases hat : A j t <;> simp [hat, mul_comm]
    have hswap1 : (∑ j : V, ∑ t : V, if A j t then (k : ℚ) * C i j * z t else 0) = ∑ t : V, ∑ j : V, if A j t then (k : ℚ) * C i j * z t else 0 := Finset.sum_comm
    have hswap2 : (∑ j : V, ∑ t : V, C i j * z t) = ∑ t : V, ∑ j : V, C i j * z t := Finset.sum_comm
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, hswap1, hswap2, ← Finset.sum_sub_distrib]
    have h2 : ∑ t : V, ((∑ j : V, if A j t then (k : ℚ) * C i j * z t else 0) - ∑ j : V, C i j * z t) = ∑ t : V, z t * ((k : ℚ) * (∑ j ∈ Finset.univ.filter (fun w => A w t), C i j) - ∑ j : V, C i j) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_filter, mul_sub, ← mul_assoc (z t) (k : ℚ) _, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_); by_cases hat : A j t <;> simp [hat, mul_comm, mul_left_comm]
      · refine Finset.sum_congr rfl (fun j _ => mul_comm (C i j) (z t))
    rw [h2, Finset.sum_congr rfl (fun t _ => by rw [hLeft i t])]
    rw [Finset.sum_eq_single i (fun t _ ht => by simp [ht.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp
  have hex_pos : ∃ j0 : V, 0 < (k : ℚ) * (∑ t ∈ Finset.univ.filter (A j0), z t) - ∑ t : V, z t := by
    by_contra hno
    have hzero : ∀ j : V, (k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), z t) - ∑ t : V, z t = 0 := fun j => le_antisymm (not_lt.mp (fun h => hno ⟨j, h⟩)) (hz_act j)
    have hz0 := hrec i0
    simp only [hzero, mul_zero, Finset.sum_const_zero] at hz0
    exact hi0 hz0.symm
  obtain ⟨j0, hj0⟩ := hex_pos
  intro i
  have hterm_ge : ∀ j : V, 0 ≤ C i j * ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), z t) - ∑ t : V, z t) := fun j => mul_nonneg (hNonneg i j) (hz_act j)
  have hpos_j0 : 0 < C i j0 * ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A j0), z t) - ∑ t : V, z t) := mul_pos (hCov i j0) hj0
  have hle : C i j0 * ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A j0), z t) - ∑ t : V, z t) ≤ ∑ j : V, C i j * ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), z t) - ∑ t : V, z t) := Finset.single_le_sum (fun j _ => hterm_ge j) (Finset.mem_univ j0)
  rw [hrec i] at hle
  exact lt_of_lt_of_le hpos_j0 hle
