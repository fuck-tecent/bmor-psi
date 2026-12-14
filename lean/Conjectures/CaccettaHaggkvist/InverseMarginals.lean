import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.InverseMarginals : (by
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
    let Rows : Table → Vec := fun C i => Tot (C i)
    let Cols : Table → Vec := fun C j => ∑ i, C i j
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    (∀ A C, Inverse A C → Pair A (Rows C) (Cols C))) := by
  classical
  dsimp only
  intro k V _ _ A C ⟨hRight, hLeft, hNonneg⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_contra hnp
    have hall : ∀ j : V, C i j = 0 := fun j => le_antisymm (le_trans (Finset.single_le_sum (fun m _ => hNonneg i m) (Finset.mem_univ j)) (not_lt.mp hnp)) (hNonneg i j)
    have hli := hLeft i i
    simp only [hall, Finset.sum_const_zero, mul_zero, sub_zero] at hli
    exact zero_ne_one hli
  · intro i
    have hAct : (k : ℚ) * (∑ t ∈ Finset.univ.filter (A i), ∑ j : V, C t j) - ∑ t : V, ∑ j : V, C t j = ∑ j : V, ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A i), C t j) - ∑ t : V, C t j) := by
      rw [Finset.sum_comm (s := Finset.univ.filter (A i)) (t := Finset.univ), Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hAct, Finset.sum_congr rfl (fun j _ => hRight i j), Finset.sum_eq_single i (fun j _ hj => if_neg hj.symm) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp
  · intro j
    by_contra hnp
    have hall : ∀ i : V, C i j = 0 := fun i => le_antisymm (le_trans (Finset.single_le_sum (fun m _ => hNonneg m j) (Finset.mem_univ i)) (not_lt.mp hnp)) (hNonneg i j)
    have hri := hRight j j
    simp only [hall, Finset.sum_const_zero, mul_zero, sub_zero] at hri
    exact zero_ne_one hri
  · intro j
    have hAct : (k : ℚ) * (∑ t ∈ Finset.univ.filter (fun w => A w j), ∑ i : V, C i t) - ∑ t : V, ∑ i : V, C i t = ∑ i : V, ((k : ℚ) * (∑ t ∈ Finset.univ.filter (fun w => A w j), C i t) - ∑ t : V, C i t) := by
      rw [Finset.sum_comm (s := Finset.univ.filter (fun w => A w j)) (t := Finset.univ), Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hAct, Finset.sum_congr rfl (fun i _ => hLeft i j), Finset.sum_eq_single j (fun i _ hi => if_neg hi) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp
  · exact Finset.sum_comm
