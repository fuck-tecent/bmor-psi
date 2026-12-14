import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.ResponseUnion : (by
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
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Push : Table → Finset V → Vec := fun C U i => ∑ j ∈ U, C i j
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    (∀ A C, Inverse A C → ∀ U : Finset V, U.Nonempty → (∀ i, 0 ≤ Push C U i) ∧ Pos (Push C U) = Pred C U ∧ (Pred C U).Nonempty ∧ ∀ i, Act A (Push C U) i = if i ∈ U then 1 else 0)) := by
  classical
  dsimp only
  intro k V _ _ A C ⟨hRight, hLeft, hNonneg⟩ U hUne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; exact Finset.sum_nonneg (fun j _ => hNonneg i j)
  · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hpos; by_contra hno
      have hzero : ∀ j ∈ U, C i j = 0 := fun j hjU => le_antisymm (Classical.byContradiction (fun h => hno ⟨j, hjU, not_le.mp h⟩)) (hNonneg i j)
      rw [Finset.sum_eq_zero hzero] at hpos; exact lt_irrefl (0 : ℚ) hpos
    · rintro ⟨j, hjU, hjpos⟩; exact lt_of_lt_of_le hjpos (Finset.single_le_sum (fun m _ => hNonneg i m) hjU)
  · obtain ⟨u, huU⟩ := hUne
    by_contra hemp
    have hall : ∀ i : V, C i u = 0 := fun i => le_antisymm (not_lt.mp (fun h => hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huU, h⟩⟩)) (hNonneg i u)
    have hru := hRight u u
    simp only [hall, Finset.sum_const_zero, mul_zero, sub_zero] at hru
    exact zero_ne_one hru
  · intro i
    have hAct_sum : (k : ℚ) * (∑ t ∈ Finset.univ.filter (A i), ∑ j ∈ U, C t j) - ∑ t : V, ∑ j ∈ U, C t j = ∑ j ∈ U, ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A i), C t j) - ∑ t : V, C t j) := by
      rw [Finset.sum_comm (s := Finset.univ.filter (A i)) (t := U), Finset.sum_comm (s := Finset.univ) (t := U), Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hAct_sum, Finset.sum_congr rfl (fun j _ => hRight i j)]
    by_cases hiU : i ∈ U
    · simp [hiU, Finset.sum_eq_single i (fun j _ hj => if_neg hj.symm) (fun h => False.elim (h hiU))]
    · simp [hiU, Finset.sum_eq_zero (fun j hj => if_neg (fun (heq : i = j) => hiU (by rw [heq]; exact hj)))]
