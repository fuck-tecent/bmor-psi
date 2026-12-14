import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.DenseColumnSeparation : (by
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
    (∀ A C, Inverse A C → Cover C → ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ ∀ v, Act A (fun u => C u i - q * C u j) v = (if v = i then 1 else 0) - (if v = j then q else 0))) := by
  classical
  dsimp only
  intro k V _ _ A C ⟨hRight, hLeft, hNonneg⟩ hCov i j hij
  obtain ⟨v0, _, hv0⟩ := Finset.exists_min_image (Finset.univ : Finset V) (fun v => C v i / C v j) ⟨i, Finset.mem_univ i⟩
  let q : ℚ := C v0 i / C v0 j
  have hq_pos : 0 < q := div_pos (hCov v0 i) (hCov v0 j)
  have hq_le : ∀ v : V, q * C v j ≤ C v i := fun v => (le_div_iff₀ (hCov v j)).mp (hv0 v (Finset.mem_univ v))
  have hq_eq : ∃ v : V, q * C v j = C v i := ⟨v0, div_mul_cancel₀ (C v0 i) (ne_of_gt (hCov v0 j))⟩
  have hAct : ∀ v : V, (k : ℚ) * (∑ u ∈ Finset.univ.filter (A v), (C u i - q * C u j)) - ∑ u : V, (C u i - q * C u j) = (if v = i then 1 else 0) - (if v = j then q else 0) := by
    intro v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [mul_sub, mul_left_comm (k : ℚ) q _, sub_sub_sub_comm, ← mul_sub]
    rw [hRight v i, hRight v j]
    by_cases hvj : v = j <;> simp [hvj]
  have hq_lt : ∃ v : V, q * C v j < C v i := by
    by_contra hno
    have hall0 : ∀ u : V, C u i - q * C u j = 0 := fun u => le_antisymm (sub_nonpos.mpr (not_lt.mp (fun h => hno ⟨u, h⟩))) (sub_nonneg.mpr (hq_le u))
    have hi_act := hAct i
    simp only [hall0, Finset.sum_const_zero, mul_zero, sub_zero, if_neg hij] at hi_act
    exact zero_ne_one hi_act
  exact ⟨q, hq_pos, hq_le, hq_eq, hq_lt, hAct⟩
