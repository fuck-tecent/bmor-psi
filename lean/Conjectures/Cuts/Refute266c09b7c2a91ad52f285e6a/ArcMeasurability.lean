import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace SignedArcs

theorem measurable_indexed_arcs (B : ℕ → Prop) (width : ℕ → ℝ) :
    MeasurableSet {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ B q ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ width q} := by
  classical
  let C : ℕ → ℕ → Set ℝ := fun q a =>
    if 1 ≤ q ∧ B q ∧ a ≤ q ∧ a.Coprime q then
      {x : ℝ | |x - (a : ℝ)/(q : ℝ)| ≤ width q}
    else ∅
  have hC : ∀ q a, MeasurableSet (C q a) := by
    intro q a
    unfold C
    split
    · exact measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const
    · exact MeasurableSet.empty
  have he : {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ B q ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ width q} = ⋃ q : ℕ, ⋃ a : ℕ, C q a := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q,a,hq,hB,ha,hcop,hβ⟩
      refine ⟨q,a,?_⟩
      unfold C
      rw [if_pos (show 1 ≤ q ∧ B q ∧ a ≤ q ∧ a.Coprime q from ⟨hq,hB,ha,hcop⟩)]
      exact hβ
    · rintro ⟨q,a,h⟩
      by_cases hh : 1 ≤ q ∧ B q ∧ a ≤ q ∧ a.Coprime q
      · unfold C at h
        rw [if_pos hh] at h
        exact ⟨q,a,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,h⟩
      · simp [C,hh] at h
  rw [he]
  exact MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (hC q))

end SignedArcs
