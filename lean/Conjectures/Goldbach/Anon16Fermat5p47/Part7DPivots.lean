import Conjectures.Goldbach.Anon16Fermat5p47.Part7DPivotRows0
import Conjectures.Goldbach.Anon16Fermat5p47.Part7DPivotRows1

namespace Fermat547.D47

/- The two original disc indices both lie outside the unit rows. -/
set_option maxHeartbeats 3000000 in
theorem pivots : LocalData := by
  refine ⟨24, 35, by decide, by decide, ?_, Or.inl rfl, Or.inl rfl⟩
  rw [Rows]
  refine ⟨0, by decide, by decide, pivot0, ?_⟩
  rw [Rows]
  refine ⟨1, by decide, by decide, pivot1, ?_⟩
  rw [Rows]
  refine ⟨2, by decide, by decide, pivot2, ?_⟩
  rw [Rows]
  refine ⟨3, by decide, by decide, pivot3, ?_⟩
  rw [Rows]
  refine ⟨4, by decide, by decide, pivot4, ?_⟩
  rw [Rows]
  refine ⟨5, by decide, by decide, pivot5, ?_⟩
  rw [Rows]
  refine ⟨6, by decide, by decide, pivot6, ?_⟩
  rw [Rows]
  refine ⟨7, by decide, by decide, pivot7, ?_⟩
  rw [Rows]
  refine ⟨8, by decide, by decide, pivot8, ?_⟩
  rw [Rows]
  refine ⟨9, by decide, by decide, pivot9, ?_⟩
  rw [Rows]
  refine ⟨10, by decide, by decide, pivot10, ?_⟩
  rw [Rows]
  refine ⟨11, by decide, by decide, pivot11, ?_⟩
  rw [Rows]
  refine ⟨12, by decide, by decide, pivot12, ?_⟩
  rw [Rows]
  refine ⟨13, by decide, by decide, pivot13, ?_⟩
  rw [Rows]
  refine ⟨14, by decide, by decide, pivot14, ?_⟩
  rw [Rows]
  refine ⟨15, by decide, by decide, pivot15, ?_⟩
  rw [Rows]
  refine ⟨16, by decide, by decide, pivot16, ?_⟩
  rw [Rows]
  refine ⟨17, by decide, by decide, pivot17, ?_⟩
  rw [Rows]
  refine ⟨18, by decide, by decide, pivot18, ?_⟩
  rw [Rows]
  refine ⟨19, by decide, by decide, pivot19, ?_⟩
  rw [Rows]
  refine ⟨20, by decide, by decide, pivot20, ?_⟩
  rw [Rows]
  refine ⟨22, by decide, by decide, pivot22, ?_⟩
  rw [Rows]
  refine ⟨23, by decide, by decide, pivot23, ?_⟩
  rw [Rows]
  refine ⟨25, by decide, by decide, pivot25, ?_⟩
  rw [Rows]
  trivial

end Fermat547.D47
