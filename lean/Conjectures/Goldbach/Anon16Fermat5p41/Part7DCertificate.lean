import Conjectures.Goldbach.Anon16Fermat5p41.Part7DUnits
import Conjectures.Goldbach.Anon16Fermat5p41.Part7DRow0
import Conjectures.Goldbach.Anon16Fermat5p41.Part7DRow1

namespace Fermat541.D41

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem unit_certificate : UnitData := by
  refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22}, by decide, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,row0⟩
    · exact ⟨by decide,row1⟩
    · exact ⟨by decide,row2⟩
    · exact ⟨by decide,row3⟩
    · exact ⟨by decide,row4⟩
    · exact ⟨by decide,row5⟩
    · exact ⟨by decide,row6⟩
    · exact ⟨by decide,row7⟩
    · exact ⟨by decide,row8⟩
    · exact ⟨by decide,row9⟩
    · exact ⟨by decide,row10⟩
    · exact ⟨by decide,row11⟩
    · exact ⟨by decide,row12⟩
    · exact ⟨by decide,row13⟩
    · exact ⟨by decide,row14⟩
    · exact ⟨by decide,row15⟩
    · exact ⟨by decide,row16⟩
    · exact ⟨by decide,row17⟩
    · exact ⟨by decide,row20⟩
    · exact ⟨by decide,row21⟩
    · exact ⟨by decide,row22⟩
  · obtain ⟨u,hu⟩ := twist3
    exact Or.inr ⟨23,u,by decide,by decide,hu⟩
  · exact Or.inl (by decide)

end Fermat541.D41
