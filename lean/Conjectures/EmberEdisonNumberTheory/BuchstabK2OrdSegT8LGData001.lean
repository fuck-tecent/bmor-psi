import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData001 :
  ((∃ seg : List Int,
  seg.length = 2 ∧
  seg.getD 0 0 = 83 ∧
  seg.getD 1 0 = 82) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 231414261662916076804088429162 ∧
  row.1.getD 982 0 = 62760467645093285792644 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 62926623560724795438565) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 258617907523994548279757352102 ∧
  row.1.getD 982 0 = 541636908871140727417577 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 540009052348726620597390)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gseg_71_1, ⟨rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_143, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_159, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
