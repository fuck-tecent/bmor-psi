import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData006 :
  ((∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 69891486853629184620128435113 ∧
  row.1.getD 982 0 = 47 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 47) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 78569669448458060262134795088 ∧
  row.1.getD 982 0 = 167 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 167)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_47, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_53_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
