import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData042.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData042 :
  ((∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 76559524906413987799246258979 ∧
  row.1.getD 1962 0 = 0 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 0) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 126624945394790472854189653795 ∧
  row.1.getD 1962 0 = 218 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 207) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 1937425323142105811907634534157 ∧
  row.1.getD 1962 0 = 3510381 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 3502830)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_6_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_9, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_116_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
