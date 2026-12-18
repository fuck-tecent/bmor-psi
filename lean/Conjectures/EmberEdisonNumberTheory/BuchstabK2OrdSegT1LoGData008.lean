import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData008.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData008 :
  ((∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 76559524906413987799246258979 ∧
  row.1.getD 919 0 = 0 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 0)) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_6_4, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
