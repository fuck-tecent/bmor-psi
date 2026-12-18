import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData001 :
  ((∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 895224545000361395302918092887 ∧
  row.1.getD 961 0 = 17032363603815801484048 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 16991429718503448007861) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 1111094080844266667539902607376 ∧
  row.1.getD 961 0 = 1302196875683358646464285 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 1293024194586853634333851)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_130, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_161, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
