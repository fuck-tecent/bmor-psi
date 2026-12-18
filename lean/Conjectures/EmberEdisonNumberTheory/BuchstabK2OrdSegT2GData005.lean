import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData005 :
  ((∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 108838674731056048516162312594 ∧
  row.1.getD 961 0 = 998 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 1551) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 289305898601941045307424022380 ∧
  row.1.getD 961 0 = 13590 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 13909) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 324375850237702864151317918898 ∧
  row.1.getD 961 0 = 17344 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 17693)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_18_4, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_43, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_49_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
