import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData005 :
  ((∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 86744171622089945514891924267 ∧
  row.1.getD 982 0 = 151641 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 151113) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 96458007253017447764326031312 ∧
  row.1.getD 982 0 = 101688342 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 101639677)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_58_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_63, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
