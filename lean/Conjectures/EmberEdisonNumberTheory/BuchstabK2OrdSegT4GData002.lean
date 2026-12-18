import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData002 :
  ((∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 105456265340653774945237781311 ∧
  row.1.getD 745 0 = 1185 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 1219) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 210055562405368235537956528601 ∧
  row.1.getD 745 0 = 8652758695832606 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 8658755286958446) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 288197042041201469848973062496 ∧
  row.1.getD 745 0 = 430680166305830397892 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 431391752435689286886)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_35_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_65, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_88, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
