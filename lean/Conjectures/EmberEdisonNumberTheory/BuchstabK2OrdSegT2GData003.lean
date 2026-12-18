import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData003 :
  ((∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 67287491968340139718144019871 ∧
  row.1.getD 961 0 = 0 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 0) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 435773691989498796295999098522 ∧
  row.1.getD 961 0 = 26268640063 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 26273843821) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 498294812127994391386769073033 ∧
  row.1.getD 961 0 = 17013299297489 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 17018166766477)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_11, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_65_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_73, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
