import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData056.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData056 :
  ((∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 684456180903377162335145181159 ∧
  row.1.getD 1962 0 = 49967 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 47237) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 1327846095545892415704102126853 ∧
  row.1.getD 1962 0 = 186472 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 181382)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_42_9, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_80_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
