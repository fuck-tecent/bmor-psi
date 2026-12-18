import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData031.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData031 :
  ((∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 481323974791010342886708764884 ∧
  row.1.getD 1962 0 = 24608 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 22758) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 2343819857585162820402632127471 ∧
  row.1.getD 1962 0 = 506989356156 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 506898427504)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_30_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_140_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
