import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData043.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData043 :
  ((∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 464398103846619720852539948080 ∧
  row.1.getD 1962 0 = 22884 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 21165) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 1886626339800602198366366380139 ∧
  row.1.getD 1962 0 = 833962 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 826252)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_29_4, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_113_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
