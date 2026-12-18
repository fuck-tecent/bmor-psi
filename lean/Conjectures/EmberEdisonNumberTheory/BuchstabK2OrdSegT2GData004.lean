import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData004 :
  ((∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 81663765800140551284740689298 ∧
  row.1.getD 961 0 = 52 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 52) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 359192954995220199982201664737 ∧
  row.1.getD 961 0 = 114509 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 114790) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 400796856381615687205697253127 ∧
  row.1.getD 961 0 = 55184961 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 55185880)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_14_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_54_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_59, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
