import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData001 :
  ((∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 88238115514526512278583865047 ∧
  row.1.getD 745 0 = 243 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 241) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 342510999282452680824748187421 ∧
  row.1.getD 745 0 = 31013954819530735309634 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 31003911477496817006887) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 396766232437063547793949273203 ∧
  row.1.getD 745 0 = 583528917841284576141478 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 581813921681059850416181)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_29, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_104, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_120, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
