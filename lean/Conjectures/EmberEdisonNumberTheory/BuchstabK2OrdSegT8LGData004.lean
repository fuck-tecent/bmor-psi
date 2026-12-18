import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData004 :
  ((∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 105031130384585651958326859356 ∧
  row.1.getD 982 0 = 46974503317 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 47051813456) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 123403015775054879098205016716 ∧
  row.1.getD 982 0 = 94162064972900 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 94193632329986)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_69_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_79, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
