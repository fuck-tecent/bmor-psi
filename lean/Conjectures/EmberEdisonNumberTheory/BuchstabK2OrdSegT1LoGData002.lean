import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData002 :
  ((∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 126624945394790472854189653795 ∧
  row.1.getD 919 0 = 429 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 567) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 1327720307723823813941710579039 ∧
  row.1.getD 919 0 = 7463345967943200 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 7467392111517425) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 1598662764446231684675503094364 ∧
  row.1.getD 919 0 = 9166626660257915579 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 9168801978094323204)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_9_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_79, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_95, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
