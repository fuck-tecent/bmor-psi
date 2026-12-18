import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData005 :
  ((∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 295076758524246697310674665092 ∧
  row.1.getD 919 0 = 9699 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 12519) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 599812747281748009264101647207 ∧
  row.1.getD 919 0 = 40021 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 45924) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 684456180903377162335145181159 ∧
  row.1.getD 919 0 = 51668 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 58969)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_19_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_37_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_42_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
