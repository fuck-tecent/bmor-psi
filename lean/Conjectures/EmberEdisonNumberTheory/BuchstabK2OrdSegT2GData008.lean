import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData008.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData008 :
  ((∃ seg : List Int,
  seg.length = 3 ∧
  seg.getD 0 0 = 1 ∧
  seg.getD 2 0 = 1) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 1173765628078562630377695724078 ∧
  row.1.getD 961 0 = 3204221510122833708252508 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 3198250988428392966417375)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_68_1, ⟨rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_170, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
