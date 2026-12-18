import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT4GData003 :
  ((∃ seg : List Int,
  seg.length = 4 ∧
  seg.getD 0 0 = 1 ∧
  seg.getD 3 0 = 1) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 69033649971938852348312288515 ∧
  row.1.getD 745 0 = 37 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 37) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 122330798013174525546533498071 ∧
  row.1.getD 745 0 = 3547 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 3509) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 155891666304731849866394545480 ∧
  row.1.getD 745 0 = 2831743436 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 2833108497) ∧
(∃ row : List Int × List Int,
  row.1.length = 746 ∧
  row.1.getD 0 0 = 437449249856921857083451109352 ∧
  row.1.getD 745 0 = 3008553713887131288672784 ∧
  row.2.length = 746 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 745 0 = 3000146319971248275895800)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.gseg_43_1, ⟨rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_24_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.gr_40_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_49, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT4.g_132, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))))
