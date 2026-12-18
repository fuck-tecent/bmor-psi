import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData061.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData061 :
  ((∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5978110489375068309, 63⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5978110489375068309, 63⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2033390612102304484, 221⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2033390611776160198, 221⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨7848440712461949274, 296⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨7848440723024446183, 296⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_8_5, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_9, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_10, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
