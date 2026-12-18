import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData025.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData025 :
  ((∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2023600781218456740, 396⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2023600657411445611, 396⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2405157354851569319, 704⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2405158656159971181, 704⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5594544805556090101, 818⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5601060780711499828, 818⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_12_13, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_34_3, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_267, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
