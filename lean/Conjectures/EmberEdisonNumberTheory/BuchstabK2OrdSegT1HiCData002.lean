import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData002 :
  ((∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1407531684356617946, 83⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1407531684356617946, 83⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4407810423015491916, 250⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4407810558260655219, 250⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4717620565488748621, 322⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4717620519296773550, 322⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_8_11, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_10_5, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_11_5, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
