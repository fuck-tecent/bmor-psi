import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData020.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData020 :
  ((∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨9154451271891226461, 772⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨9154779014529258395, 772⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2678202237810087105, 808⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2680972211993128518, 808⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4903294081639756179, 817⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4885526876118248544, 817⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_65_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_145_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_243, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
