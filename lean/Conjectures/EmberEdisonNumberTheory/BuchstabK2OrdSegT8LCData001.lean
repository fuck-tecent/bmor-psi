import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCData001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LCData001 :
  ((∃ seg : List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  seg.length = 3 ∧
  seg.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1050000000000000000, -16⟩ ∧
  seg.getD 2 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 983 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 982 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1261057062361112456, 1⟩ ∧
  row.2.length = 983 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 982 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1262043001781248103, 1⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 983 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 982 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨6488568798742295880, 15⟩ ∧
  row.2.length = 983 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 982 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨6484003390711495509, 15⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 983 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 982 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2226742088624379105, 19⟩ ∧
  row.2.length = 983 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 982 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2225831015187264070, 19⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.cseg_52_1, ⟨rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_47, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_70, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.c_82, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))
