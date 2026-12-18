import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCData001 :
  ((∃ seg : List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  seg.length = 4 ∧
  seg.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1891365606653634600, 272⟩ ∧
  seg.getD 3 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2734085160186084860, 325⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 920 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 919 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨9735103093708215785, 355⟩ ∧
  row.2.length = 920 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 919 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨9731842221363398836, 355⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 920 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 919 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5979440267406800493, 365⟩ ∧
  row.2.length = 920 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 919 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5964189406346260545, 365⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cseg_48_1, ⟨rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_66, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_113, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
