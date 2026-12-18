import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CData006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CData006 :
  ((∃ seg : List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  seg.length = 4 ∧
  seg.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1218088370296526380, 112⟩ ∧
  seg.getD 3 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨6859193669534183800, 136⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 962 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 961 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4376201801111439411, 3⟩ ∧
  row.2.length = 962 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 961 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4376201801111439411, 3⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 962 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 961 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3226642397385903249, 159⟩ ∧
  row.2.length = 962 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 961 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3226564228384649072, 159⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.cseg_52_1, ⟨rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_12_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_51_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
