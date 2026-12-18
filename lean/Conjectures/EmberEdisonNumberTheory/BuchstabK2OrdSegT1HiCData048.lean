import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData048.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCData048 :
  ((∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1859291694718747819, 561⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1859291693564408154, 561⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1538876726074524235, 782⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1538848478684711885, 782⟩) ∧
(∃ row : List BuchstabSwitchingK2.FiniteSlabs.SciHi18 × List BuchstabSwitchingK2.FiniteSlabs.SciHi18,
  row.1.length = 1963 ∧
  row.1.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.1.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4013507309253120031, 801⟩ ∧
  row.2.length = 1963 ∧
  row.2.getD 0 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1000000000000000000, -18⟩ ∧
  row.2.getD 1962 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4014900377988210111, 801⟩)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_18_12, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_75_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_115_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
