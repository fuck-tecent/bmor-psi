import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData057.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData057 :
  ((∃ seg : List Int,
  seg.length = 2 ∧
  seg.getD 0 0 = 57395485 ∧
  seg.getD 1 0 = 31126) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 633669383013077974536247317273 ∧
  row.1.getD 1962 0 = 42916 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 40170)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_231_1, ⟨rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_39_8, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
