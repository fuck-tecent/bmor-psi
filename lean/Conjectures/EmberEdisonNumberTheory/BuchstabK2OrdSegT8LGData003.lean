import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData003 :
  ((∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 150402721787882033628374851261 ∧
  row.1.getD 982 0 = 351583425157398726 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 351501305899105677) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 284206348827094934355394004215 ∧
  row.1.getD 982 0 = 2635795337396189921745800 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 2624655696952994134027941)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_95, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_174, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
