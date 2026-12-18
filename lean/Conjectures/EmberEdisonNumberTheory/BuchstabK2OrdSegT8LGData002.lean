import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGData002 :
  ((∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 177388043226280100766740671121 ∧
  row.1.getD 982 0 = 81154822521168652822 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 80969697862584139944) ∧
(∃ row : List Int × List Int,
  row.1.length = 983 ∧
  row.1.getD 0 0 = 204401346769908620845584787781 ∧
  row.1.getD 982 0 = 3752411549238579471392 ∧
  row.2.length = 983 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 982 0 = 3750787450408647360736)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_111, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_127, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
