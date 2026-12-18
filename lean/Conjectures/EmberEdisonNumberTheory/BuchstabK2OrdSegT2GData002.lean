import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData002 :
  ((∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 609715699658889987707777567391 ∧
  row.1.getD 961 0 = 136344695017199573 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 136272656924337769) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 721134612870437653957243087586 ∧
  row.1.getD 961 0 = 48557200805009980542 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 48495146577069325444)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_89, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_105, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
