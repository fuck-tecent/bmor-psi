import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData003 :
  ((∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 143262580012286249822856645173 ∧
  row.1.getD 919 0 = 1865 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 3785) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 955343439869239754170936374459 ∧
  row.1.getD 919 0 = 461641523 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 461625821) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 1056775132295428628744797534179 ∧
  row.1.getD 919 0 = 77701658946 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 77697509382)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_10_6, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_58_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_63, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
