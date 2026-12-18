import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData071.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData071 :
  ((∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 126624945394790472854189653795 ∧
  row.1.getD 1962 0 = 249 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 238) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 126624945394790472854189653795 ∧
  row.1.getD 1962 0 = 288 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 277) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 143262580012286249822856645173 ∧
  row.1.getD 1962 0 = 1627 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 1220) ∧
(∃ row : List Int × List Int,
  row.1.length = 1963 ∧
  row.1.getD 0 0 = 853757104873069231114854554277 ∧
  row.1.getD 1962 0 = 77736 ∧
  row.2.length = 1963 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 1962 0 = 73965)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_21, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_9_33, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_10_42, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_52_3, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))
