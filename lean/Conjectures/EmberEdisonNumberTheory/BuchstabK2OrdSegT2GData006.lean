import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GData006 :
  ((∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 199020008377625780875066469799 ∧
  row.1.getD 961 0 = 6702 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 6733) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 226818668558783397581354579508 ∧
  row.1.getD 961 0 = 8611 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 8730) ∧
(∃ row : List Int × List Int,
  row.1.length = 962 ∧
  row.1.getD 0 0 = 254632139298185233088383578497 ∧
  row.1.getD 961 0 = 10797 ∧
  row.2.length = 962 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 961 0 = 11013)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_31_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_35_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_39_0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
