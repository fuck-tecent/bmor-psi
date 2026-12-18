import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData007.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData007 :
  ((∃ seg : List Int,
  seg.length = 3 ∧
  seg.getD 0 0 = 1 ∧
  seg.getD 2 0 = 1) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 210615262080074305205820551704 ∧
  row.1.getD 919 0 = 4537 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 7080) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 244386040188034838213533315723 ∧
  row.1.getD 919 0 = 6453 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 9038) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 345890993185985212217032048110 ∧
  row.1.getD 919 0 = 13222 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 16673) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 2750156494860446367054550233899 ∧
  row.1.getD 919 0 = 3598624354622100056705375 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 3596427619587481442737002)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_63_1, ⟨rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_14_2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_16_4, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_22_1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_163, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))))
