import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGData001 :
  ((∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 93418035845069994990189032387 ∧
  row.1.getD 919 0 = 30 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 30) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 1954272499865080645054659958139 ∧
  row.1.getD 919 0 = 3462966197981568263040 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 3459744147041251134943) ∧
(∃ row : List Int × List Int,
  row.1.length = 920 ∧
  row.1.getD 0 0 = 2513085077499379250048366955945 ∧
  row.1.getD 919 0 = 793172722050633750601739 ∧
  row.2.length = 920 ∧
  row.2.getD 0 0 = 0 ∧
  row.2.getD 919 0 = 788917728039786211435807)) := by
  exact And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_7_11, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (And.intro (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_116, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) (⟨BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_149, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
