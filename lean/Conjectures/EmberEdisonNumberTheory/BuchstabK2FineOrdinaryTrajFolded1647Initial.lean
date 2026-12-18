import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTrajFolded1647Initial.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTrajFolded1647Initial :
  (let head := BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false
let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 16) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).1
  76 461 head.2.1 head.2.2 (-18) true
(out.1.1.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨7697682512514553212, -13⟩) ∧
(out.1.2.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨7500948374316951875, -13⟩) ∧
(out.2.1.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2912041190562913574, -10⟩) ∧
(out.2.2.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2834785260380953451, -10⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF16_47_0.f_76_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
