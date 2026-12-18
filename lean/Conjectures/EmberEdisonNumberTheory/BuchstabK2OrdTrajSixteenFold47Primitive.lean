import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajSixteenFold47Primitive.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajSixteenFold47Primitive :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 16) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).1 76 461 (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.2 (-18) true
(out.1.1.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3618593692908818747, -13⟩) ∧
(out.1.2.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3514863888494360179, -13⟩) ∧
(out.2.1.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1354129407580681954, -10⟩) ∧
(out.2.2.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1314460596622185176, -10⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF16_47_P.f_76_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
