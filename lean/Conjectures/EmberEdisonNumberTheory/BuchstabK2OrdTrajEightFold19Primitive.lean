import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold19Primitive.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold19Primitive :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).1 79 457 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 true).2.2 (-18) true
(out.1.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5313729546261130739, -1⟩) ∧
(out.1.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5248486432879395277, -1⟩) ∧
(out.2.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2225962527972976507, 2⟩) ∧
(out.2.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2198409792382241824, 2⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF8Q_19_P.f_79_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
