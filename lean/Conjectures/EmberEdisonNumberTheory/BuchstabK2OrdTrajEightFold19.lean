import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold19.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold19 :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).1 79 457 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.2 (-18) true
(out.1.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1018101277926151886, 0⟩) ∧
(out.1.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1008440964421519503, 0⟩) ∧
(out.2.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4284126923444147600, 2⟩) ∧
(out.2.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4242810920924327630, 2⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF8Q_19_0.f_79_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
