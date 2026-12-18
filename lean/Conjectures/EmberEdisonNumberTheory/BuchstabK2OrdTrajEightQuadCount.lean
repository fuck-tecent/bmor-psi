import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightQuadCount.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightQuadCount :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runCountDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 79 457
(out.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1700339603220035722, 0⟩) ∧
(out.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1688630020928806293, 0⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajT8Q.c_79_eq]
  exact ⟨rfl, rfl⟩
