import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightQuadGap.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightQuadGap :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runGapDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 79 457
(out.1.getD 457 0 = 1239858222324425315593997) ∧
(out.2.getD 457 0 = 1228983192449582062275056)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajT8Q.g_79_eq]
  exact ⟨rfl, rfl⟩
