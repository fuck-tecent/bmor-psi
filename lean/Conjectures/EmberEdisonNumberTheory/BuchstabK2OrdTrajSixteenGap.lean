import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajSixteenGap.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajSixteenGap :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runGapDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 16) 76 461
(out.1.getD 461 0 = 154038948063375982927852) ∧
(out.2.getD 461 0 = 149869811218544075635206)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajT16.g_76_eq]
  exact ⟨rfl, rfl⟩
