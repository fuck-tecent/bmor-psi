import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightLinearGap.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightLinearGap :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runGapDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 97 561
(out.1.getD 561 0 = 1427826088367124609932680) ∧
(out.2.getD 561 0 = 1410596741727494272545153)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajT8LF.g_97_eq]
  exact ⟨rfl, rfl⟩
