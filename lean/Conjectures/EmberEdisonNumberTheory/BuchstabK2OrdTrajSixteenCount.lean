import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajSixteenCount.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajSixteenCount :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runCountDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 16) 76 461
(out.1.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1417660000000000000, -12⟩) ∧
(out.2.getD 461 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1388376000000000000, -12⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajT16.c_76_eq]
  exact ⟨rfl, rfl⟩
