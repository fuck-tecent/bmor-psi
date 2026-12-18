import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightLinearCount.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightLinearCount :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runCountDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 97 561
(out.1.getD 561 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4984004821469178582, 5⟩) ∧
(out.2.getD 561 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨5012114105926610667, 5⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajT8LF.c_97_eq]
  exact ⟨rfl, rfl⟩
