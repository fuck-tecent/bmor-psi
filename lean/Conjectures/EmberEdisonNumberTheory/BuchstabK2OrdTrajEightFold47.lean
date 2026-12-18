import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold47.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold47 :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 47).1 68 457 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.2 (-18) true
(out.1.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨7544815454560824488, -2⟩) ∧
(out.1.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨7644350218826509141, -2⟩) ∧
(out.2.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3174902285050958700, 1⟩) ∧
(out.2.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3218060643025390703, 1⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF8Q_47_0.f_68_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
