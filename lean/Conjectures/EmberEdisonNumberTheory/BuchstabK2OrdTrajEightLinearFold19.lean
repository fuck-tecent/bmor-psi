import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightLinearFold19.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightLinearFold19 :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 19).1 97 561 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 19 false).2.2 (-18) false
(out.1.1.getD 561 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨2988252701782813360, 5⟩) ∧
(out.1.2.getD 561 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3002509805470777944, 5⟩) ∧
(out.2.1.getD 561 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4479959414785879630, -15⟩) ∧
(out.2.2.getD 561 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨4479959414785879630, -15⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF8LF_19_0.f_97_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
