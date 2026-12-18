import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold47Primitive.Checkpoints

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdTrajEightFold47Primitive :
  (let out := BuchstabSwitchingK2.FiniteSlabs.runFoldedDp18 (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 47).1 68 457 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.1 (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.2 (-18) true
(out.1.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3805356907130100336, -2⟩) ∧
(out.1.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨3854735498956976499, -2⟩) ∧
(out.2.1.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1594135467238800554, 1⟩) ∧
(out.2.2.getD 457 BuchstabSwitchingK2.FiniteSlabs.SciHi18.zero = ⟨1615450148444100696, 1⟩)) := by
  dsimp only
  rw [BuchstabSwitchingK2.FiniteSlabs.TrajF8Q_47_P.f_68_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩
