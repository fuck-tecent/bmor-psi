import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMoments.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertTree

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMoments :
    ∀ {m : ℕ} (T : BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree), m ≤ 52 →
      BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree.WellFormed m T →
      0 ≤ BuchstabSwitchingK2.FiniteSlabs.treeGap18 (BuchstabSwitchingK2.FiniteSlabs.computeTreeStops18 m) m 1 T ∧
        BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree.normalizedTreeGap
            (fun i => 1 / ((BuchstabSwitchingK2.FiniteSlabs.oddPrimes52.getD i 3 : ℝ) - 1)) m m T ≤
          (BuchstabSwitchingK2.FiniteSlabs.treeGap18 (BuchstabSwitchingK2.FiniteSlabs.computeTreeStops18 m) m 1 T : ℝ) /
            (BuchstabSwitchingK2.FiniteSlabs.OrdS18 : ℝ) := by
  intro m T hm hT
  exact BuchstabSwitchingK2.FiniteSlabs.treeGap18_sound hm T hT
