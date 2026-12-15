import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreePacking.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaFast

set_option maxRecDepth 200000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreePacking :
    ∃ rv : BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.Rev4,
      rv = BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.buildRev4 (BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.LaneTrie.collect BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548) ∧
      ∀ pt : BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.PlanTree, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.PlanBranchesValid BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548 pt →
        BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.checkPlanTree rv BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.PState.rootInit pt = true →
        BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.PlanBoundsHold [] pt := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.rev4Fast, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.rev4Fast_eq, ?_⟩
  intro pt hBranches hCheck
  exact BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.checkPlanTreeFast_sound hBranches
    (BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.checkPlanTreeFast_eq pt BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.PState.rootInit ▸ hCheck)
