import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeLanes.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaData

set_option maxRecDepth 200000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeLanes :
    ∃ lt : BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.LaneTrie,
      BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.checkLaneTrieWF lt = true ∧
        BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.LanesUnique lt ∧ (BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.LaneTrie.collect lt).length = 6548 := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548_wf, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548_unique, ?_⟩
  exact (BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.checkLaneTrieWF_sound BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548_wf).2.2.1
