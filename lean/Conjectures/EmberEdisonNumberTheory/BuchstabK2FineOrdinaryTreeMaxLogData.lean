import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMaxLogData.BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryTreeMaxLogData :
  (∃ tab : BuchstabSwitchingK2.FiniteSlabs.ZTab,
  ∀ idx, idx < BuchstabSwitchingK2.FiniteSlabs.sharedTreeEntries.length →
    tab.get idx =
      (BuchstabSwitchingK2.FiniteSlabs.computeTreeMoments18
        (BuchstabSwitchingK2.FiniteSlabs.sharedTreeEntries.getD idx ⟨0, 0, .evenNode []⟩).tree).2.2.2.2) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.sharedTreeMaxLogTab, BuchstabSwitchingK2.FiniteSlabs.sharedTreeMaxLogTab_eq⟩
