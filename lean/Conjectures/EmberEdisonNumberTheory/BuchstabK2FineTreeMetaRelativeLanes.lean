import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaRelativeLanes.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaRel

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaRelativeLanes :
  ∀ (lo : Nat) (xs : List BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.SparseEntry),
  BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.isSortedLanes lo xs = true → ∀ e ∈ xs, lo ≤ e.lane :=
  BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.sorted_all_ge
