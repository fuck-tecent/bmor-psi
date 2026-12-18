import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaStopsNonneg.Scalars

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaStopsNonneg :
    ∀ m : Nat, m ∈ ([15, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 33, 38, 41, 46, 52] : List Nat) → ∀ s : Int, s ∈ BuchstabSwitchingK2.FiniteSlabs.computeTreeStops18 m → 0 ≤ s := by
  intro m hm s hs
  exact BuchstabSwitchingK2.FiniteSlabs.checkStopsNN_sound BuchstabSwitchingK2.FiniteSlabs.distinctTreeMs BuchstabSwitchingK2.FiniteSlabs.distinctTreeMs_nn m hm s hs
