import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice1.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice1 :
  (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk16.certs.drop 0).take 17,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk16.dpTab (fun _ => 0) c) :=
  BuchstabSwitchingK2.FiniteSlabs.OrdCh16Slice1.cells_ok
