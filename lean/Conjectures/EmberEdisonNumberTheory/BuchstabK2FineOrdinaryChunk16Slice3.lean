import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice3.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk16Slice3 :
  (∀ c ∈ (BuchstabSwitchingK2.FiniteSlabs.chunk16.certs.drop 39).take 17,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk16.dpTab (fun _ => 0) c) :=
  BuchstabSwitchingK2.FiniteSlabs.OrdCh16Slice3.cells_ok
