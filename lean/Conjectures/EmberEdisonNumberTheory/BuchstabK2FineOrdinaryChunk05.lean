import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk05.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk05 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk05.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk05.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh05_valid
