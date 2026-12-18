import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk13.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk13 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk13.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk13.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh13_valid
