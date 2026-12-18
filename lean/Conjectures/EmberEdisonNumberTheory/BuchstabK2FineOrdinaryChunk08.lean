import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk08.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk08 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk08.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk08.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh08_valid
