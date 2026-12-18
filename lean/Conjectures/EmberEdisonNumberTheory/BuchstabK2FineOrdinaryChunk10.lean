import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk10.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk10 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk10.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk10.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh10_valid
