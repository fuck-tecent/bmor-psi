import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk14.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk14 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk14.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk14.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh14_valid
