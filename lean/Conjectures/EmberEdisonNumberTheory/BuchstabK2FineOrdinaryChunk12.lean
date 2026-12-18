import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk12.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk12 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk12.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk12.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh12_valid
