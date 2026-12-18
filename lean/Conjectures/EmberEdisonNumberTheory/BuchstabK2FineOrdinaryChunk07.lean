import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk07.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk07 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk07.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk07.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh07_valid
