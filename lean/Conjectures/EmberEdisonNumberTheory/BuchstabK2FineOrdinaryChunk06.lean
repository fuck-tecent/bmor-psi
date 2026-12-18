import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk06.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk06 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk06.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk06.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh06_valid
