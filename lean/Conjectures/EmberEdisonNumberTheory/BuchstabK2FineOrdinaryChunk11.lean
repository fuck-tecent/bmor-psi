import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk11.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk11 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk11.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk11.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh11_valid
