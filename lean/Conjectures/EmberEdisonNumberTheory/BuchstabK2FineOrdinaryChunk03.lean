import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk03.Certificate

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryChunk03 :
  (∀ (tml : Nat → Int), ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk03.certs,
  BuchstabSwitchingK2.FiniteSlabs.OrdCellCertOK BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt BuchstabSwitchingK2.FiniteSlabs.chunk03.dpTab tml c) :=
  BuchstabSwitchingK2.FiniteSlabs.ordCh03_valid
