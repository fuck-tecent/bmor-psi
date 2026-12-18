import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps026.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps026 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (192 - 191) (191 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_191 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_192) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (239 - 238) (238 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_238 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_239)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_192) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_239)
