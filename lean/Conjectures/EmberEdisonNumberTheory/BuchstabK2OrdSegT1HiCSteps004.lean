import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_9 10 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_10_10.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_10_11 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_10_10 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_10_11) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_10 11 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_11_25.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_11_26 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_11_25 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_11_26)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_10_11) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_11_26)
