import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_8_36.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_8_37 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_8_36 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_8) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_9 10 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_10_9.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_10_10 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_10_9 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_10_10)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_8_37) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_10_10)
