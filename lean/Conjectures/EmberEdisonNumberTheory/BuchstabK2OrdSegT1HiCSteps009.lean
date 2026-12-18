import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps009.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps009 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_20 21 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_21_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_21_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_21_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_21_6) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_23 24 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_24_9.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_24_10 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_24_9 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_24_10)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_21_6) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_24_10)
