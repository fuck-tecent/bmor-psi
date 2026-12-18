import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps008.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps008 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_17 18 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_18_8.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_18_9 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_18_8 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_18_9) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_20 21 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_21_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_21_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_21_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_21_5)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_18_9) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_21_5)
