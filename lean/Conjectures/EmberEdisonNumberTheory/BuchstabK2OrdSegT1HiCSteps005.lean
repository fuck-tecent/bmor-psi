import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps005.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps005 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_10 11 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_11_26.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_11_27 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_11_26 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_11) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_12 13 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_13_18.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_13_19 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_13_18 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_13_19)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_11_27) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_13_19)
