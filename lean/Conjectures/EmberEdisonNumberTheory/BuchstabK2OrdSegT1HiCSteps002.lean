import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_6 7 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_7_17.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_7_18 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_7_17 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_7_18) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_7 8 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_8_35.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_8_36 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_8_35 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_8_36)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_7_18) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_8_36)
