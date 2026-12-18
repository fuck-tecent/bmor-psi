import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps012.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps012 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_32 33 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_33_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_32 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_33_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_36 37 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_37_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_37_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_37_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_37)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_33_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_37_7)
