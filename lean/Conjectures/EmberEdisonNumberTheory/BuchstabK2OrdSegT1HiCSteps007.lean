import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps007.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps007 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_15 16 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_16_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_15 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_16_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_17 18 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_18_7.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_18_8 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_18_7 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_18_8)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_16_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_18_8)
