import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps010.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps010 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_23 24 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_24_10.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_24_11 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_24_10 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_24_11) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_27 28 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_28_5.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_28_6 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_28_5 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_28_6)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_24_11) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_28_6)
