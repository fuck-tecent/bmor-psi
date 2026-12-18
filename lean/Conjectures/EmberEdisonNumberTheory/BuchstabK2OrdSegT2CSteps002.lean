import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_17 18 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.cpref_18_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.cseg_18_2 BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_18_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_18_2) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_28 29 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.cpref_29_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.cseg_29_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_29_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_29_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.crstep_18_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.crstep_29_1)
