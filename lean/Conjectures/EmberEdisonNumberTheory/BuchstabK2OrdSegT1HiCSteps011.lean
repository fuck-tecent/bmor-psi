import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps011.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps011 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_27 28 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_28_6.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_28_7 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_28_6 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_28_7) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_31 32 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_32_7.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_32_8 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_32_7 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_32)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_28_7) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_32_8)
