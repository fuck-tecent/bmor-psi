import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps021.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps021 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_108 109 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_109_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_109_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_109_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_109) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_122 123 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_123_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_122 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_123_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_109_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_123_0)
