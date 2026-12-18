import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps020.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps020 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_96 97 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_97_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_97_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_97_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_97) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_108 109 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_109_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_109_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_109_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_109_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_97_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_109_1)
