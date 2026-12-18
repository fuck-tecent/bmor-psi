import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps019.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps019 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_84 85 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_85_1.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_85_2 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_85_1 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_85) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_96 97 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_97_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_97_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_97_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_97_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_85_2) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_97_1)
