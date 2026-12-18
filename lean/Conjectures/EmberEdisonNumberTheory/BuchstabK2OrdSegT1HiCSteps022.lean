import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps022.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps022 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_122 123 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_123_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_123_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_123_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_123) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_138 139 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_139_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_138 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_139_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_123_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_139_0)
