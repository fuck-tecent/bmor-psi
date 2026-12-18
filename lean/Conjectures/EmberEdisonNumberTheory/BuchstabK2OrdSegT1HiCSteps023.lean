import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps023.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps023 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_138 139 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_139_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_139_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_139_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_139) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_154 155 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_155_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_154 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_155_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_139_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_155_0)
