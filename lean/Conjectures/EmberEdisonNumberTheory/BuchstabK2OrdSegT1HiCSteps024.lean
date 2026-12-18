import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps024.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps024 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_154 155 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_155_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_155_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_155_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_155) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_170 171 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_171_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_170 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_171_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_155_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_171_0)
