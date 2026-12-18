import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps025.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiCSteps025 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (185 - 184) (184 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_184 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_185) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_170 171 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cpref_171_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cseg_171_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cr_171_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_171) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 1) (191 - 190) (190 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_190 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.c_191)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_185) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.crstep_171_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.cstep_191))
