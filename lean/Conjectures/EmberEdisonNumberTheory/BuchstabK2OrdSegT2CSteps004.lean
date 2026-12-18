import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2CSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (53 - 52) (52 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_52 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_53) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_44 45 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.cpref_45_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.cseg_45_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.cr_45_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_45) ∧
(BuchstabSwitchingK2.FiniteSlabs.runCountDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) (77 - 76) (76 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_76 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.c_77)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_53) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.crstep_45_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.cstep_77))
