import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps004.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps004 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_31 32 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_32_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_31 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_32_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_46 47 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_47_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cseg_47_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_47_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_47)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_32_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_47_1)
