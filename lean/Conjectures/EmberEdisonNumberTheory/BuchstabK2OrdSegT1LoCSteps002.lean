import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoCSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_9 10 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_10_4.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cseg_10_5 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_10_4 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_10) ∧
(BuchstabSwitchingK2.FiniteSlabs.addCountBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_18 19 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cpref_19_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.c_18 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.cr_19_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_10_5) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.crstep_19_0)
