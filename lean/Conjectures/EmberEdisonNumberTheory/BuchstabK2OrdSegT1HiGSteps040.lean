import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps040.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps040 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_203 204 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_204_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_204_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_204_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_204_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_215 216 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_216_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_215 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_216_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_204_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_216_0)
