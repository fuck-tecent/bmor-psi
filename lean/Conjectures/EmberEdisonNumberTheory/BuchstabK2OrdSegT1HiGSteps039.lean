import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps039.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps039 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_191 192 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_192_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_192_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_192_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_192_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_203 204 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_204_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_203 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_204_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_192_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_204_0)
