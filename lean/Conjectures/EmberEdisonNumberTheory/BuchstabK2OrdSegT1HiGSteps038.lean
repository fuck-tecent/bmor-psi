import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps038.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps038 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_179 180 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_180_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_180_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_180_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_180_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_191 192 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_192_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_191 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_192_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_180_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_192_0)
