import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps041.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGSteps041 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_215 216 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_216_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gseg_216_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_216_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_216_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_227 228 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gpref_228_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.g_227 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.gr_228_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_216_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi.grstep_228_0)
