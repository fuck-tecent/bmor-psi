import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps006 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_50 51 1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_51_0 BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_50 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_51_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_61 62 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_62_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT2.gseg_62_1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_62_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_62_1)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_51_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_62_1)
