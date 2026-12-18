import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps007.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps007 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_47 48 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_48_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gseg_48_1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_48_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_48_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_59 60 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_60_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_59 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_60_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_48_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_60_0)
