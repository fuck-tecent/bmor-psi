import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps006.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1LoGSteps006 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_36 37 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_37_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_36 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_37_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_47 48 1 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gpref_48_0 BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.g_47 = BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.gr_48_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_37_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT1Lo.grstep_48_0)
