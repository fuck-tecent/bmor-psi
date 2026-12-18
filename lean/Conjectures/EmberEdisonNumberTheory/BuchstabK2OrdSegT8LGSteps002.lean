import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps002.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps002 :
  ((BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_55 56 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gpref_56_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gseg_56_1 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_56_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_56_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_67 68 1 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gpref_68_0 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_67 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_68_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.grstep_56_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.grstep_68_0)
