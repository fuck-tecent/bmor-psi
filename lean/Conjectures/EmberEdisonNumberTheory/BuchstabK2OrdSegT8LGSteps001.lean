import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps001.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps001 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (22 - 0) (0 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_22) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_47 48 1 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gpref_48_0 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_47 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_48_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_55 56 1 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gpref_56_0 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_55 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_56_0)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_22) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.grstep_48_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.grstep_56_0))
