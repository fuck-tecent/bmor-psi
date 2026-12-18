import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps007.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT2GSteps007 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (69 - 68) (68 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_68 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_69) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_62 63 1 BuchstabSwitchingK2.FiniteSlabs.TrajT2.gpref_63_0 BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_62 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.gr_63_0) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 2) 961 (92 - 91) (91 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_91 = BuchstabSwitchingK2.FiniteSlabs.TrajT2.g_92)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_69) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT2.grstep_63_0) (BuchstabSwitchingK2.FiniteSlabs.TrajT2.gstep_92))
