import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps003.Archive

set_option maxRecDepth 16384 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT8LGSteps003 :
  ((BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (72 - 71) (71 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_71 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_72) ∧
(BuchstabSwitchingK2.FiniteSlabs.addGapBin18.loopR BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_67 68 (1 + BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gpref_68_0.length) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gseg_68_1 BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_68_0 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gr_68_1) ∧
(BuchstabSwitchingK2.FiniteSlabs.runGapDp18.go (BuchstabSwitchingK2.FiniteSlabs.bins18For 8) 982 (104 - 103) (103 + 1) BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_103 = BuchstabSwitchingK2.FiniteSlabs.TrajT8L.g_104)) := by
  exact And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_72) (And.intro (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.grstep_68_1) (BuchstabSwitchingK2.FiniteSlabs.TrajT8L.gstep_104))
