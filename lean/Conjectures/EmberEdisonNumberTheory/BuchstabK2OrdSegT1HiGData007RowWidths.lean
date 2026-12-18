import Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData007RowWidths.Archive

open BuchstabSwitchingK2.FiniteSlabs.TrajT1Hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2OrdSegT1HiGData007RowWidths :
  ∃ rows : List (List Int × List Int),
  rows.length = 24 ∧
  rows.all (fun row => decide (row.1.length = 1963 ∧ row.2.length = 1963)) = true ∧
  (rows.head?.map (fun row => (row.1.getD 0 0, row.2.getD 1962 0))) =
    some (261276644058446753644130031869, 5799) ∧
  (rows.getLast?.map (fun row => (row.1.getD 1962 0, row.2.getD 1962 0))) =
    some (31956449808003807957685, 31953949201159284919341) := by
  refine ⟨[gr_17_5, gr_17_6, gr_17_7, gr_17_8, gr_17_9, gr_17_10, gr_17_11, gr_17_12, gr_17_13, gr_17_14, gr_17_15, gr_17_16, g_262, g_263, g_264, g_265, g_266, g_267, g_268, g_269, g_270, g_271, g_272, g_273], ?_⟩
  decide +kernel
