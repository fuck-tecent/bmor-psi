import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck17.SwCellCheck_17_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck17.SwCellCheck_17_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck17.SwCellCheck_17_02

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_17_ok : ∀ c ∈ chunk17.certs, CellCheckValid inv128Val 17 c := by
  have h0 : ∀ c ∈ chunk17.certs.drop 0, CellCheckValid inv128Val 17 c :=
    (list_drop_mem_split 0 16 swCellCheck_17_00_ok (list_drop_mem_split 16 16 swCellCheck_17_01_ok (list_drop_mem_split 32 3 swCellCheck_17_02_ok (fun _ hc => by rw [show chunk17.certs.drop 35 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck17 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk17.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 17 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_17_ok
