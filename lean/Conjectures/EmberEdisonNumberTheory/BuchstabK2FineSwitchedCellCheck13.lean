import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13.SwCellCheck_13_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13.SwCellCheck_13_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13.SwCellCheck_13_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13.SwCellCheck_13_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13.SwCellCheck_13_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13.SwCellCheck_13_05

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_13_ok : ∀ c ∈ chunk13.certs, CellCheckValid inv128Val 13 c := by
  have h0 : ∀ c ∈ chunk13.certs.drop 0, CellCheckValid inv128Val 13 c :=
    (list_drop_mem_split 0 16 swCellCheck_13_00_ok (list_drop_mem_split 16 16 swCellCheck_13_01_ok (list_drop_mem_split 32 16 swCellCheck_13_02_ok (list_drop_mem_split 48 16 swCellCheck_13_03_ok (list_drop_mem_split 64 16 swCellCheck_13_04_ok (list_drop_mem_split 80 7 swCellCheck_13_05_ok (fun _ hc => by rw [show chunk13.certs.drop 87 = [] from rfl] at hc; cases hc)))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk13.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 13 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_13_ok
