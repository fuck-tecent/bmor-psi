import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09.SwCellCheck_09_07

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_09_ok : ∀ c ∈ chunk09.certs, CellCheckValid inv128Val 9 c := by
  have h0 : ∀ c ∈ chunk09.certs.drop 0, CellCheckValid inv128Val 9 c :=
    (list_drop_mem_split 0 16 swCellCheck_09_00_ok (list_drop_mem_split 16 16 swCellCheck_09_01_ok (list_drop_mem_split 32 16 swCellCheck_09_02_ok (list_drop_mem_split 48 16 swCellCheck_09_03_ok (list_drop_mem_split 64 16 swCellCheck_09_04_ok (list_drop_mem_split 80 16 swCellCheck_09_05_ok (list_drop_mem_split 96 16 swCellCheck_09_06_ok (list_drop_mem_split 112 12 swCellCheck_09_07_ok (fun _ hc => by rw [show chunk09.certs.drop 124 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk09.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 9 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_09_ok
