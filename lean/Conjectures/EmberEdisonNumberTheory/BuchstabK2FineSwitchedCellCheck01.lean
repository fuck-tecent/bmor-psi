import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01.SwCellCheck_01_06

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_01_ok : ∀ c ∈ chunk01.certs, CellCheckValid inv128Val 1 c := by
  have h0 : ∀ c ∈ chunk01.certs.drop 0, CellCheckValid inv128Val 1 c :=
    (list_drop_mem_split 0 16 swCellCheck_01_00_ok (list_drop_mem_split 16 16 swCellCheck_01_01_ok (list_drop_mem_split 32 16 swCellCheck_01_02_ok (list_drop_mem_split 48 16 swCellCheck_01_03_ok (list_drop_mem_split 64 16 swCellCheck_01_04_ok (list_drop_mem_split 80 16 swCellCheck_01_05_ok (list_drop_mem_split 96 6 swCellCheck_01_06_ok (fun _ hc => by rw [show chunk01.certs.drop 102 = [] from rfl] at hc; cases hc))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk01.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 1 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_01_ok
