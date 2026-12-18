import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07.SwCellCheck_07_08

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_07_ok : ∀ c ∈ chunk07.certs, CellCheckValid inv128Val 7 c := by
  have h0 : ∀ c ∈ chunk07.certs.drop 0, CellCheckValid inv128Val 7 c :=
    (list_drop_mem_split 0 16 swCellCheck_07_00_ok (list_drop_mem_split 16 16 swCellCheck_07_01_ok (list_drop_mem_split 32 16 swCellCheck_07_02_ok (list_drop_mem_split 48 16 swCellCheck_07_03_ok (list_drop_mem_split 64 16 swCellCheck_07_04_ok (list_drop_mem_split 80 16 swCellCheck_07_05_ok (list_drop_mem_split 96 16 swCellCheck_07_06_ok (list_drop_mem_split 112 16 swCellCheck_07_07_ok (list_drop_mem_split 128 4 swCellCheck_07_08_ok (fun _ hc => by rw [show chunk07.certs.drop 132 = [] from rfl] at hc; cases hc))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk07.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 7 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_07_ok
