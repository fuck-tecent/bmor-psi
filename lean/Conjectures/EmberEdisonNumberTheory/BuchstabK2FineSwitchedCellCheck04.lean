import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04.SwCellCheck_04_09

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_04_ok : ∀ c ∈ chunk04.certs, CellCheckValid inv128Val 4 c := by
  have h0 : ∀ c ∈ chunk04.certs.drop 0, CellCheckValid inv128Val 4 c :=
    (list_drop_mem_split 0 16 swCellCheck_04_00_ok (list_drop_mem_split 16 16 swCellCheck_04_01_ok (list_drop_mem_split 32 16 swCellCheck_04_02_ok (list_drop_mem_split 48 16 swCellCheck_04_03_ok (list_drop_mem_split 64 16 swCellCheck_04_04_ok (list_drop_mem_split 80 16 swCellCheck_04_05_ok (list_drop_mem_split 96 16 swCellCheck_04_06_ok (list_drop_mem_split 112 16 swCellCheck_04_07_ok (list_drop_mem_split 128 16 swCellCheck_04_08_ok (list_drop_mem_split 144 9 swCellCheck_04_09_ok (fun _ hc => by rw [show chunk04.certs.drop 153 = [] from rfl] at hc; cases hc)))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk04.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 4 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_04_ok
