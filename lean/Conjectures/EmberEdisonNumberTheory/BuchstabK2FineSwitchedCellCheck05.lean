import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05.SwCellCheck_05_08

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_05_ok : ∀ c ∈ chunk05.certs, CellCheckValid inv128Val 5 c := by
  have h0 : ∀ c ∈ chunk05.certs.drop 0, CellCheckValid inv128Val 5 c :=
    (list_drop_mem_split 0 16 swCellCheck_05_00_ok (list_drop_mem_split 16 16 swCellCheck_05_01_ok (list_drop_mem_split 32 16 swCellCheck_05_02_ok (list_drop_mem_split 48 16 swCellCheck_05_03_ok (list_drop_mem_split 64 16 swCellCheck_05_04_ok (list_drop_mem_split 80 16 swCellCheck_05_05_ok (list_drop_mem_split 96 16 swCellCheck_05_06_ok (list_drop_mem_split 112 16 swCellCheck_05_07_ok (list_drop_mem_split 128 15 swCellCheck_05_08_ok (fun _ hc => by rw [show chunk05.certs.drop 143 = [] from rfl] at hc; cases hc))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk05.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 5 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_05_ok
