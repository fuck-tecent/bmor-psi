import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08.SwCellCheck_08_07

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_08_ok : ∀ c ∈ chunk08.certs, CellCheckValid inv128Val 8 c := by
  have h0 : ∀ c ∈ chunk08.certs.drop 0, CellCheckValid inv128Val 8 c :=
    (list_drop_mem_split 0 16 swCellCheck_08_00_ok (list_drop_mem_split 16 16 swCellCheck_08_01_ok (list_drop_mem_split 32 16 swCellCheck_08_02_ok (list_drop_mem_split 48 16 swCellCheck_08_03_ok (list_drop_mem_split 64 16 swCellCheck_08_04_ok (list_drop_mem_split 80 16 swCellCheck_08_05_ok (list_drop_mem_split 96 16 swCellCheck_08_06_ok (list_drop_mem_split 112 16 swCellCheck_08_07_ok (fun _ hc => by rw [show chunk08.certs.drop 128 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk08.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 8 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_08_ok
