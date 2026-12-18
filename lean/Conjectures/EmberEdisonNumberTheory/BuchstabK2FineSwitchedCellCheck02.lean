import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02.SwCellCheck_02_07

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_02_ok : ∀ c ∈ chunk02.certs, CellCheckValid inv128Val 2 c := by
  have h0 : ∀ c ∈ chunk02.certs.drop 0, CellCheckValid inv128Val 2 c :=
    (list_drop_mem_split 0 16 swCellCheck_02_00_ok (list_drop_mem_split 16 16 swCellCheck_02_01_ok (list_drop_mem_split 32 16 swCellCheck_02_02_ok (list_drop_mem_split 48 16 swCellCheck_02_03_ok (list_drop_mem_split 64 16 swCellCheck_02_04_ok (list_drop_mem_split 80 16 swCellCheck_02_05_ok (list_drop_mem_split 96 16 swCellCheck_02_06_ok (list_drop_mem_split 112 6 swCellCheck_02_07_ok (fun _ hc => by rw [show chunk02.certs.drop 118 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk02.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 2 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_02_ok
