import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10.SwCellCheck_10_07

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_10_ok : ∀ c ∈ chunk10.certs, CellCheckValid inv128Val 10 c := by
  have h0 : ∀ c ∈ chunk10.certs.drop 0, CellCheckValid inv128Val 10 c :=
    (list_drop_mem_split 0 16 swCellCheck_10_00_ok (list_drop_mem_split 16 16 swCellCheck_10_01_ok (list_drop_mem_split 32 16 swCellCheck_10_02_ok (list_drop_mem_split 48 16 swCellCheck_10_03_ok (list_drop_mem_split 64 16 swCellCheck_10_04_ok (list_drop_mem_split 80 16 swCellCheck_10_05_ok (list_drop_mem_split 96 16 swCellCheck_10_06_ok (list_drop_mem_split 112 5 swCellCheck_10_07_ok (fun _ hc => by rw [show chunk10.certs.drop 117 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk10.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 10 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_10_ok
