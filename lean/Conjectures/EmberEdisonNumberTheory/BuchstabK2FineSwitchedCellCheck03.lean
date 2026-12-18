import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03.SwCellCheck_03_08

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_03_ok : ∀ c ∈ chunk03.certs, CellCheckValid inv128Val 3 c := by
  have h0 : ∀ c ∈ chunk03.certs.drop 0, CellCheckValid inv128Val 3 c :=
    (list_drop_mem_split 0 16 swCellCheck_03_00_ok (list_drop_mem_split 16 16 swCellCheck_03_01_ok (list_drop_mem_split 32 16 swCellCheck_03_02_ok (list_drop_mem_split 48 16 swCellCheck_03_03_ok (list_drop_mem_split 64 16 swCellCheck_03_04_ok (list_drop_mem_split 80 16 swCellCheck_03_05_ok (list_drop_mem_split 96 16 swCellCheck_03_06_ok (list_drop_mem_split 112 16 swCellCheck_03_07_ok (list_drop_mem_split 128 4 swCellCheck_03_08_ok (fun _ hc => by rw [show chunk03.certs.drop 132 = [] from rfl] at hc; cases hc))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk03.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 3 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_03_ok
