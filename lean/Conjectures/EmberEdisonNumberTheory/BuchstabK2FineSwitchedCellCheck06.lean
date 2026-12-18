import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06.SwCellCheck_06_08

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_06_ok : ∀ c ∈ chunk06.certs, CellCheckValid inv128Val 6 c := by
  have h0 : ∀ c ∈ chunk06.certs.drop 0, CellCheckValid inv128Val 6 c :=
    (list_drop_mem_split 0 16 swCellCheck_06_00_ok (list_drop_mem_split 16 16 swCellCheck_06_01_ok (list_drop_mem_split 32 16 swCellCheck_06_02_ok (list_drop_mem_split 48 16 swCellCheck_06_03_ok (list_drop_mem_split 64 16 swCellCheck_06_04_ok (list_drop_mem_split 80 16 swCellCheck_06_05_ok (list_drop_mem_split 96 16 swCellCheck_06_06_ok (list_drop_mem_split 112 16 swCellCheck_06_07_ok (list_drop_mem_split 128 9 swCellCheck_06_08_ok (fun _ hc => by rw [show chunk06.certs.drop 137 = [] from rfl] at hc; cases hc))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk06.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 6 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_06_ok
