import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11.SwCellCheck_11_06

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_11_ok : ∀ c ∈ chunk11.certs, CellCheckValid inv128Val 11 c := by
  have h0 : ∀ c ∈ chunk11.certs.drop 0, CellCheckValid inv128Val 11 c :=
    (list_drop_mem_split 0 16 swCellCheck_11_00_ok (list_drop_mem_split 16 16 swCellCheck_11_01_ok (list_drop_mem_split 32 16 swCellCheck_11_02_ok (list_drop_mem_split 48 16 swCellCheck_11_03_ok (list_drop_mem_split 64 16 swCellCheck_11_04_ok (list_drop_mem_split 80 16 swCellCheck_11_05_ok (list_drop_mem_split 96 12 swCellCheck_11_06_ok (fun _ hc => by rw [show chunk11.certs.drop 108 = [] from rfl] at hc; cases hc))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk11.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 11 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_11_ok
