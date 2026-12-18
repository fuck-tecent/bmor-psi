import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12.SwCellCheck_12_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12.SwCellCheck_12_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12.SwCellCheck_12_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12.SwCellCheck_12_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12.SwCellCheck_12_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12.SwCellCheck_12_05

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_12_ok : ∀ c ∈ chunk12.certs, CellCheckValid inv128Val 12 c := by
  have h0 : ∀ c ∈ chunk12.certs.drop 0, CellCheckValid inv128Val 12 c :=
    (list_drop_mem_split 0 16 swCellCheck_12_00_ok (list_drop_mem_split 16 16 swCellCheck_12_01_ok (list_drop_mem_split 32 16 swCellCheck_12_02_ok (list_drop_mem_split 48 16 swCellCheck_12_03_ok (list_drop_mem_split 64 16 swCellCheck_12_04_ok (list_drop_mem_split 80 15 swCellCheck_12_05_ok (fun _ hc => by rw [show chunk12.certs.drop 95 = [] from rfl] at hc; cases hc)))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk12.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 12 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_12_ok
