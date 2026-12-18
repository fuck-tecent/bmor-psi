import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15.SwCellCheck_15_18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_15_ok : ∀ c ∈ chunk15.certs, CellCheckValid inv128Val 15 c := by
  have h0 : ∀ c ∈ chunk15.certs.drop 0, CellCheckValid inv128Val 15 c :=
    (list_drop_mem_split 0 4 swCellCheck_15_00_ok (list_drop_mem_split 4 4 swCellCheck_15_01_ok (list_drop_mem_split 8 4 swCellCheck_15_02_ok (list_drop_mem_split 12 4 swCellCheck_15_03_ok (list_drop_mem_split 16 4 swCellCheck_15_04_ok (list_drop_mem_split 20 4 swCellCheck_15_05_ok (list_drop_mem_split 24 4 swCellCheck_15_06_ok (list_drop_mem_split 28 4 swCellCheck_15_07_ok (list_drop_mem_split 32 4 swCellCheck_15_08_ok (list_drop_mem_split 36 4 swCellCheck_15_09_ok (list_drop_mem_split 40 4 swCellCheck_15_10_ok (list_drop_mem_split 44 4 swCellCheck_15_11_ok (list_drop_mem_split 48 4 swCellCheck_15_12_ok (list_drop_mem_split 52 4 swCellCheck_15_13_ok (list_drop_mem_split 56 4 swCellCheck_15_14_ok (list_drop_mem_split 60 4 swCellCheck_15_15_ok (list_drop_mem_split 64 4 swCellCheck_15_16_ok (list_drop_mem_split 68 4 swCellCheck_15_17_ok (list_drop_mem_split 72 2 swCellCheck_15_18_ok (fun _ hc => by rw [show chunk15.certs.drop 74 = [] from rfl] at hc; cases hc))))))))))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk15.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 15 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_15_ok
