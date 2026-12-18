import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_00
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14.SwCellCheck_14_18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem swCellCheck_14_ok : ∀ c ∈ chunk14.certs, CellCheckValid inv128Val 14 c := by
  have h0 : ∀ c ∈ chunk14.certs.drop 0, CellCheckValid inv128Val 14 c :=
    (list_drop_mem_split 0 4 swCellCheck_14_00_ok (list_drop_mem_split 4 4 swCellCheck_14_01_ok (list_drop_mem_split 8 4 swCellCheck_14_02_ok (list_drop_mem_split 12 4 swCellCheck_14_03_ok (list_drop_mem_split 16 4 swCellCheck_14_04_ok (list_drop_mem_split 20 4 swCellCheck_14_05_ok (list_drop_mem_split 24 4 swCellCheck_14_06_ok (list_drop_mem_split 28 4 swCellCheck_14_07_ok (list_drop_mem_split 32 4 swCellCheck_14_08_ok (list_drop_mem_split 36 4 swCellCheck_14_09_ok (list_drop_mem_split 40 4 swCellCheck_14_10_ok (list_drop_mem_split 44 4 swCellCheck_14_11_ok (list_drop_mem_split 48 4 swCellCheck_14_12_ok (list_drop_mem_split 52 4 swCellCheck_14_13_ok (list_drop_mem_split 56 4 swCellCheck_14_14_ok (list_drop_mem_split 60 4 swCellCheck_14_15_ok (list_drop_mem_split 64 4 swCellCheck_14_16_ok (list_drop_mem_split 68 4 swCellCheck_14_17_ok (list_drop_mem_split 72 2 swCellCheck_14_18_ok (fun _ hc => by rw [show chunk14.certs.drop 74 = [] from rfl] at hc; cases hc))))))))))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14 :
  ∀ c ∈ BuchstabSwitchingK2.FiniteSlabs.chunk14.certs,
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val 14 c :=
  BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swCellCheck_14_ok
