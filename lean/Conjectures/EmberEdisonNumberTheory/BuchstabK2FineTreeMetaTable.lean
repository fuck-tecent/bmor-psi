import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.TreeCerts
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTableChunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTableChunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable.Segment03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable.Segment04

namespace BuchstabSwitchingK2.FiniteSlabs
set_option maxRecDepth 200000 in
private theorem metaFrom04 : checkTreeMetaAux sharedGrids.treeMetaTab 1170 allTreesFrom04 = true := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable.Segment04
set_option maxRecDepth 200000 in
private theorem mlen03 : 780 + treeChunk03Entries.length = 1170 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem metaFrom03 : checkTreeMetaAux sharedGrids.treeMetaTab 780 allTreesFrom03 = true :=
  checkTreeMetaAux_append Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable.Segment03 (mlen03.symm ▸ metaFrom04)
set_option maxRecDepth 200000 in
private theorem mlen02 : 390 + treeChunk02Entries.length = 780 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem metaFrom02 : checkTreeMetaAux sharedGrids.treeMetaTab 390 allTreesFrom02 = true :=
  checkTreeMetaAux_append Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTableChunk02 (mlen02.symm ▸ metaFrom03)
set_option maxRecDepth 200000 in
private theorem mlen01 : 0 + treeChunk01Entries.length = 390 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem metaFrom01 : checkTreeMetaAux sharedGrids.treeMetaTab 0 allTreesFrom01 = true :=
  checkTreeMetaAux_append Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTableChunk01 (mlen01.symm ▸ metaFrom02)

/- Full 1,556-entry `TreeMetaTab` soundness theorem (`hTreeTab`). -/
set_option maxRecDepth 200000 in
theorem sharedTreeMetaTab_valid :
    checkTreeMetaTab sharedTreeEntries sharedGridsExt.treeMetaTab = true :=
  metaFrom01

end BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable :
    BuchstabSwitchingK2.FiniteSlabs.checkTreeMetaTab BuchstabSwitchingK2.FiniteSlabs.sharedTreeEntries BuchstabSwitchingK2.FiniteSlabs.sharedGridsExt.treeMetaTab = true :=
  BuchstabSwitchingK2.FiniteSlabs.sharedTreeMetaTab_valid
