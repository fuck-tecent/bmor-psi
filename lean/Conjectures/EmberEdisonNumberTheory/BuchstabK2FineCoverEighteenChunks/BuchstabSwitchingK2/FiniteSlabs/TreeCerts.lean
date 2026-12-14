import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.Certs_TreeChunk01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.Certs_TreeChunk02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.Certs_TreeChunk03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.Certs_TreeChunk04

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.TreeCerts (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs
def allTreesFrom04 : List TreeCertEntry := treeChunk04Entries
def allTreesFrom03 : List TreeCertEntry := treeChunk03Entries ++ allTreesFrom04
def allTreesFrom02 : List TreeCertEntry := treeChunk02Entries ++ allTreesFrom03
def allTreesFrom01 : List TreeCertEntry := treeChunk01Entries ++ allTreesFrom02
theorem allTreesValidFrom04 : checkTreeTableAux sharedGrids.treeMetaTab 1170 allTreesFrom04 = true := treeChunk04_ok
private theorem hlen03 : 780 + treeChunk03Entries.length = 1170 := by decide +kernel
theorem allTreesValidFrom03 : checkTreeTableAux sharedGrids.treeMetaTab 780 allTreesFrom03 = true :=
  checkTreeTableAux_append treeChunk03_ok (hlen03.symm ▸ allTreesValidFrom04)
private theorem hlen02 : 390 + treeChunk02Entries.length = 780 := by decide +kernel
theorem allTreesValidFrom02 : checkTreeTableAux sharedGrids.treeMetaTab 390 allTreesFrom02 = true :=
  checkTreeTableAux_append treeChunk02_ok (hlen02.symm ▸ allTreesValidFrom03)
private theorem hlen01 : 0 + treeChunk01Entries.length = 390 := by decide +kernel
theorem allTreesValidFrom01 : checkTreeTableAux sharedGrids.treeMetaTab 0 allTreesFrom01 = true :=
  checkTreeTableAux_append treeChunk01_ok (hlen01.symm ▸ allTreesValidFrom02)
abbrev sharedTreeEntries : List TreeCertEntry := allTreesFrom01
theorem sharedTrees_valid : checkTreeTable sharedTreeEntries sharedGrids.treeMetaTab = true := allTreesValidFrom01
end BuchstabSwitchingK2.FiniteSlabs
