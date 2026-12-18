import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck17
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck18
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwChunkDispatch (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/--
块级元胞检查合成：对 `allChunksTo3685` 中的每个分块 `ch`，存在分块序号 `k`（`1 ≤ k ≤ 18`），
使 `ch` 的每个元胞证书 `c` 都满足 `CellCheckValid inv128Val k c`，即存在通过
`checkCellSlice` 的粗化参数 `(fsiQ, fsiR, kStart, kEnd)` 与缺失素数表，使
`checkCellFull` 对 `c` 求值为真。

这正是上游 `SwChunkDispatch.mkBundle` 所需的 `hCell` 组件（连同 `hk1`、`hk18`），
因此可直接接入 `SwChunkWitnessBundle`，进而接入 `SwitchedAllChunks` 的证书验证。

Chunk-level cell-check synthesis: for every chunk `ch` of `allChunksTo3685` there is a chunk
index `k` with `1 ≤ k ≤ 18` such that every cell certificate `c` of `ch` satisfies
`CellCheckValid inv128Val k c`, i.e. some coarsening `(fsiQ, fsiR, kStart, kEnd)` and missing-prime
table make `checkCellFull` evaluate to `true` on `c`.

This is exactly the `hCell` component (together with `hk1`, `hk18`) consumed by upstream
`SwChunkDispatch.mkBundle`, so it plugs straight into `SwChunkWitnessBundle` and hence into the
certificate verification of `SwitchedAllChunks`.
-/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck :
    ∀ ch ∈ BuchstabSwitchingK2.FiniteSlabs.allChunksTo3685,
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 18 ∧
        ∀ c ∈ ch.certs,
          BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid
            (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val) k c := by
  intro ch hch
  have hmem :
      ch ∈ allChunksTo3685 ↔
        ch = chunk01 ∨ ch = chunk02 ∨ ch = chunk03 ∨ ch = chunk04 ∨ ch = chunk05 ∨ ch = chunk06 ∨
        ch = chunk07 ∨ ch = chunk08 ∨ ch = chunk09 ∨ ch = chunk10 ∨ ch = chunk11 ∨ ch = chunk12 ∨
        ch = chunk13 ∨ ch = chunk14 ∨ ch = chunk15 ∨ ch = chunk16 ∨ ch = chunk17 ∨ ch = chunk18 := by
    simp only [allChunksTo3685, extChunks, allChunks,
      chunksFrom01, chunksFrom02, chunksFrom03, chunksFrom04, chunksFrom05,
      chunksFrom06, chunksFrom07, chunksFrom08, chunksFrom09, chunksFrom10,
      chunksFrom11, chunksFrom12, chunksFrom13, chunksFrom14, chunksFrom15, chunksFrom16,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  rcases hmem.mp hch with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck01⟩
  · exact ⟨2,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck02⟩
  · exact ⟨3,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck03⟩
  · exact ⟨4,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck04⟩
  · exact ⟨5,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck05⟩
  · exact ⟨6,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck06⟩
  · exact ⟨7,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck07⟩
  · exact ⟨8,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck08⟩
  · exact ⟨9,  by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck09⟩
  · exact ⟨10, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck10⟩
  · exact ⟨11, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck11⟩
  · exact ⟨12, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck12⟩
  · exact ⟨13, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck13⟩
  · exact ⟨14, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck14⟩
  · exact ⟨15, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck15⟩
  · exact ⟨16, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck16⟩
  · exact ⟨17, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck17⟩
  · exact ⟨18, by decide, by decide, Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedCellCheck18⟩
