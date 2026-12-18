import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedQrPremise.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwPremisesGlueQr

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwPremisesGlue (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/


open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/--
QR 前提入口（上游 `SwPremisesGlue` 第 2 节的独立分包）。

对每个换筛分块 `k`（`1 ≤ k ≤ 18`），在 GRH 前提 `UpstreamGRHPremise` 下证明 `QrEntryValid k`：
`qrTreeOfChunk k` 的每个条目都对应 `chunkQrTabOf k` 中的一条 `QrRoots` 证书，其对角线界与非对角
（`2g` 间距）界满足 `DecompPrimeL2Bounds`，并由 `SciHi.MemUpper` 给出实数上界见证。
这正是 `SwDecompSound` / `SwChunkDispatch` 所需的 QR 前提分量（`hQr`）。

Entry of the QR premise branch (upstream `SwPremisesGlue`, section 2).

For every switched chunk `k` with `1 ≤ k ≤ 18`, and under the GRH premise `UpstreamGRHPremise`,
this proves `QrEntryValid k`: every entry of `qrTreeOfChunk k` is matched by a `QrRoots`
certificate of `chunkQrTabOf k` whose diagonal and off-diagonal (`2g`-spacing) root bounds
satisfy `DecompPrimeL2Bounds`, with `SciHi.MemUpper` witnesses for the real upper bounds.
This is exactly the QR premise component (`hQr`) consumed by `SwDecompSound` /
`SwChunkDispatch`.
-/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedQrPremise :
    ∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 18),
    BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.QrEntryValid k := by
  intro hGRH k hk1 hk2
  exact qrEntryValid_all18 hGRH hk1 hk2
