import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvPremise.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwPremisesGlueEnv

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
包络窗口前提入口（上游 `SwPremisesGlue` 第 1 节的独立分包）。

对每个换筛分块 `k`（`1 ≤ k ≤ 18`）与每个 `N > 0`，在 GRH 前提 `UpstreamGRHPremise` 下证明
`EnvWindowValid k N`：`envLookupBMax k` 的每个窗口条目都对应 `envTabOfChunk k` 中的
`SciHi × SciHi × SciHi` 证书 `e`，并存在非负实数 `cVal`、`sVal`、`fVal`（分别由 `SciHi.MemUpper`
上界控制），使任意本原 Dirichlet 特征 `ψ`（模 `f > 1`）与任意 `t : ℝ` 的梯形素数和满足
`‖trapezoidPrimeSum … N ψ t‖ ≤ cVal + sVal · log f + fVal · log (4 + |t|)`。
这正是 `SwDecompSound` / `SwChunkDispatch` 所需的包络前提分量（`hEnv`）。

Entry of the envelope-window premise branch (upstream `SwPremisesGlue`, section 1).

For every switched chunk `k` with `1 ≤ k ≤ 18` and every `N > 0`, and under the GRH premise
`UpstreamGRHPremise`, this proves `EnvWindowValid k N`: every window entry returned by
`envLookupBMax k` is matched by a `SciHi × SciHi × SciHi` certificate `e` of `envTabOfChunk k`
together with non-negative reals `cVal`, `sVal`, `fVal` (bounded by `SciHi.MemUpper`) such that
for every primitive Dirichlet character `ψ` of modulus `f > 1` and every `t : ℝ` the trapezoid
prime sum satisfies `‖trapezoidPrimeSum … N ψ t‖ ≤ cVal + sVal · log f + fVal · log (4 + |t|)`.
This is exactly the envelope premise component (`hEnv`) consumed by `SwDecompSound` /
`SwChunkDispatch`.
-/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvPremise :
    ∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 18) {N : ℕ} (hN : 0 < N),
    BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.EnvWindowValid k N := by
  intro hGRH k hk N hN
  exact envWindowValid_all18 hGRH hk hN
