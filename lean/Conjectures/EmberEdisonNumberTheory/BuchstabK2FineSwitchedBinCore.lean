import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwBinValidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1RoundedCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwInv128Sound

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinValidSound, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Sound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore :
    ((∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    {si j : ℕ} (hj1 : 1 ≤ j)
    (hdom : (si = 16 ∧ j ≤ 282) ∨ (si = 8 ∧ j ≤ 600) ∨ (si = 4 ∧ j ≤ 455) ∨
            (si = 2 ∧ j ≤ 587) ∨ (si = 1 ∧ j ≤ 1199)),
BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinFullValid si j (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swBinOf si j)) ∧
(∀ {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert} {mpIds : List (List Nat)}
    (hq : 0 < fsiQ) (hr : 0 < fsiR) (hq128 : fsiQ ∣ 128) (hr128 : fsiR ∣ 128)
    (h : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellSlice inv128 k fsiQ fsiR cs mpIds = true),
∀ c ∈ cs, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellCheckValid inv128 k c) ∧
(∀ {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert}
    (hq : 0 < fsiQ) (hr : 0 < fsiR) (hq128 : fsiQ ∣ 128) (hr128 : fsiR ∣ 128)
    (h : BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellF1RoundedSlice inv128 k fsiQ fsiR cs = true),
∀ c ∈ cs, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.CellSmoothedF1RoundedValid inv128 k c) ∧
(∀ {k : ℕ} (h1 : 513 ≤ k) (h2 : k ≤ 2432),
∑ p ∈ BuchstabSwitchingK2.FiniteSlabs.swBinPrimes 128 k, (1 : ℝ) / (p : ℝ) ≤ (BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val k : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SW18 : ℝ))) := by
  exact ⟨
    BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.swBinOf_valid,
    BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellSlice_mem_valid,
    BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.checkCellF1RoundedSlice_mem_valid,
    BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.inv128Val_valid⟩
