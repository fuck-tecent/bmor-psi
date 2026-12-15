import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstDefs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.Decomposition
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTree

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/Regime2SlabBridge/SlabCertInstPrimeTree.lean
-/

open BuchstabSwitching.SieveInst

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree :
    (∃ es : ℕ → List BuchstabSwitching.SieveInst.PrimeLeafEntry,
  ∀ z : ℕ, z ≤ 27000 →
    ((es z).map (·.p)).Pairwise (· < ·) ∧
    ((es z).map (·.p)).toFinset = BuchstabSwitching.fullOddPrimesBelow z ∧
    ∀ e ∈ es z,
      ((e.gLb64 : ℝ) / (BuchstabSwitching.SieveInst.q64Scale : ℝ)) ≤ 1 / ((e.p : ℝ) - 1) ∧
      1 / ((e.p : ℝ) - 1) ≤ ((e.gUb64 : ℝ) / (BuchstabSwitching.SieveInst.q64Scale : ℝ))) := by
  refine ⟨oddPrimeEntriesList, ?_⟩
  intro z hz
  refine ⟨oddPrimesList_pairwise_lt z, oddPrimesList_toFinset hz, ?_⟩
  intro e he
  have h := checkPrimeLeafEntry_props (oddPrimeEntriesList_ok z e he).1
  exact ⟨h.2.1, h.2.2.1⟩
