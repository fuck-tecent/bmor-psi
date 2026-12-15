import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2SliceLower.Sieve.Regime2SlabBridge.Decomposition
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstDefs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k3/BuchstabSwitching/Sieve/Regime2SlabBridge/SlabCertInstPrimeTable.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable :
    (∃ ps : List ℕ, ps.Pairwise (· < ·) ∧
  (∀ p : ℕ, p ∈ ps ↔ p < 27000 ∧ p.Prime) ∧
  ∀ z : ℕ, z ≤ 27000 → BuchstabSwitching.fullOddPrimesBelow z =
    (ps.filter (fun p => 3 ≤ p ∧ p < z)).toFinset) := by
  refine ⟨BuchstabSwitching.SieveInst.primesLt27000,
    BuchstabSwitching.SieveInst.primesLt27000_pairwise_lt, ?_, ?_⟩
  · intro p
    exact BuchstabSwitching.SieveInst.mem_primesLt27000_iff
  · intro z hz
    exact BuchstabSwitching.SieveInst.oddPrimesBelow_eq_filter hz
