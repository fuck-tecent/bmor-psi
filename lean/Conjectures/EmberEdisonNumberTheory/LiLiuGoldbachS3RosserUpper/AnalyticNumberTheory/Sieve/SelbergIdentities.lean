import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.SelbergIdentities (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real

theorem selbergTerm_prime {S : BoundingSieve} {p : ℕ} (hp : p.Prime) :
    S.selbergTerms p = S.nu p * (1 - S.nu p)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply, Nat.Prime.primeFactors hp]
  simp

end AnalyticNumberTheory.Sieve
