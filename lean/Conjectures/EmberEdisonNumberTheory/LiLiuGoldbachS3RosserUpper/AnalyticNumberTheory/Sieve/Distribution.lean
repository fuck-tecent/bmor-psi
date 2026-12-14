import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.Distribution (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

theorem prime_dvd_complement_iff_modEq {N p d : ℕ} (hp_lt : p < N) :
    d ∣ N - p ↔ p ≡ N [MOD d] := by
  exact (Nat.modEq_iff_dvd' (le_of_lt hp_lt)).symm

end AnalyticNumberTheory.Sieve
