import Mathlib.Data.Nat.Choose.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ForMathlib.Data.Nat.Choose.Basic (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace Nat

@[simp] lemma multichoose_eq_zero_iff {r n : ℕ} : r.multichoose n = 0 ↔ r = 0 ∧ n ≠ 0 := by
  rw [multichoose_eq, choose_eq_zero_iff]
  grind

end Nat
