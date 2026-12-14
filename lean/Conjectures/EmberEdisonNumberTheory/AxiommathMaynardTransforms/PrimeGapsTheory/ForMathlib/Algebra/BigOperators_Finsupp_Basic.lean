import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ForMathlib.Algebra.BigOperators.Finsupp.Basic (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace Finsupp
variable {α M N : Type*} [Zero M] [CommMonoid N] {a : α} {b : M} {h : α → M → N}

theorem prod_single_index_of_ne (hb : b ≠ 0) : (single a b).prod h = h a b := by
  simp [prod, hb]

end Finsupp

namespace Finsupp
theorem sum_single_index_of_ne {α M N : Type*} [Zero M] [AddCommMonoid N]
    {a : α} {b : M} {h : α → M → N} (hb : b ≠ 0) :
    (single a b).sum h = h a b := by
  simp [sum, hb]
end Finsupp
