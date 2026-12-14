import Mathlib.Data.Finsupp.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.ForMathlib.Data.Finsupp.Basic (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace Finsupp
variable {α M : Type*} [Zero M] {f : α →₀ M}

@[simp] theorem nonempty_frange_iff : f.frange.Nonempty ↔ f ≠ 0 := by
  simp [Finset.Nonempty, Finsupp.ext_iff]

end Finsupp
