import Mathlib.Algebra.Notation.Support

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source PrimeNumberTheoremAnd.Mathlib.Algebra.Notation.Support (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
