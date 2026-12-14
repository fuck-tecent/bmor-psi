import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
MumfordTate/M/RHMatrix.lean#L53.
Changes for v4.36.0: use the matrix operator norm and introduce the parameters locally.
-/

open scoped Matrix.Norms.Operator

theorem Conjectures.Goldbach.OaiDec12D05DerivGlInv : (by
  classical
  exact
    ∀ {n : Type} [Fintype n] [DecidableEq n], ∀ (A : ℂ → Matrix.GeneralLinearGroup n ℂ) {D : Matrix n n ℂ} {a : ℂ}
        (h : HasDerivAt (fun z => (A z).val) D a), HasDerivAt (fun z => (A z)⁻¹.val) (-((A a)⁻¹.val * D * (A a)⁻¹.val)) a) := by
  intro n _ _ A D a h
  have h' := (hasFDerivAt_ringInverse (A a)).comp_hasDerivAt a h
  simp only [Function.comp_def, Ring.inverse_unit] at h'
  exact h'
