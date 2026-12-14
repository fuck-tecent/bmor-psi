import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaForwardGaussianElimination.Jacobian_GaussianElimination

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaForwardGaussianElimination :
    (∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
      (P : ℕ → Matrix ι ι K → Prop) (A : Matrix ι ι K),
      (∀ {n B}, P n B → B.det ≠ 0) →
      (∀ {n B i j x}, P n B → i ≠ j → x = 1 ∨ x = -B i j →
        P (n + 1) (Matrix.transvection i j x * B)) →
      (∀ {n B i}, P n B → B i i ≠ 0 →
        P (n + 1) (Matrix.diagonal (fun j => if j = i then (B i i)⁻¹ else 1) * B)) →
      P 0 A → ∃ n ≤ Fintype.card ι * (2 + Fintype.card ι), P n 1) := by
  intro ι K _ _ _ P A hregular hadd hscale hA
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ForwardGauss.reach ⟨hregular, hadd, hscale⟩ hA
