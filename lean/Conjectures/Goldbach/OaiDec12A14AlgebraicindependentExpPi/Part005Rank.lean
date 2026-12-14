import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part004Columns

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.ME.Rank
section

/-! # Statement of the modular-form zero estimate used in Tate separation

The estimate is at the cusp only and uses the column at frame coordinates (1,0).
For convenience we include the modular inversion law needed in the arc argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Complex Filter
open scoped Real

structure Rank : Prop where
  /-- The Taylor series at the cusp cannot all vanish to high order. -/
  vanishing : ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff,
    (∀ r : ℕ, r < p.tests →
      ↑(p.depth ^ 2 * p.k : ℕ) ≤ analyticOrderAt (fun q => P.testCusp r q 1 0) 0) → P = 0
  /-- Inversion relates the Tate frame to a horizontal frame involving `2πi`. -/
  inversion {k d L : ℕ} (P : ArrayCoeff k d L) (r : ℕ) (z : ℂ) (hz : 0 < z.im) :
    P.testCusp r (exp (2 * π * I * (-1/z))) 1 0 =
      z ^ (12*k) * P.testCusp r (exp (2 * π * I * z)) z (1/(2 * π * I))

end OAI.NumberTheory.Transcendence.Exponential.ME

end
end
end
