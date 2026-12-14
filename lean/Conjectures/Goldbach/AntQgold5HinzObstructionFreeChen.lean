import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part083
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part069
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part081
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part082
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part073
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part085
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part087
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part088
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part091
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part094

/-
Sources and notices for the bundled formalization.

The quadratic weighted sieve follows J. G. Hinz, Acta Arith. 58 (1991),
335–361, DOI 10.4064/aa-58-4-335-361; M. D. Coleman, Acta Arith. 65 (1993),
53–83, DOI 10.4064/aa-65-1-53-83; and H. Iwaniec, Acta Arith. 36 (1980),
171–202, DOI 10.4064/aa-36-2-171-202.

The additive large sieve adapts GaussianLargeSieve from
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/95a6ef5d87b420703b407e3c310f3bd72eee5d81
to the golden quadratic order.
The Dedekind zeta auxiliaries are adapted from
https://github.com/LeanPool/lean-pool/tree/68aa6ee63d20ad76bcc15f595adfc72949991f06
with adaptations for the pinned toolchain and Mathlib and the submission file layout.
Copyright (c) 2026 The FLT Project. All rights reserved.
Copyright (c) 2026 Imperial College London. All rights reserved.
The adapted upstream sources are licensed under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0
The companion research archive includes the full license texts and original notices.
-/

theorem Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen : (by
  classical
  exact ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 1,
    0 < 2 * z.re + z.im → 0 < QuadraticAlgebra.norm z →
    (N : ℤ) ≤ QuadraticAlgebra.norm z →
    ∃ p q : QuadraticAlgebra ℤ 1 1,
      Prime p ∧ 0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p ∧
      0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q ∧
      (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 1,
        Prime a ∧ Prime b ∧
        0 < 2 * a.re + a.im ∧ 0 < QuadraticAlgebra.norm a ∧
        0 < 2 * b.re + b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
      p + q = z) := by
  exact GoldbachDot.HinzWeightedFinalBridge.hinz_frozen_verified
