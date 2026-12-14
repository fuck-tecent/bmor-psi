import Conjectures.Goldbach.Zsqrt2ChenTypeV3.ChangeBasis
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part094

/-
Sources and notices for the bundled formalization.

Adapted from AntQgold5HinzObstructionFreeChen by aesisverystrong
(614d6d9b1). The present proof works in the order of discriminant eight.
We use the factor √2 of the target to remove the ramified prime from
the sieve support and transfer the result along the integral change of basis.
The following notices are retained from the previous formalization.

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
-/

theorem Conjectures.Goldbach.Zsqrt2ChenTypeV3 : (by
  classical
  exact
    ∃ N : ℕ, ∀ z : Zsqrtd 2, (0 < z.re ∧ 0 < z.norm) → N ≤ z.norm →
      (∃ w : Zsqrtd 2, z = ⟨0, 1⟩ * w) →
      ∃ p q : Zsqrtd 2, Prime p ∧
        (IsUnit q ∨ Prime q ∨ ∃ a b : Zsqrtd 2, Prime a ∧ Prime b ∧ q = a * b) ∧
        z = p + q) := by
  exact RootTwoDot.chen_of_quadratic
    RootTwoDot.HinzWeightedFinalBridge.hinz_frozen_verified
