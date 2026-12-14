import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaClearedJacobianDegree.Jacobian_ClearedDegree

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaClearedJacobianDegree :
    (∀ {ι R : Type} [CommRing R] (Z N : MvPolynomial ι R) (j : ι),
      (Z * MvPolynomial.pderiv j N - N * MvPolynomial.pderiv j Z).totalDegree ≤
        Z.totalDegree + N.totalDegree) := by
  intro ι R _ Z N j
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.degree_clearedEntry Z N j
