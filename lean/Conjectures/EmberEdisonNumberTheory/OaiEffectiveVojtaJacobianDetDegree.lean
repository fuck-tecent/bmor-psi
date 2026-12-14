import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaClearedJacobianDegree
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree.Geometry_Jacobian_IntegerCriterion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree :
    (∀ {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
      (Z : MvPolynomial I R) (N : I → MvPolynomial I R),
      (Matrix.det (Matrix.of (fun i j =>
        Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z))).totalDegree ≤
        Finset.univ.sum (fun i => Z.totalDegree + (N i).totalDegree)) := by
  intro I R _ _ _ Z N
  exact OAI.NumberTheory.Vojta.Geometry.Jacobian.totalDegree_clearedJacobian Z N
