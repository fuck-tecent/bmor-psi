import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiIdealPullbackOpenSquare.Cohomology.CurveEuler
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure.Cohomology.SerreVanishing
import Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure.Cohomology.CechH1Transfer

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Cohomology/SerreVanishing.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiAmpleClosure : (∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
  [AlgebraicGeometry.IsAffineHom
    (CategoryTheory.Limits.pullback.diagonal (CategoryTheory.Limits.terminal.from X))]
  (l : ℕ), 0 < l → ∀ (U : Fin l → X.Opens),
  (∀ i, AlgebraicGeometry.IsAffineOpen (U i)) → (⨆ i, U i) = ⊤ →
  ∀ (M : X.Modules) [M.IsQuasicoherent], ∀ (q : ℕ), l ≤ q →
  ∀ x : OAI.PiExponentSeshadri.Geometry.cohomology M q, x = 0) := by
  intro X _ _ l hl U hU hcover M _ q hq x
  exact OAI.PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover M q hq x
