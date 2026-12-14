import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.Descent
import Conjectures.Goldbach.PolynomialTripleCollisions.HighGenus
import Conjectures.Goldbach.PolynomialTripleCollisions.Limit
import Conjectures.Goldbach.PolynomialTripleCollisions.LowGenus

/-
SPDX-License-Identifier: Apache-2.0
Sources and scope of changes

OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
The arithmetic limit, logarithmic isometry, integer Jacobian and determinant
estimates are adapted to version 4.36.0 and grouped under the task path.
The curve modules generalize the constant field to algebraically closed
fields of characteristic zero. The files identify the original sources.
The accompanying LICENSE contains the Apache 2.0 terms.

Additional sources credited by the OpenAI authors
The proof in PriceView.Pure adapts Tensor.Layout.Restrictions. The tensor
modules also draw on the SpectralBooks arguments for planar maps.
In PriceBase, BlockRestrictions adapts Tensor.Layout.Restrictions.res_sum_shared
and Tensor.Flat.Profile.Block.extract to coefficient subrings. The score in
PriceEnvelope uses the absolute value from Transcendence.Arith.Place.Defs.
In GeoCharts, the chain rule adapts derivation_aeval from
OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean.
In GeoLocal, ker_relative adapts Transcendence.Fields.ker_dProj.
In TensorPrice, Dual.Symmetric draws on
OAI/LinearAlgebra/SpectralBooks/PowerSpanDimension.lean.
The tensor arguments draw on Exponential approximate stabilizer rank and
Pauli tests for product states, Robust Euclidean tensor costs and coefficient
lower bounds for arithmetic circuits, including the numbers in GrammarSpec,
and Euclidean geometry in the asymptotic spectrum of tensors.

Goldbach proofs, revision 48b981705abed30f2307a678669b732b45fab49d
The MixedLevel file credits the polynomial difference, growth and support
lemmas and proves the divisor estimate directly.

M. Davidson and T. D. Wooley, diagonal systems, Theorems 1.4 and 1.5
https://hexagonmath.org/pdf/2612.01303v1
Their estimates already include arbitrary supports for single powers
under weak Bombieri-Lang. See also their work on Hypothesis K star for
the method of exceptional sets, especially the proof of Theorem 4.3.
https://hexagonmath.org/pdf/2612.01182v1

Here the equation involves a single general polynomial. The proof uses a
mixed level, independent congruent rows and estimates for differential
forms. It constructs the exceptional set by a direct arithmetic argument.
The principal tool was GPT-6 in Codex.
-/

-- BLComplete
section
namespace BLComplete
open Polynomial BLFour BLRowCert FrozenDisjointTargets

theorem closed {K L J : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    [IsAlgClosed K] [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsCurve K L] [Fintype J] [DecidableEq J]
    (x : Fin 3 → L) (j : J → Fin 3) (hz : IsTranscendenceBasis K (x ∘ j))
    (hc : Fintype.card J = 1) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (hi : AlgebraicIndependent ℚ x) (n : K) (hn : Transcendental ℚ n)
    (he : BLJacSurface.level P (x 0) (x 1) (x 2) = algebraMap K L n) :
    Available x j hz := by
  rcases (show genus K L = 0 ∨ genus K L = 1 ∨ 2 ≤ genus K L by omega) with hg | hg | hg
  · exact BLZero.available hz hc P hd hi n hn he hg
  · exact BLGenusOne.available x j hz hc hg
  · exact BLHighGenus.available x j hz hc hg

section
variable {F H K L J : Type} [Field F] [Field H] [Field K] [Field L]
    [CharZero F] [CharZero H] [CharZero K] [CharZero L]
    [Algebra ℚ F] [Algebra ℚ H] [Algebra ℚ K] [Algebra ℚ L]
    [Algebra F H] [Algebra F K] [Algebra F L] [Algebra H L] [Algebra K L]
    [IsScalarTower F H L] [IsScalarTower F K L] [IsScalarTower ℚ H L]
    [IsScalarTower ℚ F K] [IsScalarTower ℚ K L]
    [Fintype J] [DecidableEq J]

omit [CharZero F] [CharZero K] [Algebra ℚ F] [Algebra ℚ K] [IsScalarTower ℚ F K] [IsScalarTower ℚ K L] in
theorem transport (x : Fin 3 → H) (n : F) (P : ℚ[X])
    (he : BLJacSurface.level P (x 0) (x 1) (x 2) = algebraMap F H n) :
    BLJacSurface.level P (algebraMap H L (x 0)) (algebraMap H L (x 1))
      (algebraMap H L (x 2)) = algebraMap K L (algebraMap F K n) := by
  let e := IsScalarTower.toAlgHom ℚ H L
  have h (i : Fin 3) : aeval (algebraMap H L (x i)) P = e (aeval (x i) P) :=
    aeval_algHom_apply e (x i) P
  unfold BLJacSurface.level at he ⊢
  rw [h, h, h, ← map_add, ← map_sub, he, ← IsScalarTower.algebraMap_apply F K L,
    IsScalarTower.algebraMap_apply F H L]
  rfl

theorem overFields [Algebra.IsAlgebraic F K] [IsAlgClosed K] [IsGalois H L] [IsCurve K L]
    (x : Fin 3 → H) (j : J → Fin 3) (hz : IsTranscendenceBasis F (x ∘ j))
    (hc : Fintype.card J = 1) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (hi : AlgebraicIndependent ℚ x) (n : F) (hn : Transcendental ℚ n)
    (he : BLJacSurface.level P (x 0) (x 1) (x 2) = algebraMap F H n)
    (hgen : IntermediateField.adjoin H {a : L | IsAlgebraic F a} = ⊤)
    (hbasis : IsTranscendenceBasis K (algebraMap H L ∘ (x ∘ j))) :
    Available x j hz := by
  refine BLDescend.available (K := K) (L := L) (x := x) (j := j) hc hz hbasis hgen ?_
  let e := IsScalarTower.toAlgHom ℚ H L
  have hi' : AlgebraicIndependent ℚ (algebraMap H L ∘ x) := hi.map' (f := e) e.injective
  have hn' : Transcendental ℚ (algebraMap F K n) :=
    (transcendental_algebraMap_iff (R := ℚ) (algebraMap F K).injective).mpr hn
  exact closed (K := K) (L := L) (algebraMap H L ∘ x) j hbasis hc P hd hi'
    (algebraMap F K n) hn' (transport (K := K) (L := L) x n P he)

end

theorem curves : BLToCurve.Curves := by
  intro F H J _ _ _ _ _ _ _ _ _ _ _ x j hz hc P hd hi n hn he
  obtain ⟨K,L,_,_,_,_,_,_,_,_,_,_,halg,_,_,hgen,hcurve,hbasis⟩ :=
    BLConstExtend.obtain_fields hc hz
  let : Algebra ℚ K := inferInstance
  let : Algebra ℚ L := inferInstance
  let : IsScalarTower ℚ H L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℚ F K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.IsAlgebraic F K := halg.2
  exact overFields (K := K) (L := L) x j hz hc P hd hi n hn he hgen hbasis

theorem six : Six := BLOnlyCurve.viaRows curves

end BLComplete
end

theorem Conjectures.Goldbach.PolynomialTripleCollisions : (by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let weight := fun x : Fin 3 → (↥A) => ∑ j : Fin 3, P.eval ((x j : ℕ) : ℤ)
    (((Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A)))).filter (fun z => weight z.1 = weight z.2)).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^3) := BLComplete.six
