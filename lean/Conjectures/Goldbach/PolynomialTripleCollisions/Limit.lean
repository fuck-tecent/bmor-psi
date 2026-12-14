import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoArithmetic
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoCharts
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoInteger
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoLocal
import Conjectures.Goldbach.PolynomialTripleCollisions.Grid
import Conjectures.Goldbach.PolynomialTripleCollisions.Surface

-- BLToCurve
section
namespace BLToCurve
open BLRowsStable BLLarge BLRowField BLRowCert FrozenDisjointTargets Polynomial
open OAI.NumberTheory.Vojta.Geometry

def Curves : Prop :=
  ∀ (F H J : Type) [Field F] [Field H] [CharZero F] [CharZero H]
    [Algebra ℚ F] [Algebra ℚ H] [Algebra F H] [IsScalarTower ℚ F H]
    [Algebra.EssFiniteType F H] [Fintype J] [DecidableEq J],
    ∀ (x : Fin 3 → H) (j : J → Fin 3) (hz : IsTranscendenceBasis F (x ∘ j)),
    Fintype.card J = 1 → ∀ P : ℚ[X], 3 ≤ P.natDegree →
    AlgebraicIndependent ℚ x → ∀ n : F, Transcendental ℚ n →
    BLJacSurface.level P (x 0) (x 1) (x 2) = algebraMap F H n →
    Available x j hz

theorem viaRows (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (curve : Curves) : Six := by
  classical
  apply BLPower.viaRows
  intro P hp d _ l M n S h
  obtain ⟨A⟩ := prepare h (by omega)
  obtain ⟨x,hx,hz,hc⟩ := BLGridEnd.witness ar iso A
  let z := coord A.F₀ x
  let j := (Subtype.val : ↥A.s → Fin 3)
  let Q := P.map (algebraMap ℤ ℚ)
  have hd : 3 ≤ Q.natDegree := by
    unfold Q
    rwa [natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective]
  have hi : AlgebraicIndependent ℚ z :=
    AlgebraicIndependent.of_comp ((H A.F₀ x).val.restrictScalars ℚ) (A.indep _ hx)
  let m : A.F₀ := ⟨level l n, A.n_mem_F₀⟩
  have hn : Transcendental ℚ m := by
    intro hm
    exact A.n_trans (hm.algHom A.F₀.val)
  have he : BLJacSurface.level Q (z 0) (z 1) (z 2) = algebraMap A.F₀ (H A.F₀ x) m := by
    apply (H A.F₀ x).val.injective
    simp only [BLJacSurface.level, Q, map_sub, map_add, aeval_map_algebraMap]
    have hmap (i) : (H A.F₀ x).val (aeval (z i) P) = aeval (x i) P :=
      (aeval_algHom_apply ((H A.F₀ x).val.restrictScalars ℤ) (z i) P).symm
    exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) (hmap 0) (hmap 1)) (hmap 2)).trans (A.eqn _ hx)
  apply hc
  have hcard : Fintype.card ↥A.s = A.s.card := Fintype.card_coe _
  rcases A.card with h₁ | h₂
  · let : Algebra.EssFiniteType A.F₀ (H A.F₀ x) :=
      IntermediateField.essFiniteType_iff.mpr
        (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
    exact curve A.F₀ (H A.F₀ x) ↥A.s z j hz (hcard.trans h₁) Q hd hi m hn he
  · exact BLTwo.available hz (hcard.trans h₂) Q hd (fun i => hi.transcendental i) m hn he

end BLToCurve
end

-- BLUpstream
section
namespace BLUpstream
open OAI.NumberTheory.Vojta.Geometry

theorem ar : ArithmeticLimitTheorem :=
  arithLimitTheorem (Boundary.rational Jacobian.integerJacobianBound)

theorem iso : DlogIsometry := dlogIsometry

end BLUpstream
end

-- BLOnlyCurve
section
namespace BLOnlyCurve
open FrozenDisjointTargets

theorem viaRows (hc : BLToCurve.Curves) : Six :=
  BLToCurve.viaRows BLUpstream.ar BLUpstream.iso hc

end BLOnlyCurve
end
