import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D3

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section

lemma field_smooth (L K : Type) [Field L] [Field K] [Algebra L K] [CharZero L] :
    Algebra.FormallySmooth L K := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis L K
  let v : s → K := (↑)
  let A := Algebra.adjoin L (Set.range v)
  let B := IntermediateField.adjoin L (Set.range v)
  have hAB : A ≤ B.toSubalgebra := Algebra.adjoin_le
    fun _ h => IntermediateField.subset_adjoin _ _ h
  have ha : Algebra.IsAlgebraic A K := hs.isAlgebraic
  have hb : Algebra.IsAlgebraic B K := ⟨fun x =>
    IsAlgebraic.tower_top_of_subalgebra_le hAB (ha.isAlgebraic x)⟩
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open Polynomial in
lemma function_smooth {k K : Type} [Field k] [Field K] [CharZero k] [Algebra k K]
    (z : K) (hz : Transcendental k z) :
    let _ := (Polynomial.aeval (R := k) z).toRingHom.toAlgebra
    Algebra.FormallySmooth k[X] K := by
  let f := (Polynomial.aeval (R := k) z).toRingHom
  let _ := f.toAlgebra
  have hi : Function.Injective f := transcendental_iff_injective.mp hz
  let L := FractionRing k[X]
  let _ : Algebra L K := (IsFractionRing.lift (K := L) hi).toAlgebra
  have _ : IsScalarTower k[X] L K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have _ : Algebra.FormallySmooth k[X] L := .of_isLocalization (nonZeroDivisors _)
  have _ := field_smooth L K
  exact .comp k[X] L K

lemma fst_nil (R : CommRingCat.{0}) : IsNilpotent (RingHom.ker (fst R).hom) := by
  refine ⟨2,?_⟩
  apply (pow_two (RingHom.ker (fst R).hom)).trans
  change RingHom.ker (fst R).hom * RingHom.ker (fst R).hom = ⊥
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have hr : (x : TrivSqZeroExt R R).fst = 0 := RingHom.mem_ker.mp hx
  have hs : (y : TrivSqZeroExt R R).fst = 0 := RingHom.mem_ker.mp hy
  change x * y = 0
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,hr,zero_mul,TrivSqZeroExt.fst_zero]
  · change (x : TrivSqZeroExt R R).fst * (y : TrivSqZeroExt R R).snd +
        (x : TrivSqZeroExt R R).snd * (y : TrivSqZeroExt R R).fst = 0
    rw [hr,hs,mul_zero,zero_mul,add_zero]

open Polynomial in
set_option maxHeartbeats 1800000 in
lemma vary {k K : Type} [Field k] [Field K] [CharZero k]
    (u : CommRingCat.of k ⟶ CommRingCat.of K) (z : K)
    (hz : let _ := u.hom.toAlgebra; Transcendental k z) :
    ∃ a : Axis u, (a.τ z : TrivSqZeroExt K K).snd = 1 := by
  let _ := u.hom.toAlgebra
  let R := CommRingCat.of K
  let Z : TrivSqZeroExt K K := (z,1)
  let p := (Polynomial.aeval (R := k) z).toRingHom
  let q : k[X] →+* TrivSqZeroExt K K := Polynomial.eval₂RingHom (du u).hom Z
  have hx : (fst R).hom.comp q = p := by
    apply Polynomial.ringHom_ext
    · intro c
      change (fst R) (Polynomial.eval₂ (du u).hom Z (C c)) = Polynomial.aeval z (C c)
      rw [Polynomial.eval₂_C,Polynomial.aeval_C]
      rfl
    · change (fst R) (Polynomial.eval₂ (du u).hom Z X) = Polynomial.aeval z X
      rw [Polynomial.eval₂_X,Polynomial.aeval_X]
      rfl
  let _ := p.toAlgebra
  let _ := q.toAlgebra
  have _ : Algebra.FormallySmooth k[X] K := function_smooth z hz
  let m : TrivSqZeroExt K K →ₐ[k[X]] K :=
    ⟨(fst R).hom,fun x => DFunLike.congr_fun hx x⟩
  have hs : Function.Surjective m := fun b => ⟨inc R b,rfl⟩
  have hn : IsNilpotent (RingHom.ker m.toRingHom) := fst_nil R
  let r := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k[X] K) m hs hn
  have hr (x : k[X]) : r (Polynomial.aeval z x) = Polynomial.eval₂ (du u).hom Z x :=
    r.commutes x
  have hb : u ≫ CommRingCat.ofHom r = du u := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    have h := hr (C c)
    rw [Polynomial.aeval_C,Polynomial.eval₂_C] at h
    exact h
  have hp : CommRingCat.ofHom r ≫ fst R = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext fun x =>
      Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k[X] K) m hs hn x)
  refine ⟨⟨CommRingCat.ofHom r,hb,hp⟩,?_⟩
  have h := hr X
  rw [Polynomial.aeval_X,Polynomial.eval₂_X] at h
  exact congrArg TrivSqZeroExt.snd h

end
end MGPAuxMerelDifferential
