import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.Conductor

namespace MGPAuxMerelAffine

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

lemma normal_basic (k : Type) [Field k] [CharZero k] (A : CommRingCat.{0})
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (B : CommRingCat.{0}) (_ : IsDomain B) (_ : IsIntegrallyClosed B)
      (f : Spec B ⟶ Spec A), IsOpenImmersion f := by
  obtain ⟨s,hs⟩ := conductor A k
  let L := FractionRing A
  let M : Submonoid A := Submonoid.powers (s : A)
  have hM : M ≤ A⁰ := Submonoid.powers_le.mpr s.property
  let B := Localization.subalgebra.ofField L M hM
  have hb : IsIntegrallyClosed B := by
    apply (isIntegrallyClosed_iff L).mpr
    intro x hx
    obtain ⟨u,hu⟩ := hx.exists_multiple_integral_of_isLocalization M x
    obtain ⟨a,ha⟩ := hs _ hu
    have hsu : (s : A) * (u : A) ∈ M := M.mul_mem
      (Submonoid.mem_powers (s : A)) u.property
    have hnx : algebraMap A L ((s : A) * (u : A)) ≠ 0 :=
      (IsLocalization.map_units L (⟨_,hM hsu⟩ : A⁰)).ne_zero
    have hm : x ∈ B := by
      refine ⟨a,(s : A) * (u : A),hsu,?_⟩
      rw [← div_eq_mul_inv,eq_div_iff hnx,ha]
      rw [Submonoid.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul]
      ring
    exact ⟨⟨x,hm⟩,rfl⟩
  refine ⟨CommRingCat.of B, inferInstance, hb, Spec.map (CommRingCat.ofHom
    (algebraMap A B)), ?_⟩
  exact IsOpenImmersion.of_isLocalization (s : A)

lemma normal_chart {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [IsIntegral X] :
    ∃ (B : CommRingCat.{0}) (_ : IsDomain B) (_ : IsIntegrallyClosed B)
      (f : Spec B ⟶ X), IsOpenImmersion f := by
  let x : X := Classical.arbitrary X
  let U := X.affineOpenCover
  let A := U.X (U.idx x)
  let j : Spec A ⟶ X := U.f (U.idx x)
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  obtain ⟨y,_⟩ := (show x ∈ Set.range j from U.covers x)
  have _ : Nonempty (Spec A) := ⟨y⟩
  have _ : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  obtain ⟨a,ha⟩ := Spec.map_surjective (j ≫ p)
  have hf : LocallyOfFiniteType (Spec.map a) := by rw [ha]; infer_instance
  have hfa : RingHom.FiniteType a.hom := HasRingHomProperty.Spec_iff.mp hf
  let _ : Algebra k A := a.hom.toAlgebra
  have _ : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp hfa
  obtain ⟨B,d,n,f,hf'⟩ := normal_basic k A
  exact ⟨B,d,n,f ≫ j,inferInstance⟩

end MGPAuxMerelAffine
