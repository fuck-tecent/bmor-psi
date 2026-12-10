import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28ModelAffine

open AlgebraicGeometry CategoryTheory Algebra MvPolynomial

namespace ParshinThickness.R28
open ParshinThickness.Surface

theorem liftedNode_postcomp {A : Type} [CommRing A] {X W : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} {g : W ⟶ Spec (.of A)} (j : W ⟶ X) [AlgebraicGeometry.Etale j]
    (he : j ≫ f = g) (w : W) (h : LiftedNode g w) : LiftedNode f (j w) := by
  obtain ⟨E,rE,aE,eE,Y,u,g',z,b,hu,hp,hc,hn⟩ := h
  let : CommRing E := rE
  let : Algebra A E := aE
  let : Algebra.Etale A E := eE
  let : AlgebraicGeometry.Etale u := hu
  refine ⟨E,rE,aE,eE,Y,u ≫ j,g',z,b,inferInstance,congrArg j hp,?_,hn⟩
  rw [Category.assoc,he,hc]

theorem lift_from_selected_hypersurface {A B k : Type} [CommRing A] [CommRing B] [Field k]
    [Algebra A B] [Algebra A k] {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (q : B →ₐ[A] k) (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))
    (eval : (LocalSurface P i a j ⧸ Ideal.span {localEquation P i a j}) →ₐ[A] k)
    (agree : ∀ b : B, eval ((hypersurfaceEquiv P i a j).symm (algebraMap B _ b)) = q b)
    (hn : LiftedNode (Spec.map (CommRingCat.ofHom (algebraMap A _))) (geomPrime eval)) :
    LiftedNode (Spec.map (CommRingCat.ofHom (algebraMap A B))) (geomPrime q) := by
  let L := LocalCurve P i a j
  let C := LocalSurface P i a j ⧸ Ideal.span {localEquation P i a j}
  let eqv := hypersurfaceEquiv P i a j
  let θ : B →ₐ[A] C := eqv.symm.toAlgHom.comp (IsScalarTower.toAlgHom A B L)
  have he : (algebraMap B L).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (toCurve P i (minor P i a j)))
  have hθ : θ.Etale := RingHom.Etale.stableUnderComposition _ _ he
    (RingHom.Etale.of_bijective eqv.symm.bijective)
  have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom θ.toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr hθ
  have point : PrimeSpectrum.comap θ.toRingHom (geomPrime eval) = geomPrime q := by
    apply PrimeSpectrum.ext
    ext b
    change eval (eqv.symm (algebraMap B L b)) = 0 ↔ q b = 0
    rw [agree]
  have commute : Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext θ.comp_algebraMap
  rw [← point]
  exact liftedNode_postcomp (Spec.map (CommRingCat.ofHom θ.toRingHom)) commute (geomPrime eval) hn

end ParshinThickness.R28
