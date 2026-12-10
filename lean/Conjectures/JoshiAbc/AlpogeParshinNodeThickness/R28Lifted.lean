import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28Coordinates
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R28Derivative
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27AffineReduction
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27NodeCriterion

open AlgebraicGeometry CategoryTheory Algebra KaehlerDifferential MvPolynomial

namespace ParshinThickness
open Surface
variable {A E S T k : Type} [CommRing A] [CommRing E] [CommRing S] [CommRing T] [Field k]
variable [Algebra A E] [Algebra A S] [Algebra A T] [Algebra E T] [IsScalarTower A E T]
variable [Algebra A k] [Algebra E k] [IsAlgClosed k]

theorem liftedNode_of_shifted_square [Algebra.Etale A E]
    (g : S →ₐ[A] T) (hg : g.Etale) (v : Fin 2 → T) (hv : (aeval (R := E) v).Etale)
    (F : S) (h : E) (φ : T →ₐ[E] k)
    (hsq : g F - algebraMap E T h ∈ (Ideal.span ({v 0,v 1} : Set T))^2)
    (hun : FormallyUnramified E (T ⧸ criticalIdeal (coordinateDerivation v hv 0)
        (coordinateDerivation v hv 1) (g F)))
    (hz : ∀ j, φ (v j)=0) (q : PrimeSpectrum (S ⧸ Ideal.span {F}))
    (hq : ∀ s : S, Ideal.Quotient.mk _ s ∈ q.asIdeal ↔ φ (g s)=0) :
    LiftedNode (R := A) (Spec.map (CommRingCat.ofHom (algebraMap A (S ⧸ Ideal.span {F})))) q := by
  let φv := aeval (R := E) v
  let := φv.toRingHom.toAlgebra
  let : IsScalarTower E (MvPolynomial (Fin 2) E) T := .of_algebraMap_eq' φv.comp_algebraMap.symm
  let : Algebra.Etale (MvPolynomial (Fin 2) E) T := hv
  let : Algebra.Smooth E T := Algebra.Smooth.comp E (MvPolynomial (Fin 2) E) T
  let D := Plane.etaleCoordinateBasis (R := E) (ι := Fin 2) T
  have hD (j : Fin 2) : KaehlerDifferential.D E T (v j) = D j := by
    rw [Plane.etaleCoordinateBasis_apply]
    change KaehlerDifferential.D E T _ = KaehlerDifferential.D E T (φv (X j))
    simp [φv]
  let I : Ideal S := Ideal.span {F}
  let J : Ideal T := Ideal.span {g F}
  have hm : I.map g.toRingHom = J := by simp [I,J,Ideal.map_span]
  have hF : φ (g F)=0 := (hq F).mp (by simp)
  have hker : J ≤ RingHom.ker φ.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hF)
  let qφ := Ideal.Quotient.lift J φ.toRingHom (fun _ hx => hker hx)
  let z : PrimeSpectrum (T ⧸ J) := ⟨RingHom.ker qφ, RingHom.ker_isPrime qφ⟩
  have hφ (x : T) : Ideal.Quotient.mk J x ∈ z.asIdeal ↔ φ x = 0 := Iff.rfl
  have d := coordinateDerivation_apply v hv
  have hn := node_of_unramified_critical_square φ D
    (coordinateDerivation v hv 0) (coordinateDerivation v hv 1) (g F) (v 0) (v 1) h hsq
    (hD 0) (hD 1) (by simp) (by simp)
    (by simp) (by simp) (hz 0) (hz 1) z hφ
  let f := onQuotients g.toRingHom I J hm
  have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr hg
  refine ⟨E, inferInstance, inferInstance, inferInstance, Spec (.of (T ⧸ J)),
    Spec.map (CommRingCat.ofHom f), Spec.map (CommRingCat.ofHom (algebraMap E (T ⧸ J))),
    z,-h,etale_spec_quotient .., ?_, ?_, hn⟩
  · apply PrimeSpectrum.ext
    ext r
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (hq s).symm
  · rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact congrArg (Ideal.Quotient.mk J) ((g.commutes a).trans (IsScalarTower.algebraMap_apply A E T a))

end ParshinThickness
