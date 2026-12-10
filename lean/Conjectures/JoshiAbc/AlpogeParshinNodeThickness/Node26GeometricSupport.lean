import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.FiniteSingularPrimes

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

abbrev GeometricField {A : Type} [CommRing A] (P : PrimeSpectrum A) :=
  AlgebraicClosure P.asIdeal.ResidueField

noncomputable def geometricOrigin {A : Type} [CommRing A] (P : PrimeSpectrum A) :
    Spec (.of (GeometricField P)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A _))

theorem geometricOrigin_closed {A : Type} [CommRing A] (P : PrimeSpectrum A) :
    geometricOrigin P (IsLocalRing.closedPoint _) = P := by
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap A (GeometricField P)) (IsLocalRing.maximalIdeal _) = P.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, IsScalarTower.algebraMap_eq A P.asIdeal.ResidueField
    (GeometricField P), ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap P.asIdeal.ResidueField (GeometricField P)).injective]
  exact Ideal.ker_algebraMap_residueField _

/-- Finiteness of the set of all geometric singular points follows from the two support bounds. -/
theorem finite_geometric_singular_support {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A))
    (base : {P : PrimeSpectrum A | ∃ y : X, f y = P ∧ ¬(f.stalkMap y).hom.FormallySmooth}.Finite)
    (fibre : ∀ P : PrimeSpectrum A, {p : Spec (.of (GeometricField P)) ⟶ X |
      p ≫ f = geometricOrigin P ∧ ¬(f.stalkMap (p (IsLocalRing.closedPoint _))).hom.FormallySmooth}.Finite) :
    Finite (Σ P : PrimeSpectrum A, {p : Spec (.of (GeometricField P)) ⟶ X //
      p ≫ f = geometricOrigin P ∧ ¬(f.stalkMap (p (IsLocalRing.closedPoint _))).hom.FormallySmooth}) := by
  let S := {P : PrimeSpectrum A | ∃ y : X, f y = P ∧ ¬(f.stalkMap y).hom.FormallySmooth}
  let F (P : PrimeSpectrum A) := {p : Spec (.of (GeometricField P)) ⟶ X //
    p ≫ f = geometricOrigin P ∧ ¬(f.stalkMap (p (IsLocalRing.closedPoint _))).hom.FormallySmooth}
  let : Finite S := base
  let (P : S) : Finite (F P.val) := fibre P.val
  have supports (P : PrimeSpectrum A) (p : F P) : P ∈ S := by
    refine ⟨p.val (IsLocalRing.closedPoint _), ?_, p.property.2⟩
    have h := congrArg (fun g : Spec (.of (GeometricField P)) ⟶ Spec (.of A) =>
      g (IsLocalRing.closedPoint _)) p.property.1
    exact h.trans (geometricOrigin_closed P)
  let lift : (Σ P, F P) → (Σ P : S, F P.val) := fun ⟨P, p⟩ => ⟨⟨P, supports P p⟩, p⟩
  let forget : (Σ P : S, F P.val) → (Σ P, F P) := fun ⟨P, p⟩ => ⟨P.val, p⟩
  exact Finite.of_injective lift (Function.LeftInverse.injective (g := forget) (fun _ => rfl))

end ParshinThickness
