import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26GeometricSupport
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Necessary

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

/-- For counting pairs consisting of a geometric point and its thickness,
the only extra input beyond finiteness of the singular support is uniqueness. -/
theorem finite_thick_points_of_unique {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A))
    (allFinite : Finite (Σ P : PrimeSpectrum A, {p : Spec (.of (GeometricField P)) ⟶ X //
      p ≫ f = geometricOrigin P ∧ ¬(f.stalkMap (p (IsLocalRing.closedPoint _))).hom.FormallySmooth}))
    (unique : ∀ (y : X) (m n : ℕ), Thick f (f y).asIdeal y m →
      Thick f (f y).asIdeal y n → m = n) :
    Finite (Σ P : PrimeSpectrum A, {q : (Spec (.of (GeometricField P)) ⟶ X) × ℕ //
      q.1 ≫ f = geometricOrigin P ∧ Thick f P.asIdeal (q.1 (IsLocalRing.closedPoint _)) q.2}) := by
  classical
  let D (P : PrimeSpectrum A) := {q : (Spec (.of (GeometricField P)) ⟶ X) × ℕ //
    q.1 ≫ f = geometricOrigin P ∧ Thick f P.asIdeal (q.1 (IsLocalRing.closedPoint _)) q.2}
  let S (P : PrimeSpectrum A) := {p : Spec (.of (GeometricField P)) ⟶ X //
    p ≫ f = geometricOrigin P ∧ ¬(f.stalkMap (p (IsLocalRing.closedPoint _))).hom.FormallySmooth}
  let drop (P : PrimeSpectrum A) (q : D P) : S P :=
    ⟨q.val.1, q.property.1, (necessary_of_thick q.property.2).1⟩
  have hinj (P : PrimeSpectrum A) : Function.Injective (drop P) := by
    rintro ⟨⟨p,m⟩, hp, hm⟩ ⟨⟨r,n⟩, hr, hn⟩ he
    have e : p = r := congrArg Subtype.val he
    subst r
    have base : f (p (IsLocalRing.closedPoint _)) = P := by
      have h := congrArg (fun g : Spec (.of (GeometricField P)) ⟶ Spec (.of A) =>
        g (IsLocalRing.closedPoint _)) hp
      exact h.trans (geometricOrigin_closed P)
    have emn := unique (p (IsLocalRing.closedPoint _)) m n (base.symm ▸ hm) (base.symm ▸ hn)
    subst n
    rfl
  apply Finite.of_injective (Sigma.map id drop)
  rintro ⟨P, x⟩ ⟨Q, y⟩ h
  have hPQ : P = Q := congrArg Sigma.fst h
  subst Q
  have hs : drop P x = drop P y := (Sigma.mk.inj_iff.mp h).2.eq
  exact congrArg (Sigma.mk P) (hinj P hs)

end ParshinThickness
