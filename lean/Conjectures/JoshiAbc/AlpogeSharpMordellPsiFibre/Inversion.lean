import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.AffinePoints

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
variable {F : Type} [Field F]
abbrev LaurentRing (F : Type) [Field F] := Localization.Away (Polynomial.X : Polynomial F)

def intoLaurent (F : Type) [Field F] : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (LaurentRing F) :=
  CommRingCat.ofHom (algebraMap _ _)

def xInv (F : Type) [Field F] : LaurentRing F := IsLocalization.Away.invSelf (Polynomial.X : Polynomial F)

def laurentToRat (F : Type) [Field F] : CommRingCat.of (LaurentRing F) ⟶ CommRingCat.of (RatFunc F) :=
  CommRingCat.ofHom (Localization.awayLift (algebraMap (Polynomial F) (RatFunc F)) Polynomial.X
    (by rw [RatFunc.algebraMap_X]; exact RatFunc.X_ne_zero.isUnit))

theorem laurent_comp (F : Type) [Field F] : intoLaurent F ≫ laurentToRat F = polToField F :=
  CommRingCat.hom_ext (IsLocalization.Away.lift_comp Polynomial.X (by rw [RatFunc.algebraMap_X]; exact RatFunc.X_ne_zero.isUnit))

theorem laurent_injective (F : Type) [Field F] : Function.Injective (laurentToRat F).hom := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (Polynomial.X : Polynomial F)) _).mpr
  intro p q
  have h (w : Polynomial F) : laurentToRat F (intoLaurent F w) = polToField F w :=
    congrArg (fun φ : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (RatFunc F) => φ w) (laurent_comp F)
  change intoLaurent F p = intoLaurent F q ↔ laurentToRat F (intoLaurent F p) = laurentToRat F (intoLaurent F q)
  refine ⟨congrArg _, fun he => ?_⟩
  rw [h, h] at he
  exact congrArg _ (RatFunc.algebraMap_injective F he)

theorem invSelf_image {K : Type} [Field K] (hom : LaurentRing F →+* K) :
    hom (xInv F) = (hom (intoLaurent F Polynomial.X))⁻¹ := by
  have h : (intoLaurent F Polynomial.X) * xInv F = 1 := IsLocalization.Away.mul_invSelf _
  have he := congrArg hom h
  rw [map_mul, map_one] at he
  exact eq_inv_of_mul_eq_one_left (mul_comm .. |>.trans he)

def inversePolynomial (F : Type) [Field F] : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (LaurentRing F) :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom ((intoLaurent F).hom.comp Polynomial.C) (xInv F))

theorem inversePolynomial_comp (F : Type) [Field F] :
    inversePolynomial F ≫ laurentToRat F = polToField F ≫ (inversion F).toRingEquiv.toCommRingCatIso.hom := by
  have h (w : Polynomial F) : laurentToRat F (intoLaurent F w) = polToField F w :=
    congrArg (fun φ : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (RatFunc F) => φ w) (laurent_comp F)
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change laurentToRat F (Polynomial.eval₂ _ _ (Polynomial.C a)) =
      inversion F (algebraMap _ _ (Polynomial.C a))
    rw [Polynomial.eval₂_C, RingHom.comp_apply, h, RatFunc.algebraMap_C]
    exact ((inversion F).commutes a).symm
  · change laurentToRat F (Polynomial.eval₂ _ _ Polynomial.X) =
      inversion F (algebraMap _ _ Polynomial.X)
    rw [Polynomial.eval₂_X, RatFunc.algebraMap_X, inversion_X]
    exact (invSelf_image (laurentToRat F).hom).trans (congrArg Inv.inv (h Polynomial.X |>.trans RatFunc.algebraMap_X))

theorem transform_on_laurent (F : Type) [Field F] :
    (Spec.map (intoLaurent F) ≫ affinePolynomial F) ≫ (transform F (inversion F)).hom =
      Spec.map (inversePolynomial F) ≫ affinePolynomial F := by
  have : IsDomain (LaurentRing F) := Localization.Away.isDomain Polynomial.X_ne_zero
  exact transform_on_ring (inversion F) (laurentToRat F) (laurent_injective F) _ _ (laurent_comp F) (inversePolynomial_comp F)

theorem transform_inv_point (x : F) (hx : x ≠ 0) :
    point x ≫ (transform F (inversion F)).hom = point x⁻¹ := by
  let ev : CommRingCat.of (LaurentRing F) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (Localization.awayLift (Polynomial.evalRingHom x) Polynomial.X
      (by change IsUnit (Polynomial.eval x Polynomial.X); simpa using hx.isUnit))
  have hcomp : intoLaurent F ≫ ev = CommRingCat.ofHom (Polynomial.evalRingHom x) :=
    CommRingCat.hom_ext (IsLocalization.Away.lift_comp Polynomial.X (by change IsUnit (Polynomial.eval x Polynomial.X); simpa using hx.isUnit))
  have hev (w : Polynomial F) : ev (intoLaurent F w) = w.eval x :=
    congrArg (fun φ : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of F => φ w) hcomp
  have hh : inversePolynomial F ≫ ev = CommRingCat.ofHom (Polynomial.evalRingHom x⁻¹) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change ev (Polynomial.eval₂ _ _ (Polynomial.C a)) = _
      rw [Polynomial.eval₂_C, RingHom.comp_apply, hev]
      exact Polynomial.eval_C.trans Polynomial.eval_C.symm
    · change ev (Polynomial.eval₂ _ _ Polynomial.X) = Polynomial.eval x⁻¹ Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.eval_X]
      exact (invSelf_image ev.hom).trans (congrArg Inv.inv ((hev Polynomial.X).trans Polynomial.eval_X))
  have he := congrArg (fun g => Spec.map ev ≫ g) (transform_on_laurent F)
  simp only [Category.assoc, ← Spec.map_comp_assoc, hcomp, hh] at he
  simpa only [point, evalSpec, Category.assoc] using he

end
end PsiFibre
