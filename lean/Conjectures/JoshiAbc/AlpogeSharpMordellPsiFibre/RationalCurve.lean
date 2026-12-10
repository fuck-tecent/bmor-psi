import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Coordinate
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Extension
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.LineGeometry

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PsiFibreCoordinates PsiFibrePluriRank PsiFibrePluriRankB4a PsiFibreRR PsiFibreCurve

noncomputable section

theorem ratCoord {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) (hs : SmoothOfRelativeDimension 1 f) (hp : IsProper f)
    (hi : GeometricallyIntegral f) (x : Pt F X f) (hg : gn F X f hi = 0) :
    letI _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
    letI _ := A F X f
    ∃ e : RatFunc F ≃ₐ[F] X.functionField, e RatFunc.X ∉ LR (x.1 (IsLocalRing.closedPoint F)) := by
  let _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let _ := A F X f
  obtain ⟨hK, -⟩ := B4a_toFF F X f
  have h0 : Module.finrank F ↥(ffPluri F X.functionField 1) = 0 := (gn_eq_ffPluri F X f hs hp hi).symm.trans hg
  have hv := curve_stalk_valuation f (x.1 (IsLocalRing.closedPoint F))
  obtain ⟨t, ht, -, -⟩ := hK.sep
  have hR := isRat_pt f x hv ⟨t, ht⟩
  obtain ⟨u, ha, hu, -⟩ := genus_zero_coord hK _ hR h0
  have htu : Transcendental F u := by
    intro halg
    apply ht
    have hmem : t ∈ IntermediateField.adjoin F {u} := ha.symm ▸ IntermediateField.mem_top
    have := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have hi' := IsIntegral.of_finite F (⟨t, hmem⟩ : IntermediateField.adjoin F {u})
    exact (hi'.map (IntermediateField.adjoin F {u}).val).isAlgebraic
  let e := ((RatFunc.algEquivOfTranscendental u htu).trans
    (IntermediateField.equivOfEq ha)).trans IntermediateField.topEquiv
  refine ⟨e, ?_⟩
  have he : e RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u htu
  rw [he]
  exact fun h => hu ((mem_stalkVS _ hv u).2 h)

theorem genericRingIsoOfOpen {U X : Scheme.{0}} [IsIntegral U] [IsIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] :
    ∃ e : X.functionField ≅ U.functionField,
      Spec.map e.hom ≫ X.fromSpecStalk (genericPoint X) = U.fromSpecStalk (genericPoint U) ≫ j := by
  suffices H : ∀ y : X, j (genericPoint U) = y → ∃ e : X.presheaf.stalk y ≅ U.functionField,
      Spec.map e.hom ≫ X.fromSpecStalk y = U.fromSpecStalk (genericPoint U) ≫ j by
    exact H _ (genericPoint_eq_of_isOpenImmersion j)
  rintro y rfl
  exact ⟨asIso (j.stalkMap _), Scheme.SpecMap_stalkMap_fromSpecStalk j⟩

def affinePolynomial (K : Type) [Field K] : Spec (.of (Polynomial K)) ⟶ line (Spec (.of K)) :=
  Spec.map (MvPolynomial.uniqueAlgEquiv K (ULift.{0} (Fin 1))).toRingEquiv.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of K)).inv ≫ chartZero _

instance (K : Type) [Field K] : IsOpenImmersion (affinePolynomial K) := by
  unfold affinePolynomial
  infer_instance

theorem affinePolynomial_over (K : Type) [Field K] :
    affinePolynomial K ≫ line (Spec (.of K)) ↘ Spec (.of K) =
    Spec.map (CommRingCat.ofHom Polynomial.C) := by
  unfold affinePolynomial chartZero
  rw [Category.assoc, Category.assoc, PsiFibreProjectiveSpace.affineChart_over, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp]
  congr 1
  ext a : 2
  exact (MvPolynomial.uniqueAlgEquiv K (ULift.{0} (Fin 1))).commutes a

theorem lineGeneric (F : Type) [Field F] :
    let L := line (Spec (.of F))
    letI _ : IsIntegral L := line_integral F
    ∃ e : L.functionField ≅ CommRingCat.of (RatFunc F),
      Spec.map e.hom ≫ L.fromSpecStalk (genericPoint L) ≫ L ↘ Spec (.of F) =
        Spec.map (CommRingCat.ofHom (algebraMap F (RatFunc F))) := by
  let L := line (Spec (.of F))
  let _ : IsIntegral L := line_integral F
  let A := CommRingCat.of (Polynomial F)
  have : IsDomain A := inferInstanceAs (IsDomain (Polynomial F))
  obtain ⟨g, hg⟩ := genericRingIsoOfOpen (affinePolynomial F)
  let _ : Algebra (Polynomial F) (Spec A).functionField := AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec A
  have _ : IsFractionRing (Polynomial F) (Spec A).functionField := functionField_isFractionRing_of_affine A
  let e : (Spec A).functionField ≃+* RatFunc F :=
    IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl (Polynomial F))
  refine ⟨g ≪≫ e.toCommRingCatIso, ?_⟩
  rw [Iso.trans_hom, Spec.map_comp, Category.assoc, ← Category.assoc (Spec.map g.hom),
    hg, Category.assoc, affinePolynomial_over]
  change Spec.map e.toCommRingCatIso.hom ≫ (Spec A).fromSpecStalk _ ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = _
  have ha : (Spec A).fromSpecStalk (genericPoint (Spec A)) =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial F) (Spec A).functionField)) :=
    Spec.fromSpecStalk_eq' A _
  rw [ha, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a : 2
  have h := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := (Spec A).functionField) (L := RatFunc F) (RingEquiv.refl (Polynomial F)) (Polynomial.C a)
  exact h

theorem curveIsoLine {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) (hs : SmoothOfRelativeDimension 1 f) (hp : IsProper f)
    (hi : GeometricallyIntegral f) (x : Pt F X f) (hg : gn F X f hi = 0) :
    ∃ i : X ≅ line (Spec (.of F)), i.hom ≫ line (Spec (.of F)) ↘ Spec (.of F) = f := by
  let S := Spec (CommRingCat.of F)
  let _ : X.Over S := ⟨f⟩
  let _ : IsProper (X ↘ S) := hp
  let _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let _ := A F X f
  let _ : IsIntegral (line S) := line_integral F
  let _ : SmoothOfRelativeDimension 1 (line S ↘ S) := line_smooth S
  let _ : GeometricallyIntegral (line S ↘ S) := line_geometricallyIntegral S
  obtain ⟨ec, -⟩ := ratCoord f hs hp hi x hg
  obtain ⟨el, hel⟩ := lineGeneric F
  let er := el ≪≫ ec.toRingEquiv.toCommRingCatIso
  let e := Scheme.Spec.mapIso er.op
  have step : (e.hom ≫ (line S).fromSpecStalk (genericPoint (line S))) ≫ line S ↘ S =
      X.fromSpecStalk (genericPoint X) ≫ X ↘ S := by
    change (Spec.map (el.hom ≫ ec.toRingEquiv.toCommRingCatIso.hom) ≫ _) ≫ _ = _ ≫ f
    rw [Spec.map_comp, Category.assoc, Category.assoc, hel, ← Spec.map_comp,
      PsiFibreParshinGSFS.fromSpecStalk_comp_eq]
    congr 1
    ext a
    exact ec.commutes a
  obtain ⟨i, h, -⟩ := isoOfGenericIso (fun p => curve_stalk_valuation f p)
    (fun p => curve_stalk_valuation (line S ↘ S) p) e step
  exact ⟨i, h⟩

end
end PsiFibre
