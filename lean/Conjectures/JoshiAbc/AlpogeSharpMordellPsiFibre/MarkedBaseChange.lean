import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.TripleAction

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

theorem affine_to_line_map {S T : Scheme.{0}} (g : T ⟶ S) :
    chartZero T ≫ changeLine g = AffineSpace.map (ULift.{0} (Fin 1)) g ≫ chartZero S := by
  apply pullback.hom_ext
  · change (chartZero T ≫ changeLine g) ≫ line S ↘ S = (_ ≫ chartZero S) ≫ line S ↘ S
    rw [Category.assoc, changeLine_over, ← Category.assoc, PsiFibreProjectiveSpace.affineChart_over,
      Category.assoc, PsiFibreProjectiveSpace.affineChart_over, AffineSpace.map_over]
  · change (chartZero T ≫ changeLine g) ≫ PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S =
      (_ ≫ chartZero S) ≫ PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S
    rw [Category.assoc, changeLine_base, Category.assoc,
      ← PsiFibreProjectiveSpace.toSpecMvPoly_affineChartZ, ← PsiFibreProjectiveSpace.toSpecMvPoly_affineChartZ,
      ← Category.assoc, AffineSpace.map_toSpecMvPoly]

theorem change_preimage_finite {S T : Scheme.{0}} (g : T ⟶ S) :
    changeLine g ⁻¹ᵁ (chartZero S).opensRange = (chartZero T).opensRange := by
  rw [chartZero_range, chartZero_range, ← Scheme.Hom.comp_preimage, changeLine_base]

variable {F E : Type} [Field F] [Field E]

theorem point_base (φ : F →+* E) (a : F) :
    point (φ a) ≫ changeLine (Spec.map (CommRingCat.ofHom φ)) =
      Spec.map (CommRingCat.ofHom φ) ≫ point a := by
  let σ := ULift.{0} (Fin 1)
  unfold point affinePolynomial evalSpec
  simp only [Category.assoc, affine_to_line_map, AffineSpace.map_SpecMap, Iso.inv_hom_id_assoc]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 3
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    change (MvPolynomial.uniqueAlgEquiv E σ ((MvPolynomial.map φ) (MvPolynomial.C x))).eval (φ a) =
      φ ((MvPolynomial.uniqueAlgEquiv F σ (MvPolynomial.C x)).eval a)
    simp [MvPolynomial.uniqueAlgEquiv_apply]
  · intro x
    change (MvPolynomial.uniqueAlgEquiv E σ ((MvPolynomial.map φ) (MvPolynomial.X x))).eval (φ a) =
      φ ((MvPolynomial.uniqueAlgEquiv F σ (MvPolynomial.X x)).eval a)
    simp [MvPolynomial.uniqueAlgEquiv_apply]

local instance : IsIntegral (PolyLine F) := line_integral F

theorem finite_range (K : Type) [Field K] : (finiteChart K).U = (chartZero (SpecK K)).opensRange := by
  change (Spec.map _ ≫ _ ≫ chartZero _).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso]

theorem infinity_base (g : SpecK E ⟶ SpecK F) :
    infinity E ≫ changeLine g = g ≫ infinity F := by
  have hn := (outside_finite_chart (centre (infinity E))).2 rfl
  have hnot : centre (infinity E ≫ changeLine g) ∉ (finiteChart F).U := by
    intro h
    apply hn
    rw [finite_range, ← change_preimage_finite g]
    rwa [finite_range] at h
  have hcentre := (outside_finite_chart _).1 hnot
  have h := PsiFibreMarkedCurve.geometric_point_over_section (PolyLine F ↘ SpecK F) (infinity F) infinity_over _ hcentre
  have ho : (infinity E ≫ changeLine g) ≫ PolyLine F ↘ SpecK F = g := by
    rw [Category.assoc, changeLine_over, ← Category.assoc, infinity_over, Category.id_comp]
  rwa [ho] at h

theorem standardMark_base (g : SpecK E ⟶ SpecK F) (k : Fin 3) :
    standardMark E k ≫ changeLine g = g ≫ standardMark F k := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  fin_cases k
  · change point (0 : E) ≫ _ = _ ≫ point (0 : F)
    simpa only [map_zero, CommRingCat.ofHom_hom] using point_base φ.hom 0
  · change point (1 : E) ≫ _ = _ ≫ point (1 : F)
    simpa only [map_one, CommRingCat.ofHom_hom] using point_base φ.hom 1
  · exact infinity_base _

def markSet (K : Type) [Field K] : Set (PolyLine K) := Set.range (fun k => centre (standardMark K k))

theorem preimage_markSet (g : SpecK E ⟶ SpecK F) :
    changeLine g ⁻¹' markSet F = markSet E := by
  have h (k : Fin 3) : sectionLift (changeLine_sq g) (standardMark F k) (standardMark_over k) =
      standardMark E k := by
    apply (changeLine_sq g).hom_ext
    · exact ((changeLine_sq g).lift_fst ..).trans (standardMark_base g k).symm
    · exact ((changeLine_sq g).lift_snd ..).trans (standardMark_over k).symm
  exact (marks_pullback (changeLine_sq g) (standardMark F) standardMark_over).trans
    (congrArg Set.range (funext (fun k => congrArg centre (h k))))

end
end PsiFibre
