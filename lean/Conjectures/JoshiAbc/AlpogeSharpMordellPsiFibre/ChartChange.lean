import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ChartData
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.RationalTransforms

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
variable (F : Type) [Field F]
local instance : IsIntegral (PolyLine F) := line_integral F
local instance : SmoothOfRelativeDimension 1 (PolyLine F ↘ SpecK F) := line_smooth _
local instance : GeometricallyIntegral (PolyLine F ↘ SpecK F) := line_geometricallyIntegral _

def finiteChart : PolyChart F (PolyLine F) :=
  ⟨affinePolynomial F, inferInstance, fieldChart F, fieldChart_spec F⟩

theorem realizeAut (a : RatFunc F ≃ₐ[F] RatFunc F) :
    ∃ i : PolyLine F ≅ PolyLine F, i.hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F ∧
      (Spec.map (polToField F) ≫ affinePolynomial F) ≫ i.hom =
        Spec.map a.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map (polToField F) ≫ affinePolynomial F := by
  let L := PolyLine F
  let π := L ↘ SpecK F
  let η := L.fromSpecStalk (genericPoint L)
  let b := Scheme.Spec.mapIso (fieldChart F).op
  let a' := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
  let e := b.symm ≪≫ a' ≪≫ b
  have hb : b.hom ≫ η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap F (RatFunc F))) :=
    fieldChart_over F
  have ha : a'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap F (RatFunc F))) =
      Spec.map (CommRingCat.ofHom (algebraMap F (RatFunc F))) := by
    change Spec.map a.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext x : 2
    exact a.commutes x
  have he : b.hom ≫ e.hom = a'.hom ≫ b.hom := by simp [e]
  have hov : (e.hom ≫ η) ≫ π = η ≫ π := by
    apply (cancel_epi b.hom).mp
    rw [← Category.assoc, ← Category.assoc, he, Category.assoc, Category.assoc, hb, ha]
  obtain ⟨i, hi, hgen⟩ := isoOfGenericIso (fun p => PsiFibrePluriRankB4a.curve_stalk_valuation π p)
    (fun p => PsiFibrePluriRankB4a.curve_stalk_valuation π p) e hov
  refine ⟨i, hi, ?_⟩
  have hbase : b.hom ≫ η = Spec.map (polToField F) ≫ affinePolynomial F := fieldChart_spec F
  rw [← hbase, Category.assoc, hgen, ← Category.assoc, he, Category.assoc]
  rfl

def transform (a : RatFunc F ≃ₐ[F] RatFunc F) := (realizeAut F a).choose

def transformedChart (a : RatFunc F ≃ₐ[F] RatFunc F) : PolyChart F (PolyLine F) where
  j := affinePolynomial F ≫ (transform F a).hom
  openImmersion := inferInstance
  fieldIso := fieldChart F ≪≫ a.toRingEquiv.toCommRingCatIso
  generic_eq := by
    rw [Iso.trans_hom, Spec.map_comp, Category.assoc, fieldChart_spec]
    exact ((realizeAut F a).choose_spec.2.trans (by rfl)).symm.trans (Category.assoc ..)

def reciprocalChart := transformedChart F (inversion F)

theorem reciprocal_t : (reciprocalChart F).t = (finiteChart F).t⁻¹ := by
  change (fieldChart F).inv ((inversion F).symm RatFunc.X) = ((fieldChart F).inv RatFunc.X)⁻¹
  rw [inversion_symm_X, map_inv₀]

end
end PsiFibre
