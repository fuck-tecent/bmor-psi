import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ChartChange

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
variable {F : Type} [Field F] {X : Scheme.{0}} [IsIntegral X]
variable (c : PolyChart F X) (f : X ⟶ SpecK F)
variable (hOver : c.j ≫ f = Spec.map (CommRingCat.ofHom Polynomial.C))

namespace PolyChart

def localConstant (y : X) : F →+* X.presheaf.stalk y :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ y trivial).hom

include hOver in
theorem fieldConstant (a : F) : c.value (Polynomial.C a) = PsiFibreParshinGSFS.algE f a := by
  let m : CommRingCat.of F ⟶ X.functionField := CommRingCat.ofHom (PsiFibreParshinGSFS.algE f)
  have h : Spec.map m = X.fromSpecStalk (genericPoint X) ≫ f := (PsiFibreParshinGSFS.fromSpecStalk_comp_eq f).symm
  have he : m ≫ c.fieldIso.hom = CommRingCat.ofHom Polynomial.C ≫ polToField F := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, h, ← Category.assoc, c.generic_eq, Category.assoc, hOver]
  have H := congrArg (fun φ : CommRingCat.of F ⟶ CommRingCat.of (RatFunc F) => φ a) he
  apply c.fieldIso.commRingCatIsoToRingEquiv.injective
  exact c.fieldIso.commRingCatIsoToRingEquiv.apply_symm_apply _ |>.trans H.symm

include hOver in
theorem in_range_of_regular [X.IsSeparated] (y : X) (h : c.t ∈ PsiFibreCoordinates.LR y) : y ∈ c.U := by
  let O := X.presheaf.stalk y
  let ι : O ⟶ X.functionField := CommRingCat.ofHom (algebraMap O X.functionField)
  obtain ⟨v,hv⟩ := h
  let r : Polynomial F →+* O := Polynomial.eval₂RingHom (localConstant f y) v
  have hit : ι.hom.comp r = c.fieldIso.inv.hom.comp (polToField F).hom := by
    apply Polynomial.ringHom_ext
    · intro a
      change algebraMap O X.functionField (r (Polynomial.C a)) = c.value (Polynomial.C a)
      rw [c.fieldConstant f hOver]
      exact (by
        rw [show r (Polynomial.C a) = localConstant f y a from Polynomial.eval₂_C ..]
        exact PsiFibreParshinGSFS.stalk_algebraMap_germ ⊤ trivial y trivial _)
    · change algebraMap O X.functionField (r Polynomial.X) = c.t
      simpa only [r, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hv
  have I : IsDomain O := Function.Injective.isDomain _ (IsFractionRing.injective O X.functionField)
  have : IsDominant (Spec.map ι) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ι.hom).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O X.functionField)).le.trans bot_le)⟩
  have hη : Spec.map ι ≫ X.fromSpecStalk y = X.fromSpecStalk (genericPoint X) := by
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have hφ : Spec.map (CommRingCat.ofHom r) ≫ c.j = X.fromSpecStalk y := by
    apply ext_of_isDominant (ι := Spec.map ι)
    rw [← Category.assoc, ← Spec.map_comp, hη]
    have A : CommRingCat.ofHom r ≫ ι = polToField F ≫ c.fieldIso.inv := CommRingCat.hom_ext hit
    rw [A, Spec.map_comp, Category.assoc, ← c.generic_eq, ← Category.assoc, ← Spec.map_comp,
      c.fieldIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hc := congrArg (fun g : Spec O ⟶ X => g (IsLocalRing.closedPoint O)) hφ
  rw [Scheme.fromSpecStalk_closedPoint] at hc
  exact ⟨_,hc⟩

include hOver in
theorem range_iff_regular [X.IsSeparated] (y : X) :
    y ∈ c.U ↔ c.t ∈ PsiFibreCoordinates.LR y :=
  ⟨c.regular Polynomial.X y, c.in_range_of_regular f hOver y⟩

end PolyChart

local instance : IsIntegral (PolyLine F) := line_integral F

theorem reciprocalChart_over :
    (reciprocalChart F).j ≫ PolyLine F ↘ SpecK F = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  change (affinePolynomial F ≫ (transform F (inversion F)).hom) ≫ _ = _
  have he : (transform F (inversion F)).hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F :=
    (realizeAut F (inversion F)).choose_spec.1
  rw [Category.assoc, he, affinePolynomial_over]

theorem reciprocal_cover : (finiteChart F).U ⊔ (reciprocalChart F).U = ⊤ := by
  let _ : IsIntegral (PolyLine F) := line_integral F
  let _ : SmoothOfRelativeDimension 1 (PolyLine F ↘ SpecK F) := line_smooth _
  let _ : GeometricallyIntegral (PolyLine F ↘ SpecK F) := line_geometricallyIntegral _
  have := Scheme.IsSeparated.psiFibre_of_isSeparated (PolyLine F ↘ SpecK F)
  apply top_unique
  intro y _
  let v := PsiFibrePluriRankB4a.curve_stalk_valuation (PolyLine F ↘ SpecK F) y
  let R := PsiFibrePluriRankB4a.stalkVS y v
  rcases R.mem_or_inv_mem (finiteChart F).t with h | h
  · exact Or.inl ((finiteChart F).in_range_of_regular _ (affinePolynomial_over F) _ ((PsiFibrePluriRankB4a.mem_stalkVS y v _).mp h))
  · apply Or.inr ((reciprocalChart F).in_range_of_regular _ reciprocalChart_over _ ?_)
    rw [reciprocal_t]
    exact (PsiFibrePluriRankB4a.mem_stalkVS y v _).mp h

end
end PsiFibre
