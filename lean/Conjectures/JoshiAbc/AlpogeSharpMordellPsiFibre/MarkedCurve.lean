import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.MarkedBaseChange

namespace PsiFibre
open CategoryTheory AlgebraicGeometry PsiFibreCoordinates
noncomputable section

theorem identifyMarked {E : Type} [Field E] {Y : Scheme.{0}} {hy : Y ⟶ SpecK E}
    (d : Y ≅ PolyLine E) (hd : d.hom ≫ PolyLine E ↘ SpecK E = hy)
    (yy : Fin 3 → Pt E Y hy) (hj : Function.Injective yy) (g : SpecK E ⟶ SpecK ℚ) :
    ∃ i : Y ⟶ PolyLine ℚ, IsPullback i hy (PolyLine ℚ ↘ SpecK ℚ) g ∧
       i ⁻¹' markSet ℚ = Set.range (fun j => centre (yy j).1) := by
  let r (k : Fin 3) := (yy k).1 ≫ d.hom
  have hr (k : Fin 3) : r k ≫ PolyLine E ↘ SpecK E = 𝟙 _ := by
    dsimp only [r]
    rw [Category.assoc, hd, (yy k).2]
  have hrj : Function.Injective r := fun j k h => hj (Subtype.ext ((cancel_mono d.hom).mp h))
  obtain ⟨l,hl,hk⟩ := normalizeTriple r hr hrj
  let e := d ≪≫ l
  have he : e.hom ≫ PolyLine E ↘ SpecK E = hy := by
    change (d.hom ≫ l.hom) ≫ _ = _
    rw [Category.assoc, hl, hd]
  have ha (k : Fin 3) : (yy k).1 ≫ e.hom = standardMark E k := (Category.assoc ..).symm.trans (hk k)
  refine ⟨e.hom ≫ changeLine g, (changeLine_sq g).of_iso e.symm (.refl _) (.refl _) (.refl _)
    (by simp) (by simpa using (Iso.inv_comp_eq e).mpr he.symm |>.symm) (by simp) (by simp), ?_⟩
  change e.hom ⁻¹' (changeLine g ⁻¹' markSet ℚ) = _
  rw [preimage_markSet]
  ext w
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k, e.hom.homeomorph.injective ((congrArg centre (ha k)).trans h)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,(congrArg centre (ha k)).symm⟩

theorem splitRealization {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} (f : X ⟶ SpecK F)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProper f) (hi : GeometricallyIntegral f)
    (x : Pt F X f) (Δ : Finset X) (hc : ∀ y ∈ Δ, IsClosed {y}) (hx : centre x.1 ∉ Δ)
    (hg : gn F X f hi = 0) (hn : ∑ y ∈ Δ, f.residueDegree y = 3) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
      (Y : Scheme.{0}) (hy : Y ⟶ SpecK E) (_ : SmoothOfRelativeDimension 1 hy)
      (_ : IsProper hy) (_ : GeometricallyIntegral hy) (p : Y ⟶ X) (xy : Pt E Y hy)
      (yy : Fin 3 → Pt E Y hy),
      IsPullback p hy f (Spec.map (CommRingCat.ofHom (algebraMap F E))) ∧
      p (centre xy.1) = centre x.1 ∧ Function.Injective yy ∧
      p ⁻¹' Δ = Set.range (fun j => centre (yy j).1) ∧
      ∃ (t : SpecK E ⟶ SpecK ℚ) (i : Y ⟶ PolyLine ℚ),
        IsPullback i hy (PolyLine ℚ ↘ SpecK ℚ) t ∧ i ⁻¹' markSet ℚ = p ⁻¹' Δ := by
  obtain ⟨E,hE,hN,hA,_,_,h⟩ := (PsiFibreInput.splitting F X f hs hp hi x Δ hc hx F).2
  rw [hn] at h
  obtain ⟨Y,hy,hs',hp',hi',p,xy,yy,sq,hx',hj,hm⟩ := h
  obtain ⟨d,hd⟩ := curveIsoAfterChange f hy p _ hs hp hi x hg sq
  let t := Spec.map (CommRingCat.ofHom (algebraMap ℚ E))
  obtain ⟨i,hsq,heq⟩ := identifyMarked d hd yy hj t
  exact ⟨E,hE,hN,hA,Y,hy,hs',hp',hi',p,xy,yy,sq,hx',hj,hm,t,i,hsq,heq.trans hm.symm⟩

end
end PsiFibre
