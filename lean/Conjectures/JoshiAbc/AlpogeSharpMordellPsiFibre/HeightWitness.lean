import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.MarkedCurve
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ModelData
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Evaluation

namespace PsiFibre.Model
open CategoryTheory AlgebraicGeometry PsiFibreCoordinates
noncomputable section
local instance : IsIntegral L := line_integral ℚ

def valuesAt {E : Type} [Field E] (x : SpecK E ⟶ L) {ι : Type} (v : ι → L.functionField) (a : ι → E) :=
  a ≠ 0 ∧ ∃ u, ∀ j, ∃ a' : L.presheaf.stalk (centre x),
    algebraMap _ L.functionField a' = u * v j ∧ Scheme.stalkClosedPointTo x a' = a j

def realizes {F : Type} [Field F] (X : Scheme.{0}) (g : X ⟶ SpecK F) (x : Pt F X g) (Δ : Finset X) (w : ℝ) :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (Y : Scheme.{0}) (hy : Y ⟶ SpecK E) (_ : SmoothOfRelativeDimension 1 hy)
    (_ : IsProper hy) (_ : GeometricallyIntegral hy) (p : Y ⟶ X) (xy : Pt E Y hy)
    (yy : Fin 3 → Pt E Y hy) (_ : IsPullback p hy g (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (_ : p (centre xy.1) = centre x.1) (_ : Function.Injective yy) (_ : p ⁻¹' Δ = Set.range (fun j => centre (yy j).1))
    (t' : SpecK E ⟶ S) (i : Y ⟶ L) (a : Fin 2 → E) (b : Fin 1 → E),
    IsPullback i hy π t' ∧ i ⁻¹' markSet ℚ = p ⁻¹' Δ ∧ valuesAt (xy.1 ≫ i) s a ∧
    valuesAt (xy.1 ≫ i) r b ∧ w = (Height.logHeight a - Height.logHeight b) / ((1 : ℕ) * Module.finrank ℚ E)

theorem heightWitness {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} (g : X ⟶ SpecK F)
    (hs : SmoothOfRelativeDimension 1 g) (hp : IsProper g) (hi : GeometricallyIntegral g)
    (x : Pt F X g) (Δ : Finset X) (hc : ∀ y ∈ Δ, IsClosed {y}) (hx : centre x.1 ∉ Δ)
    (hg : gn F X g hi = 0) (hn : ∑ y ∈ Δ, g.residueDegree y = 3) : ∃ w, realizes X g x Δ w := by
  obtain ⟨E,hE,hN,hA,Y,hy,hs',hp',hi',p,xy,yy,sq,hx',hj,hm,t',i,hsq,heq⟩ :=
    splitRealization g hs hp hi x Δ hc hx hg hn
  let xq := xy.1 ≫ i
  obtain ⟨u,⟨hu,ha⟩,⟨hv,hb⟩⟩ := frames (centre xq)
  obtain ⟨j,hnz,_,h_inv⟩ := ha
  obtain ⟨a,hna,ha⟩ := evaluateFrame xq s u hu ⟨j,hnz,h_inv⟩
  obtain ⟨j,hnz,_,h_inv⟩ := hb
  obtain ⟨b,hnb,hb⟩ := evaluateFrame xq r (u * (c (centre xq) / f (centre xq))^1) hv ⟨j,hnz,h_inv⟩
  exact ⟨_,E,hE,hN,hA,Y,hy,hs',hp',hi',p,xy,yy,sq,hx',hj,hm,t',i,a,b,hsq,heq,⟨hna,u,ha⟩,⟨hnb,_,hb⟩,rfl⟩

open Classical in
def height (F : Type) [Field F] [NumberField F] (X : Scheme.{0}) (g : X ⟶ SpecK F)
    (hs : SmoothOfRelativeDimension 1 g) (hp : IsProper g) (hi : GeometricallyIntegral g)
    (x : Pt F X g) (Δ : Finset X) (hc : ∀ y ∈ Δ, IsClosed {y}) (hx : centre x.1 ∉ Δ) : ℝ :=
  if h : gn F X g hi = 0 ∧ ∑ y ∈ Δ, g.residueDegree y = 3 then
    (heightWitness g hs hp hi x Δ hc hx h.1 h.2).choose else 0

theorem realizes_height {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} (g : X ⟶ SpecK F)
    (hs : SmoothOfRelativeDimension 1 g) (hp : IsProper g) (hi : GeometricallyIntegral g)
    (x : Pt F X g) (Δ : Finset X) (hc : ∀ y ∈ Δ, IsClosed {y}) (hx : centre x.1 ∉ Δ)
    (hg : gn F X g hi = 0) (hn : ∑ y ∈ Δ, g.residueDegree y = 3) :
    realizes X g x Δ (height F X g hs hp hi x Δ hc hx) := by
  simpa only [height,hg,hn,and_self,↓reduceDIte] using (heightWitness g hs hp hi x Δ hc hx hg hn).choose_spec

end
end PsiFibre.Model
