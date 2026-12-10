import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.GenericChart
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.Splitting

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

def changeLine {T S : Scheme.{0}} (g : T ⟶ S) : line T ⟶ line S :=
  pullback.lift ((line T ↘ T) ≫ g) (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 T) (terminal.hom_ext _ _)

theorem changeLine_over {T S : Scheme.{0}} (g : T ⟶ S) :
    changeLine g ≫ line S ↘ S = (line T ↘ T) ≫ g := pullback.lift_fst .. 

theorem changeLine_base {T S : Scheme.{0}} (g : T ⟶ S) :
    changeLine g ≫ PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S = PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 T :=
  pullback.lift_snd .. 

theorem changeLine_sq {T S : Scheme.{0}} (g : T ⟶ S) :
    IsPullback (changeLine g) (line T ↘ T) (line S ↘ S) g := by
  apply IsPullback.of_right (h₁₂ := PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S)
    (h₂₂ := terminal.from S) (v₁₃ := terminal.from (PsiFibreProjectiveSpaceZ 1))
    _ (changeLine_over g) (IsPullback.of_hasPullback (terminal.from S) (terminal.from (PsiFibreProjectiveSpaceZ 1))).flip
  rw [changeLine_base, terminal.comp_from]
  exact (IsPullback.of_hasPullback (terminal.from T) (terminal.from (PsiFibreProjectiveSpaceZ 1))).flip

/-- A generic classification over the ground field also classifies every specified fibre square. -/
theorem curveIsoAfterChange {F E : Type} [Field F] [Field E] [NumberField F]
    {X Y : Scheme.{0}} (f : X ⟶ SpecK F) (hy : Y ⟶ SpecK E) (p : Y ⟶ X) (g : SpecK E ⟶ SpecK F)
    (hs : SmoothOfRelativeDimension 1 f) (hp : IsProper f) (hi : GeometricallyIntegral f)
    (x : PsiFibreCoordinates.Pt F X f) (hg : PsiFibreCoordinates.gn F X f hi = 0)
    (sq : IsPullback p hy f g) :
    ∃ i : Y ≅ line (SpecK E), i.hom ≫ line (SpecK E) ↘ SpecK E = hy := by
  obtain ⟨e, he⟩ := curveIsoLine f hs hp hi x hg
  have h : IsPullback (p ≫ e.hom) hy (line (SpecK F) ↘ SpecK F) g :=
    sq.of_iso (.refl _) e (.refl _) (.refl _) (by simp) (by simp) (by simpa using he.symm) (by simp)
  exact ⟨h.isoIsPullback _ _ (changeLine_sq g), h.isoIsPullback_hom_snd ..⟩

def sectionLift {X Y S T : Scheme.{0}} {p : Y ⟶ X} {hy : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (sq : IsPullback p hy f g) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) : T ⟶ Y :=
  sq.lift (g ≫ s) (𝟙 T) (by simp [hs])

theorem sectionLift_range {X Y S T : Scheme.{0}} {p : Y ⟶ X} {hy : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (sq : IsPullback p hy f g) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Set.range (sectionLift sq s hs) = p ⁻¹' Set.range s := by
  let l := sectionLift sq s hs
  have hh : l ≫ hy = 𝟙 _ := sq.lift_snd ..
  have hv : l ≫ p = g ≫ s := sq.lift_fst ..
  have rectangle : IsPullback (l ≫ hy) g g (s ≫ f) := by
    rw [hh, hs]
    exact IsPullback.of_id_fst
  exact range_of_pullback (rectangle.of_right hv sq.flip).flip

/-- The inverse image of a union of rational marked points is exactly the union
of their base-changed sections, including over fields with many nonclosed points. -/
theorem marks_pullback {X Y : Scheme.{0}} {F E : Type} [Field F] [Field E]
    {p : Y ⟶ X} {hy : Y ⟶ SpecK E} {f : X ⟶ SpecK F} {g : SpecK E ⟶ SpecK F}
    (sq : IsPullback p hy f g) {ι : Type} (marks : ι → (SpecK F ⟶ X))
    (hm : ∀ i, marks i ≫ f = 𝟙 _) :
    p ⁻¹' Set.range (fun i => marks i (IsLocalRing.closedPoint F)) =
      Set.range (fun i => sectionLift sq (marks i) (hm i) (IsLocalRing.closedPoint E)) := by
  ext y
  constructor
  · rintro ⟨i, hi⟩
    have hy' : y ∈ p ⁻¹' Set.range (marks i) := ⟨_,hi⟩
    rw [← sectionLift_range sq _ (hm i)] at hy'
    obtain ⟨w, rfl⟩ := hy'
    exact ⟨i, congrArg _ (Subsingleton.elim _ w)⟩
  · rintro ⟨i,rfl⟩
    have hz : sectionLift sq (marks i) (hm i) (IsLocalRing.closedPoint E) ∈
        p ⁻¹' Set.range (marks i) := by
      rw [← sectionLift_range sq _ (hm i)]
      exact ⟨_,rfl⟩
    obtain ⟨w, hw⟩ := hz
    exact ⟨i, (congrArg (fun t => marks i t) (Subsingleton.elim _ w)).trans hw⟩

end
end PsiFibre
