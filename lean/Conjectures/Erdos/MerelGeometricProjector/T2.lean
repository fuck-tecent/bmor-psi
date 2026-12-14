import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T1

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k R S E K : Type} [Field k] [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Field E] [Field K]
    {X Y : Over (Spec (CommRingCat.of k))}

abbrev center {u : CommRingCat.of k ⟶ CommRingCat.of R} (x : aff u ⟶ X) : X.left :=
  x.left (closedPoint R)

lemma through_stalk (Z : Scheme.{0}) (z : Z) (f : Spec (CommRingCat.of R) ⟶ Z)
    (h : f (closedPoint R) = z) :
    ∃ u : Z.presheaf.stalk z ⟶ CommRingCat.of R, Spec.map u ≫ Z.fromSpecStalk z = f := by
  subst z
  exact ⟨Scheme.stalkClosedPointTo f,Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

lemma through_residue (Z : Scheme.{0}) (z : Z) (f : Spec (CommRingCat.of E) ⟶ Z)
    (h : f (closedPoint E) = z) :
    ∃ u : Z.residueField z ⟶ CommRingCat.of E,
      Spec.map u ≫ Z.fromSpecResidueField z = f := by
  subst z
  exact ⟨_,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField E Z f⟩

lemma centered {u : CommRingCat.of k ⟶ CommRingCat.of R}
    {v : CommRingCat.of k ⟶ CommRingCat.of S}
    (a : CommRingCat.of R ⟶ CommRingCat.of S) (ha : u ≫ a = v) (x : aff u ⟶ X)
    (h : Spec.map a (closedPoint S) = closedPoint R) : center (sc a ha ≫ x) = center x := by
  change x.left (Spec.map a (closedPoint S)) = x.left (closedPoint R)
  rw [h]

lemma specializes_center {u : CommRingCat.of k ⟶ CommRingCat.of R}
    {v : CommRingCat.of k ⟶ CommRingCat.of S}
    (a : CommRingCat.of R ⟶ CommRingCat.of S) (ha : u ≫ a = v) (x : aff u ⟶ X) :
    center (sc a ha ≫ x) ⤳ center x :=
  (specializes_closedPoint (Spec.map a (closedPoint S))).map x.left.continuous

lemma field_center {u : CommRingCat.of k ⟶ CommRingCat.of K}
    {v : CommRingCat.of k ⟶ CommRingCat.of S}
    (a : CommRingCat.of K ⟶ CommRingCat.of S) (ha : u ≫ a = v) (x : aff u ⟶ X) :
    center (sc a ha ≫ x) = center x :=
  centered a ha x (@Subsingleton.elim (PrimeSpectrum K) inferInstance _ _)

lemma generic_center [IsIntegral X.left]
    {u : CommRingCat.of k ⟶ X.left.functionField} {x : aff u ⟶ X} (hx : Generic x) :
    x.left (closedPoint X.left.functionField) = genericPoint X.left := by
  unfold Generic at hx
  rw [hx,Scheme.fromSpecStalk_closedPoint]

lemma generic_factor [IsIntegral X.left]
    {u : CommRingCat.of k ⟶ X.left.functionField} {x : aff u ⟶ X} (hx : Generic x)
    {v : CommRingCat.of k ⟶ CommRingCat.of E} (t : aff v ⟶ X)
    (ht : center t = genericPoint X.left) :
    ∃ (a : X.left.functionField ⟶ CommRingCat.of E) (ha : u ≫ a = v), sc a ha ≫ x = t := by
  obtain ⟨a,ha⟩ := through_stalk X.left _ t.left ht
  unfold Generic at hx
  rw [← hx] at ha
  refine ⟨a,?_,Over.OverMorphism.ext ha⟩
  rw [← Spec.map_inj,Spec.map_comp]
  change Spec.map a ≫ (aff u).hom = (aff v).hom
  rw [← Over.w x,← Category.assoc,ha,Over.w]

lemma generic_unique [IsIntegral X.left]
    {u : CommRingCat.of k ⟶ X.left.functionField} {x : aff u ⟶ X} (hx : Generic x)
    {v : CommRingCat.of k ⟶ CommRingCat.of E}
    {a b : X.left.functionField ⟶ CommRingCat.of E} {ha : u ≫ a = v}
    {hb : u ≫ b = v} (h : sc a ha ≫ x = sc b hb ≫ x) : a = b := by
  have he : Spec.map a ≫ x.left = Spec.map b ≫ x.left := congrArg (fun f => f.left) h
  unfold Generic at hx
  rw [hx] at he
  exact Spec.map_inj.mp ((cancel_mono _).mp he)

variable [IsIntegral X.left]

def candidates (G : GroupLaw X) (i : Y ⟶ X) : Set X.left :=
  {z | ∃ (L : Type) (_inst : Field L) (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (x : aff u ⟶ X) (y : aff u ⟶ Y),
      let _ := G (aff u)
      center x = genericPoint X.left ∧ center (x - y ≫ i) = z}

lemma minimal_point [IsProper X.hom] (G : GroupLaw X) (H : GroupLaw Y)
    (i : Y ⟶ X) :
    ∃ z ∈ candidates G i, ∀ y ∈ candidates G i, z ⤳ y → y = z := by
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have _ : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  obtain ⟨u,x,hx⟩ := generic_exists (X := X)
  let _ := G (aff u)
  let _ := H (aff u)
  apply minimal_closed
  exact ⟨_,X.left.functionField,inferInstance,u,x,0,generic_center hx,rfl⟩

end
end MGPAuxMerelDifferential.Trace
