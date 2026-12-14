import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Specialization
import Conjectures.Erdos.MerelEndomorphismRank.Smooth

namespace MerelTower
open CategoryTheory AlgebraicGeometry

variable {F : Type} [Field F] {X : Over (Spec (CommRingCat.of F))}

def Simple (G : ∀ T, AddCommGroup (T ⟶ X)) (g : ℕ) : Prop :=
  ∀ (Y : Over (Spec (CommRingCat.of F))) (i : Y ⟶ X), IsClosedImmersion i.left →
    IsProper Y.hom → Smooth Y.hom → GeometricallyConnected Y.hom →
    ClosedGroup i G → (∀ U : Over (Spec (CommRingCat.of F)), Nonempty (U ⟶ Y)) → ∀ h : ℕ, 1 ≤ h → h < g → topologicalKrullDim Y.left = h → False

private lemma unique_image {Y : Over (Spec (CommRingCat.of F))}
    [Subsingleton Y.left] [AlgebraicGeometry.IsReduced Y.left]
    (p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Y)
    {T : Over (Spec (CommRingCat.of F))} (a b : T ⟶ Y) : a = b := by
  have _ : IsClosedImmersion p.left := isClosedImmersion_of_comp_eq_id Y.hom p.left (Over.w p)
  have _ : Surjective p.left := ⟨fun _ => ⟨IsLocalRing.closedPoint F,Subsingleton.elim _ _⟩⟩
  have _ : IsIso p.left := isIso_of_isClosedImmersion_of_surjective p.left
  have he : Y.hom = inv p.left := by
    rw [← cancel_epi p.left, IsIso.hom_inv_id]
    exact Over.w p
  have _ : IsIso Y.hom := by rw [he]; infer_instance
  apply Over.OverMorphism.ext
  rw [← cancel_mono Y.hom, Over.w, Over.w]

set_option maxHeartbeats 1700000 in
lemma dominant_nonzero [IsAlgClosed F] [CharZero F]
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (G : ∀ T, AddCommGroup (T ⟶ X)) (hG : NaturalGroup G)
    (g : ℕ) (hg : topologicalKrullDim X.left ≤ g) (simple : Simple G g)
    (f : X ⟶ X)
    (hf : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ X),
      let _ := G T
      (x-y) ≫ f = x ≫ f - y ≫ f)
    (hne : ∃ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ X),
      let _ := G T
      x ≫ f ≠ 0) :
    IsDominant f.left := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  have _ : AlgebraicGeometry.IsReduced X.left := MERLocalGeometry.reduced_scheme X.hom
  have _ : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have _ : IsProper (f.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have _ : IsProper f.left := IsProper.of_comp f.left X.hom
  let Y := Over.mk (f.left.imageι ≫ X.hom)
  let i : Y ⟶ X := Over.homMk f.left.imageι rfl
  let s : X ⟶ Y := Over.homMk f.left.toImage
    (by
      change f.left.toImage ≫ f.left.imageι ≫ X.hom = X.hom
      rw [← Category.assoc,Scheme.Hom.toImage_imageι,Over.w])
  have hsi : s ≫ i = f := Over.OverMorphism.ext f.left.toImage_imageι
  have _ : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion f.left.imageι)
  have _ : QuasiCompact s.left := inferInstanceAs (QuasiCompact f.left.toImage)
  have _ : IsSchemeTheoreticallyDominant s.left := to_dominant f.left
  have _ : Surjective s.left := inferInstanceAs (Surjective f.left.toImage)
  have _ : IsProper Y.hom := inferInstanceAs (IsProper (i.left ≫ X.hom))
  have _ : GeometricallyConnected Y.hom := connected_image s
  have _ : ConnectedSpace Y.left := GeometricallyConnected.connectedSpace_of_subsingleton Y.hom
  have _ : AlgebraicGeometry.IsReduced Y.left := IsSchemeTheoreticallyDominant.isReduced s.left
  let p := (0 : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ X) ≫ s
  have _ : Nontrivial Y.left := by
    by_contra h
    have _ : Subsingleton Y.left := not_nontrivial_iff_subsingleton.mp h
    obtain ⟨T,x,hx⟩ := hne
    apply hx
    have hx' : x ≫ s = (0 : T ⟶ X) ≫ s := unique_image p _ _
    have hz : (0 : T ⟶ X) ≫ f = 0 := by simpa only [sub_self] using hf T x x
    rw [← hsi, ← Category.assoc, hx',Category.assoc,hsi,hz]
  have hs : ClosedGroup i G := image_sub i s G hG (by
    intro T x y
    rw [hsi]
    exact hf T x y)
  obtain ⟨hsm,hi⟩ := homogeneous_image i G hG hs
  by_cases h : Set.range i.left = Set.univ
  · have _ : Surjective i.left := ⟨Set.range_eq_univ.mp h⟩
    have _ : Surjective f.left := by
      rw [← hsi,Over.comp_left]
      infer_instance
    infer_instance
  obtain ⟨b,hb,hbg,hb'⟩ := image_dimension p i (hi h) g hg
  have pts (U : Over (Spec (CommRingCat.of F))) : Nonempty (U ⟶ Y) := ⟨(0 : U ⟶ X) ≫ s⟩
  exact (simple Y i inferInstance inferInstance hsm inferInstance hs pts b hb hbg hb').elim

end MerelTower
