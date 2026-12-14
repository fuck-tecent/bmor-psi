import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D6
import Conjectures.Erdos.MerelGeometricProjector.Smooth

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k A : CommRingCat.{0}} {X U Y : Over (Spec k)}

def drop (u : k ⟶ A) : aff (du u) ⟶ aff (du u) := lift₀ u ≫ red u

def Preserves (G : GroupLaw X) (H : GroupLaw Y) (i : U ⟶ X) (F : U ⟶ Y)
    (u : k ⟶ A) : Prop :=
  let _ := G (aff (du u))
  let _ := H (aff (du u))
  ∀ a b : aff (du u) ⟶ U, drop u ≫ (a ≫ i - b ≫ i) = (a ≫ i - b ≫ i) →
    drop u ≫ (a ≫ F - b ≫ F) = (a ≫ F - b ≫ F)

lemma diff_vanish (G : GroupLaw X) (hG : Pulls G)
    (a : aff (du (𝟙 k)) ⟶ X) :
    let _ := G (aff (du (𝟙 k)))
    let _ := G (aff (𝟙 k))
    red (𝟙 k) ≫ (a - (drop (𝟙 k) ≫ a)) = 0 := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  dsimp only
  unfold drop
  rw [pre_sub G hG,← Category.assoc _ (lift₀ _ ≫ _),← Category.assoc,red_lift,Category.id_comp,
    sub_self]

lemma gradient_repr {G : GroupLaw X} (hG : Pulls G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (H : GroupLaw Y)
    (F : U ⟶ Y) (d : Direction G) (a : aff (du (𝟙 k)) ⟶ U)
    (hd : let _ := G (aff (du (𝟙 k))); d.v = (a ≫ i) - (drop (𝟙 k) ≫ a ≫ i)) :
    let _ := H (aff (du (𝟙 k)))
    grad d i H F hG (red (𝟙 k) ≫ a) = (a ≫ F) - (drop (𝟙 k) ≫ a ≫ F) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ := H (aff (du (𝟙 k)))
  have _ : Mono i := Over.mono_of_mono_left i
  have hbase : baseD (𝟙 k) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (mapD (𝟙 k)) = 𝟙 (Spec (D k))
    rw [show mapD (𝟙 k) = 𝟙 (D k) from CommRingCat.hom_ext
      (RingHom.ext fun _ => TrivSqZeroExt.ext rfl rfl),Spec.map_id]
  have h : shifted d i hG (red (𝟙 k) ≫ a) = a := by
    rw [← cancel_mono i,shifted_spec]
    unfold shift
    rw [hbase,Category.id_comp,hd]
    unfold drop
    simp only [Category.assoc]
    abel
  unfold grad drop
  rw [h,Category.assoc,Category.assoc]

lemma swap_eq {A : Type} [AddCommGroup A] {a b c d : A}
    (h : a - b = c - d) : a - c = b - d := by
  calc
    _ = (a - b) - (c - b) := by abel
    _ = _ := by rw [h]; abel

lemma integral_group {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {Z : Over (Spec (CommRingCat.of L))} [IsProper Z.hom] [Smooth Z.hom]
    [GeometricallyConnected Z.hom] (J : GroupLaw Z) (hJ : Pulls J) :
    IsIntegral Z.left := by
  have _ : ConnectedSpace Z.left := GeometricallyConnected.connectedSpace_of_subsingleton Z.hom
  have _ : IrreducibleSpace Z.left := MGPAuxMerelAffine.irreducible J hJ
  have _ := MGPAuxMPTLocalGeometry.reduced_scheme Z.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _

set_option maxHeartbeats 1500000 in
lemma preserves_closed {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {Z V W : Over (Spec (CommRingCat.of L))} [IsProper Z.hom] [Smooth Z.hom]
    [GeometricallyConnected Z.hom] [IsProper W.hom] (J : GroupLaw Z) (hJ : Pulls J)
    (P : GroupLaw W) (hP : Pulls P) (j : V ⟶ Z) [IsOpenImmersion j.left] (T : V ⟶ W) :
    Preserves J P j T (𝟙 (CommRingCat.of L)) := by
  have _ := integral_group J hJ
  let u := 𝟙 (CommRingCat.of L)
  let _ : ∀ R, AddCommGroup (R ⟶ Z) := J
  let _ : ∀ R, AddCommGroup (R ⟶ W) := P
  intro a b h
  let d : Direction J := ⟨(a ≫ j) - (drop u ≫ a ≫ j),diff_vanish J hJ (a ≫ j)⟩
  have hd : d.v = (b ≫ j) - (drop u ≫ b ≫ j) := by
    rw [pre_sub J hJ] at h
    change (a ≫ j) - (drop u ≫ a ≫ j) = _
    exact swap_eq h.symm
  have hr := grad_const d j T hJ hP (red u ≫ a) (red u ≫ b)
  rw [gradient_repr hJ j P T d a rfl,gradient_repr hJ j P T d b hd] at hr
  rw [pre_sub P hP]
  exact (swap_eq hr).symm

end
end MGPAuxMerelDifferential
