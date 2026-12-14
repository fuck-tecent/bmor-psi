import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D2

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k A B : CommRingCat.{0}} {u : k ⟶ A} {w : k ⟶ B}

structure Axis (u : k ⟶ A) where
  τ : A ⟶ D A
  base : u ≫ τ = du u
  proj : τ ≫ fst A = 𝟙 A

namespace Axis

def pt (a : Axis u) : aff (du u) ⟶ aff u := sc a.τ a.base

lemma red_pt (a : Axis u) : red u ≫ a.pt = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (fst A) ≫ Spec.map a.τ = 𝟙 (Spec A)
  rw [← Spec.map_comp,a.proj,Spec.map_id]

def Ext (a : Axis u) (b : Axis w) (f : A ⟶ B) : Prop :=
  a.τ ≫ mapD f = f ≫ b.τ

lemma pt_ext {a : Axis u} {b : Axis w} {f : A ⟶ B} (hf : u ≫ f = w)
    (he : a.Ext b f) : extD f hf ≫ a.pt = b.pt ≫ sc f hf := by
  apply Over.OverMorphism.ext
  change Spec.map (mapD f) ≫ Spec.map a.τ = Spec.map b.τ ≫ Spec.map f
  rw [← Spec.map_comp,← Spec.map_comp,show a.τ ≫ mapD f = _ from he]

lemma exists_pt (p : aff (du u) ⟶ aff u) (hp : red u ≫ p = 𝟙 _) :
    ∃ a : Axis u, a.pt = p := by
  obtain ⟨t,ht⟩ := Spec.map_surjective p.left
  have hb : u ≫ t = du u := by
    rw [← Spec.map_inj,Spec.map_comp,ht]
    exact Over.w p
  have hr : t ≫ fst A = 𝟙 _ := by
    rw [← Spec.map_inj,Spec.map_comp,ht,Spec.map_id]
    exact congrArg (fun z : aff u ⟶ aff u => z.left) hp
  exact ⟨⟨t,hb,hr⟩,Over.OverMorphism.ext ht⟩

set_option maxHeartbeats 2000000 in
lemma extend {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] {u : k ⟶ CommRingCat.of R} {w : k ⟶ CommRingCat.of S}
    (hf : u ≫ CommRingCat.ofHom (algebraMap R S) = w) (a : Axis u) :
    ∃ b : Axis w, a.Ext b (CommRingCat.ofHom (algebraMap R S)) := by
  let f := CommRingCat.ofHom (algebraMap R S)
  let g := a.τ ≫ mapD f
  have hq : g ≫ fst (CommRingCat.of S) = f := by
    unfold g
    rw [Category.assoc,map_fst,← Category.assoc,a.proj,Category.id_comp]
  have hm : ∀ r : M, IsUnit (g.hom r) := by
    intro r
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((g ≫ fst (CommRingCat.of S)) r)
    rw [hq]
    exact IsLocalization.map_units S r
  let h : CommRingCat.of S ⟶ D (CommRingCat.of S) :=
    CommRingCat.ofHom (IsLocalization.lift hm)
  have hfg : f ≫ h = g :=
    CommRingCat.hom_ext (RingHom.ext fun r => IsLocalization.lift_eq hm r)
  have hpr : h ≫ fst (CommRingCat.of S) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext M
    have hπ : f ≫ h ≫ fst (CommRingCat.of S) = f ≫ 𝟙 _ := by
      rw [← Category.assoc,hfg,hq,Category.comp_id]
    exact congrArg CommRingCat.Hom.hom hπ
  have hbase : w ≫ h = du w := by
    change u ≫ f = w at hf
    rw [← hf,Category.assoc,hfg]
    unfold g
    rw [← Category.assoc,a.base]
    unfold du
    rw [Category.assoc,inc_map,Category.assoc]
  exact ⟨⟨h,hbase,hpr⟩,hfg.symm⟩

variable {X U Y : Over (Spec k)} {G : GroupLaw X}

lemma chart (hG : Pulls G) (d : Direction G) (j : aff u ⟶ X) [IsOpenImmersion j.left] :
    ∃ a : Axis u, a.pt ≫ j = shift d j := by
  have hred : red u ≫ shift d j = 𝟙 _ ≫ j := by rw [red_shift hG,Category.id_comp]
  obtain ⟨p,hp⟩ := op_lift j (red u) (cover A) _ _ hred
  have _ : Mono j := Over.mono_of_mono_left j
  have h : red u ≫ p = 𝟙 _ := by rw [← cancel_mono j,Category.assoc,hp,hred]
  obtain ⟨a,rfl⟩ := exists_pt p h
  exact ⟨a,hp⟩

lemma shift_pull (hG : Pulls G) (d : Direction G) {a : Axis u} {b : Axis w}
    {f : A ⟶ B} (hf : u ≫ f = w) (he : a.Ext b f) {x : aff u ⟶ X}
    (hx : a.pt ≫ x = shift d x) : b.pt ≫ sc f hf ≫ x = shift d (sc f hf ≫ x) := by
  rw [← Category.assoc,← pt_ext hf he,Category.assoc,hx,ext_shift hG]

def diff (a : Axis u) (H : GroupLaw Y) (y : aff u ⟶ Y) : aff (du u) ⟶ Y :=
  let _ := H (aff (du u))
  (a.pt ≫ y) - (lift₀ u ≫ y)

lemma red_diff (a : Axis u) (H : GroupLaw Y) (hH : Pulls H) (y : aff u ⟶ Y) :
    Infinitesimal H (a.diff H y) := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold Infinitesimal diff
  rw [pre_sub H hH,← Category.assoc,red_pt,← Category.assoc _ (lift₀ u),red_lift,sub_self]

lemma diff_pull (H : GroupLaw Y) (hH : Pulls H) {a : Axis u} {b : Axis w}
    {f : A ⟶ B} (hf : u ≫ f = w) (he : a.Ext b f) (y : aff u ⟶ Y) :
    extD f hf ≫ a.diff H y = b.diff H (sc f hf ≫ y) := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold diff
  rw [pre_sub H hH,← Category.assoc,pt_ext hf he,Category.assoc,
    ← Category.assoc _ (lift₀ u),ext_lift,Category.assoc]

lemma diff_grad (hG : Pulls G) (d : Direction G) (i : U ⟶ X) [IsOpenImmersion i.left]
    (H : GroupLaw Y) (F : U ⟶ Y) {a : Axis u} {x : aff u ⟶ U}
    (hx : a.pt ≫ x ≫ i = shift d (x ≫ i)) :
    a.diff H (x ≫ F) = grad d i H F hG x := by
  have _ : Mono i := Over.mono_of_mono_left i
  have hs : a.pt ≫ x = shifted d i hG x := by
    rw [← cancel_mono i,Category.assoc,hx,shifted_spec]
  unfold diff grad
  rw [← Category.assoc,hs]

end Axis
end
end MGPAuxMerelDifferential
