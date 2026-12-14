import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D1

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {k A B C : CommRingCat.{0}} {Y : Over (Spec k)} {H : GroupLaw Y}

structure Origin (H : GroupLaw Y) where
  R : CommRingCat.{0}
  j : Spec R ⟶ Y.left
  hj : IsOpenImmersion j
  e : R ⟶ k
  he : let _ := H (aff (𝟙 k)); Spec.map e ≫ j = (0 : aff (𝟙 k) ⟶ Y).left

lemma origin_exists {k : Type} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    (H : GroupLaw Y) : Nonempty (Origin H) := by
  let q := aff (𝟙 (CommRingCat.of k))
  let _ := H q
  let z := (0 : q ⟶ Y).left
  let U := Y.left.affineOpenCover
  let a := U.idx (z (IsLocalRing.closedPoint k))
  let B := U.X a
  let j : Spec B ⟶ Y.left := U.f a
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  have h : Set.range z ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    have hb : b = IsLocalRing.closedPoint k :=
      @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
    rw [hb]
    exact U.covers _
  obtain ⟨e,he⟩ := Spec.map_surjective (IsOpenImmersion.lift j z h)
  exact ⟨⟨B,j,hj,e,by rw [he]; exact IsOpenImmersion.lift_fac ..⟩⟩

variable {u : k ⟶ A} {w : k ⟶ B}

def Infinitesimal (H : GroupLaw Y) (y : aff (du u) ⟶ Y) : Prop :=
  let _ := H (aff u)
  red u ≫ y = 0

namespace Origin

variable (o : Origin H) (hH : Pulls H)

lemma repr (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) (hH : Pulls H) :
    ∃ a : o.R ⟶ D A, Spec.map a ≫ o.j = y.left := by
  let _ := H (aff u)
  let _ := H (aff (𝟙 k))
  have h0 : Spec.map (o.e ≫ u) ≫ o.j = (0 : aff u ⟶ Y).left := by
    rw [Spec.map_comp,Category.assoc,o.he]
    exact congrArg (fun t => t.left) (pre_zero H hH (sc u (Category.id_comp u)))
  have _ := o.hj
  have hs : Set.range y.left ⊆ Set.range o.j := by
    apply (range_sc y).trans
    change red u ≫ y = 0 at hy
    rw [hy,← h0]
    rintro _ ⟨x,rfl⟩
    exact ⟨Spec.map (o.e ≫ u) x,rfl⟩
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift o.j y.left hs)
  exact ⟨a,by rw [ha,IsOpenImmersion.lift_fac]⟩

def read (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) : o.R ⟶ D A :=
  Classical.choose (o.repr y hy hH)

lemma spec (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) :
    Spec.map (o.read hH y hy) ≫ o.j = y.left := Classical.choose_spec (o.repr y hy hH)

lemma read_map (hH : Pulls H) (f : A ⟶ B) (hf : u ≫ f = w) (y : aff (du u) ⟶ Y)
    (hy : Infinitesimal H y) (z : aff (du w) ⟶ Y) (hz : Infinitesimal H z)
    (he : extD f hf ≫ y = z) : o.read hH y hy ≫ mapD f = o.read hH z hz := by
  have _ := o.hj
  rw [← Spec.map_inj,← cancel_mono o.j,Spec.map_comp,Category.assoc,spec,spec]
  exact congrArg (fun t => t.left) he

lemma read_mod (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) :
    o.read hH y hy ≫ fst A = o.e ≫ u := by
  let _ := H (aff u)
  let _ := H (aff (𝟙 k))
  have _ := o.hj
  rw [← Spec.map_inj,← cancel_mono o.j,Spec.map_comp,Category.assoc,spec,
    Spec.map_comp,Category.assoc,o.he]
  exact congrArg (fun t => t.left) (show red u ≫ y =
    sc u (Category.id_comp u) ≫ (0 : aff (𝟙 k) ⟶ Y) from
      Eq.trans hy (pre_zero H hH (sc u (Category.id_comp u))).symm)

def coeff (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y)
    (a : o.R) : A := (o.read hH y hy a : TrivSqZeroExt A A).snd

lemma coeff_map (hH : Pulls H) (f : A ⟶ B) (hf : u ≫ f = w) (y : aff (du u) ⟶ Y)
    (hy : Infinitesimal H y) (z : aff (du w) ⟶ Y) (hz : Infinitesimal H z)
    (he : extD f hf ≫ y = z) (a : o.R) :
    f (o.coeff hH y hy a) = o.coeff hH z hz a :=
  congrArg (fun t : o.R ⟶ D B => (t a : TrivSqZeroExt B B).snd)
    (o.read_map hH f hf y hy z hz he)

lemma coeff_ext (hH : Pulls H) (y z : aff (du u) ⟶ Y) (hy : Infinitesimal H y)
    (hz : Infinitesimal H z) (h : ∀ a, o.coeff hH y hy a = o.coeff hH z hz a) : y = z := by
  have he : o.read hH y hy = o.read hH z hz := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => TrivSqZeroExt.ext ?_ (h a))
    exact congrArg (fun t : o.R ⟶ A => t a)
      ((o.read_mod hH y hy).trans (o.read_mod hH z hz).symm)
  apply Over.OverMorphism.ext
  rw [← o.spec hH y hy,← o.spec hH z hz,he]

end Origin
end
end MGPAuxMerelDifferential
