import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D5
import Conjectures.Erdos.MerelGeometricProjector.D8
import Conjectures.Erdos.MerelGeometricProjector.D10
import Conjectures.Erdos.MerelGeometricProjector.Pair

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section
variable {k : Type} [Field k] {Z Y : Over (Spec (CommRingCat.of k))}

lemma field_epi {L : Type} [Field L] (u : CommRingCat.of k ⟶ CommRingCat.of L) :
    Epi (Spec.map u) := by
  have _ : Surjective (Spec.map u) := by
    rw [surjective_iff]
    intro y
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  exact Flat.epi_of_flat_of_surjective _

lemma generic_dom [IsIntegral Z.left] {u : CommRingCat.of k ⟶ Z.left.functionField}
    {x : aff u ⟶ Z} (hx : Generic x) : IsDominant x.left := by
  refine ⟨?_⟩
  intro y
  have hy := specializes_iff_mem_closure.mp (genericPoint_specializes y)
  refine closure_mono ?_ hy
  apply Set.singleton_subset_iff.mpr
  exact ⟨IsLocalRing.closedPoint Z.left.functionField,by
    unfold Generic at hx
    rw [hx,Scheme.fromSpecStalk_closedPoint]⟩

def Stationary (f : Z ⟶ Y) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (v : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff (du v) ⟶ Z),
      drop v ≫ p ≫ f = p ≫ f

lemma coord_factor {K : Type} [Field K] (u : CommRingCat.of k ⟶ CommRingCat.of K)
    {R : CommRingCat.{0}} (p : R ⟶ CommRingCat.of K)
    (hp : ∀ x : R, ∃ a, u a = p x) : ∃ q : R ⟶ CommRingCat.of k, q ≫ u = p := by
  let e : k ≃+* u.hom.range := RingEquiv.ofBijective u.hom.rangeRestrict
    ⟨fun _ _ h => u.hom.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  let r := p.hom.codRestrict u.hom.range hp
  refine ⟨CommRingCat.ofHom (e.symm.toRingHom.comp r),?_⟩
  exact CommRingCat.hom_ext (RingHom.ext fun b => congrArg Subtype.val (e.apply_symm_apply (r b)))

set_option maxHeartbeats 1700000 in
lemma no_variation [CharZero k] {K : Type} [Field K]
    (u : CommRingCat.of k ⟶ CommRingCat.of K) (x : aff u ⟶ Z)
    (f : Z ⟶ Y) (hf : Stationary f) {R : CommRingCat.{0}}
    (j : Spec R ⟶ Y.left) [IsOpenImmersion j] (p : R ⟶ CommRingCat.of K)
    (hp : Spec.map p ≫ j = (x ≫ f).left) (z : R) :
    let _ := u.hom.toAlgebra; IsAlgebraic k (p z) := by
  let _ := u.hom.toAlgebra
  have _ : CharZero K := (RingHom.charZero_iff u.hom.injective).mp inferInstance
  by_contra h
  obtain ⟨a,ha⟩ := vary u (p z) h
  let L := AlgebraicClosure K
  let v := u ≫ ar K L
  let e := extD (ar K L) (u := u) rfl
  have hv : drop v ≫ e ≫ a.pt ≫ x ≫ f = e ≫ a.pt ≫ x ≫ f := by
    have H := hf L v (e ≫ a.pt ≫ x)
    simp only [Category.assoc] at H
    exact H
  have hdrop : drop v ≫ e ≫ a.pt = lift₀ v ≫ sc (ar K L) (u := u) rfl := by
    unfold drop e
    rw [Category.assoc,← Category.assoc (red v),red_ext,Category.assoc,Axis.red_pt,Category.comp_id]
  rw [← Category.assoc (drop v),← Category.assoc (drop v ≫ e),Category.assoc (drop v) e,
    hdrop] at hv
  have he : p ≫ ar K L ≫ inc (CommRingCat.of L) = p ≫ a.τ ≫ mapD (ar K L) := by
    rw [← Spec.map_inj,← cancel_mono j]
    simp only [Spec.map_comp,Category.assoc,hp]
    rw [Category.assoc] at hv
    exact congrArg (fun t => t.left) hv
  have ht := congrArg (fun q : R ⟶ D (CommRingCat.of L) =>
    (q z : TrivSqZeroExt L L).snd) he
  change (0 : L) = algebraMap K L (a.τ (p z) : TrivSqZeroExt K K).snd at ht
  rw [ha,map_one] at ht
  exact zero_ne_one ht

set_option maxHeartbeats 1400000 in
lemma point_constant [CharZero k] [IsAlgClosed k] {K : Type} [Field K]
    (u : CommRingCat.of k ⟶ CommRingCat.of K) (x : aff u ⟶ Z)
    (f : Z ⟶ Y) (hf : Stationary f) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y, PB.term (aff u) ≫ y = x ≫ f := by
  let C := Y.left.affineOpenCover
  let z := (x ≫ f).left (IsLocalRing.closedPoint K)
  let R := C.X (C.idx z)
  let j : Spec R ⟶ Y.left := C.f (C.idx z)
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  have hr : Set.range (x ≫ f).left ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    have hb : b = IsLocalRing.closedPoint K :=
      @Subsingleton.elim (PrimeSpectrum K) inferInstance _ _
    rw [hb]
    exact C.covers z
  obtain ⟨p,hp⟩ := Spec.map_surjective (IsOpenImmersion.lift j (x ≫ f).left hr)
  have h : Spec.map p ≫ j = (x ≫ f).left := by rw [hp,IsOpenImmersion.lift_fac]
  let _ := u.hom.toAlgebra
  obtain ⟨q,hq⟩ := coord_factor u p (by
    intro a
    let T := integralClosure k K
    have ha : IsIntegral k (p a) := (show IsAlgebraic k (p a) from
      no_variation u x f hf j p h a).isIntegral
    obtain ⟨b,hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := T)).2
      (⟨_,ha⟩ : T)
    exact ⟨b,congrArg Subtype.val hb⟩)
  have hqp : Spec.map u ≫ Spec.map q ≫ j = (x ≫ f).left := by
    rw [← Category.assoc,← Spec.map_comp,hq,h]
  have _ := field_epi u
  refine ⟨Over.homMk (Spec.map q ≫ j) ?_,Over.OverMorphism.ext hqp⟩
  change (Spec.map q ≫ j) ≫ Y.hom = 𝟙 _
  rw [← cancel_epi (Spec.map u),← Category.assoc,hqp,Over.w,Category.comp_id]
  rfl

lemma stationary_const [CharZero k] [IsAlgClosed k] [IsIntegral Z.left] [IsSeparated Y.hom]
    (f : Z ⟶ Y) (hf : Stationary f) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y, PB.term Z ≫ y = f := by
  obtain ⟨u,x,hx⟩ := generic_exists (X := Z)
  obtain ⟨y,hy⟩ := point_constant (K := Z.left.functionField) u x f hf
  have _ := generic_dom hx
  refine ⟨y,Over.OverMorphism.ext ?_⟩
  apply ext_of_isDominant_of_isSeparated Y.hom
    ((Over.w _).trans (Over.w _).symm) x.left
  exact congrArg (fun q => q.left) (show x ≫ PB.term Z ≫ y = x ≫ f from
    by rw [← Category.assoc,PB.term_comp,hy])

end
end MGPAuxMerelDifferential
