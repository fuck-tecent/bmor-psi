import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.Homogeneous
import Conjectures.Erdos.MerelGeometricProjector.D4
import Conjectures.Erdos.MerelGeometricProjector.D5

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section

lemma lift_range {k : CommRingCat.{0}} {X U T : Over (Spec k)}
    (i : U ⟶ X) [IsOpenImmersion i.left] (x : T ⟶ X)
    (hr : Set.range x.left ⊆ Set.range i.left) : ∃ y : T ⟶ U, y ≫ i = x := by
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hr) ?_,?_⟩
  · rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X U Y : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
    {G : GroupLaw X} {H : GroupLaw Y} (hG : Pulls G) (d : Direction G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (o : Origin H) (hH : Pulls H) (F : U ⟶ Y)
    {κ : CommRingCat.of k ⟶ X.left.functionField}

set_option maxHeartbeats 2300000 in
lemma coef_const [IsProper X.hom] [IsProper Y.hom]
    (hG : Pulls G) (hH : Pulls H) (x : aff κ ⟶ U) (hx : Generic (x ≫ i))
    (z : o.R) : ∃ a, κ a = coef d i o F hG hH x z := by
  let K := X.left.functionField
  apply closed_by_tests (K := K) κ.hom
  intro V hv
  let w := CommRingCat.ofHom (κ.hom.codRestrict V hv)
  have he : w ≫ ar V K = κ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  obtain ⟨y,hy⟩ := proper_lift (B := V) (K := K) he (x ≫ i)
  let a := y.left (IsLocalRing.closedPoint V)
  obtain ⟨W,hW,ha,hc⟩ := MGPAuxMerelAffine.normal_neighborhood G hG a
  have _ : Nonempty W := ⟨⟨a,ha⟩⟩
  obtain ⟨u,j,hf,hj,hxj⟩ := generic_chart _ hx W hW
  have _ : IsOpenImmersion j.left := by rw [hj]; infer_instance
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : IsNoetherianRing Γ(X.left,W) := IsLocallyNoetherian.component_noetherian ⟨W,hW⟩
  have _ := functionField_isFractionRing_of_isAffineOpen X.left W hW
  have _ : IsDomain Γ(X.left,W) := IsIntegral.component_integral W
  obtain ⟨t,ht⟩ := coef_chart d i o F (A := Γ(X.left,W)) (K := K) hG hH x j hf hxj z
  have hr : Set.range y.left ⊆ Set.range j.left := by
    rw [hj,hW.range_fromSpec]
    rintro _ ⟨b,rfl⟩
    exact (IsLocalRing.specializes_closedPoint (R := V) b).mem_open
      (W.isOpen.preimage y.left.continuous) ha
  obtain ⟨l,hl⟩ := lift_range j y hr
  obtain ⟨g,hg,hgl⟩ := sc_exists l
  have hg' : g ≫ ar V K = X.left.germToFunctionField W := by
    rw [← Spec.map_inj,← cancel_mono j.left,Spec.map_comp]
    have hm : (sc (ar V K) he ≫ sc g hg) ≫ j = sc (X.left.germToFunctionField W) hf ≫ j := by
      rw [Category.assoc,hgl,hl,hy,hxj]
    exact congrArg (fun r => r.left) hm
  have ht' : (g t : K) = coef d i o F hG hH x z :=
    (congrArg (fun q : Γ(X.left,W) ⟶ K => q t) hg').trans ht
  rw [← ht']
  exact (g t).property

omit [IsAlgClosed k] [CharZero k] in
set_option maxHeartbeats 1500000 in
lemma coef_point (hG : Pulls G) (hH : Pulls H)
    (x : aff κ ⟶ U) (hx : Generic (x ≫ i)) (z : o.R)
    (a : k) (ha : κ a = coef d i o F hG hH x z)
    (p : aff (𝟙 (CommRingCat.of k)) ⟶ U) :
    a = coef d i o F hG hH p z := by
  let b := (p ≫ i).left (IsLocalRing.closedPoint k)
  have hb : b ∈ i.left.opensRange := ⟨p.left (IsLocalRing.closedPoint k),rfl⟩
  obtain ⟨W,hW,hw,hs⟩ := exists_isAffineOpen_mem_and_subset hb
  have _ : Nonempty W := ⟨⟨b,hw⟩⟩
  obtain ⟨u,j,hf,hj,hxj⟩ := generic_chart _ hx W hW
  have _ : IsOpenImmersion j.left := by rw [hj]; infer_instance
  have hj' : Set.range j.left ⊆ Set.range i.left := by rw [hj,hW.range_fromSpec]; exact hs
  obtain ⟨r,hr⟩ := lift_range i j hj'
  have _ : Mono i := Over.mono_of_mono_left i
  have hx' : sc (X.left.germToFunctionField W) hf ≫ r = x := by
    rw [← cancel_mono i,Category.assoc,hr,hxj]
  have hr' : u a = coef d i o F hG hH r z := by
    apply X.left.germToFunctionField_injective W
    rw [coef_map d i o F hG hH _ hf,hx',← ha]
    exact congrArg (fun e : CommRingCat.of k ⟶ X.left.functionField => e a) hf
  have hp : Set.range (p ≫ i).left ⊆ Set.range j.left := by
    rw [hj,hW.range_fromSpec]
    rintro _ ⟨t,rfl⟩
    have h : t = IsLocalRing.closedPoint k :=
      @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
    rw [h]
    exact hw
  obtain ⟨l,hl⟩ := lift_range j (p ≫ i) hp
  obtain ⟨g,hg,hgl⟩ := sc_exists l
  have hp' : sc g hg ≫ r = p := by rw [← cancel_mono i,Category.assoc,hr,hgl,hl]
  have ht : g (u a) = a := congrArg (fun q : CommRingCat.of k ⟶ CommRingCat.of k => q a) hg
  exact ht.symm.trans ((congrArg g hr').trans (by rw [coef_map d i o F hG hH _ hg,hp']))

set_option maxHeartbeats 1300000 in
lemma grad_const [IsProper X.hom] [IsProper Y.hom] (hG : Pulls G) (hH : Pulls H)
    (p q : aff (𝟙 (CommRingCat.of k)) ⟶ U) :
    grad d i H F hG p = grad d i H F hG q := by
  have _ : Nonempty U.left := ⟨p.left (IsLocalRing.closedPoint k)⟩
  obtain ⟨κ,w,hw⟩ := generic_exists (X := X)
  obtain ⟨x,rfl⟩ := generic_lift i w hw
  obtain ⟨o⟩ := origin_exists H
  apply o.coeff_ext hH _ _ (red_grad d i H hH F hG p) (red_grad d i H hH F hG q)
  intro z
  obtain ⟨a,ha⟩ := coef_const d i o F hG hH x hw z
  exact (coef_point d i o F hG hH x hw z a ha p).symm.trans
    (coef_point d i o F hG hH x hw z a ha q)

end
end MGPAuxMerelDifferential
