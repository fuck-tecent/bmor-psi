import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D0
import Conjectures.Erdos.MerelGeometricProjector.Group

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm
open TopologicalSpace

noncomputable section

lemma integral_by_tests {K : Type} [Field K] (R : Subring K) (z : K)
    (h : ∀ V : ValuationSubring K, R ≤ V.toSubring → z ∈ V) : IsIntegral R z := by
  have hz : z ∈ ⨅ V : {V : ValuationSubring K // (R : Set K) ⊆ V.toSubring},
      V.1.toSubring := Subring.mem_iInf.mpr fun V => h V.1 V.2
  rw [iInf_valuationSubring_superset,Subring.closure_eq] at hz
  exact hz

lemma closed_by_tests {k K : Type} [Field k] [IsAlgClosed k] [Field K] (u : k →+* K) (z : K)
    (h : ∀ V : ValuationSubring K, (∀ x : k, u x ∈ V) → z ∈ V) : ∃ a, u a = z := by
  have hi : IsIntegral u.range z := integral_by_tests _ _ fun V hV =>
    h V fun x => hV ⟨x,rfl⟩
  let _ := u.toAlgebra
  let e : k ≃+* u.range := RingEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ h => u.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  have hj : IsIntegral k z := (e.isIntegral_iff (S := K) (RingHom.ext fun _ => rfl) z).mpr hi
  let T := integralClosure k K
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := T)).2
    (⟨z,hj⟩ : T)
  exact ⟨a,congrArg Subtype.val ha⟩

variable {k : CommRingCat.{0}} {X U : Over (Spec k)} [IsIntegral X.left]

def Generic {κ : k ⟶ X.left.functionField} (x : aff κ ⟶ X) : Prop :=
  x.left = X.left.fromSpecStalk (genericPoint X.left)

lemma generic_exists :
    ∃ (κ : k ⟶ X.left.functionField) (x : aff κ ⟶ X), Generic x := by
  let x := X.left.fromSpecStalk (genericPoint X.left)
  obtain ⟨κ,hκ⟩ := Spec.map_surjective (x ≫ X.hom)
  exact ⟨κ,Over.homMk x hκ.symm,rfl⟩

lemma generic_lift (i : U ⟶ X) [IsOpenImmersion i.left] [Nonempty U.left]
    {κ : k ⟶ X.left.functionField} (x : aff κ ⟶ X) (hx : Generic x) :
    ∃ y : aff κ ⟶ U, y ≫ i = x := by
  have hr : Set.range x.left ⊆ Set.range i.left := by
    rintro _ ⟨a,rfl⟩
    have ha : a = IsLocalRing.closedPoint (X.left.functionField) :=
      @Subsingleton.elim (PrimeSpectrum X.left.functionField) inferInstance _ _
    unfold Generic at hx
    rw [ha,hx,Scheme.fromSpecStalk_closedPoint]
    exact ((genericPoint_spec X.left).mem_open_set_iff i.left.isOpenMap.isOpen_range).mpr
      (by simpa using Set.range_nonempty i.left)
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hr) ?_,?_⟩
  · rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

lemma sc_exists {A B : CommRingCat.{0}} {u : k ⟶ A} {w : k ⟶ B}
    (p : aff w ⟶ aff u) : ∃ (f : A ⟶ B) (hf : u ≫ f = w), sc f hf = p := by
  obtain ⟨f,hf⟩ := Spec.map_surjective p.left
  refine ⟨f,?_,Over.OverMorphism.ext hf⟩
  rw [← Spec.map_inj,Spec.map_comp,hf]
  exact Over.w p

lemma generic_chart {κ : k ⟶ X.left.functionField}
    (x : aff κ ⟶ X) (hx : Generic x) (W : X.left.Opens) (hW : IsAffineOpen W)
    [Nonempty W] :
    ∃ (u : k ⟶ Γ(X.left,W)) (j : aff u ⟶ X) (hf : u ≫ X.left.germToFunctionField W = κ),
      j.left = hW.fromSpec ∧ sc (X.left.germToFunctionField W) hf ≫ j = x := by
  have ha : genericPoint X.left ∈ W :=
    ((genericPoint_spec X.left).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
  have h : Spec.map (X.left.germToFunctionField W) ≫ hW.fromSpec = x.left :=
    (hW.fromSpecStalk_eq_fromSpecStalk ha).trans (Eq.symm hx)
  obtain ⟨u,hu⟩ := Spec.map_surjective (hW.fromSpec ≫ X.hom)
  refine ⟨u,Over.homMk hW.fromSpec hu.symm,?_,rfl,Over.OverMorphism.ext h⟩
  rw [← Spec.map_inj,Spec.map_comp,hu,← Category.assoc,h]
  exact Over.w x

end
end MGPAuxMerelDifferential
