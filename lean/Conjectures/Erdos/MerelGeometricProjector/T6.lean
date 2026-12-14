import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T3
import Conjectures.Erdos.MerelGeometricProjector.T5
import Conjectures.Erdos.MerelGeometricProjector.D8

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k E : Type} [Field k] [Field E] {X : Over (Spec (CommRingCat.of k))}

lemma integral_all [CharZero k] [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] (G : GroupLaw X) (hG : Pulls G) :
    IsIntegral X.left := by
  let L := AlgebraicClosure k
  let a := Spec.map (ar k L)
  have _ : Surjective a := by
    rw [surjective_iff]
    intro y
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  have _ : IsIntegral (pullback X.hom a) :=
    integral_group (Z := BC.base X a) _ (BC.pulls a G hG)
  have _ : IrreducibleSpace X.left :=
    (pullback.fst X.hom a).surjective.irreducibleSpace (pullback.fst X.hom a).continuous
  have _ := MGPAuxMPTLocalGeometry.reduced_scheme X.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _


variable {Y : Over (Spec (CommRingCat.of k))}
    {K L : Type} [Field K] [Field L]
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}

structure Frame (G : GroupLaw X) (i : Y ⟶ X) (x : aff κ ⟶ X)
    (δ : CommRingCat.of k ⟶ CommRingCat.of L) [IsIntegral (Fiber Y δ).left]
    (a : CommRingCat.of K ⟶ CommRingCat.of E) where
  ζ : aff δ ⟶ X
  v : CommRingCat.of L ⟶ CommRingCat.of E
  y : aff (δ ≫ v) ⟶ Y
  ha : κ ≫ a = δ ≫ v
  eq : let _ := G (aff (δ ≫ v))
       sc a ha ≫ x = sc v (u := δ) rfl ≫ ζ + y ≫ i
  joint : Together a v
  lift : ∀ {B : Type} [Field B] {w : CommRingCat.of k ⟶ CommRingCat.of B}
    (d : CommRingCat.of L ⟶ CommRingCat.of B) (hd : δ ≫ d = w)
    (z : aff w ⟶ Y),
      center (pair (sc d hd) z) = genericPoint (Fiber Y δ).left →
        ∃ (ρ : CommRingCat.of E ⟶ CommRingCat.of B) (hρ : (δ ≫ v) ≫ ρ = w),
          v ≫ ρ = d ∧ sc ρ hρ ≫ y = z

lemma frame_lift (δ : CommRingCat.of k ⟶ CommRingCat.of L) [IsIntegral (Fiber Y δ).left]
    {v : CommRingCat.of L ⟶ (Fiber Y δ).left.functionField}
    {p : aff (δ ≫ v) ⟶ Fiber Y δ} (hp : Generic p)
    (hs : p ≫ stem Y δ = sc v (u := δ) rfl)
    {B : Type} [Field B] {w : CommRingCat.of k ⟶ CommRingCat.of B}
    (d : CommRingCat.of L ⟶ CommRingCat.of B) (hd : δ ≫ d = w)
    (z : aff w ⟶ Y) (hz : center (pair (sc d hd) z) = genericPoint (Fiber Y δ).left) :
    ∃ (ρ : (Fiber Y δ).left.functionField ⟶ CommRingCat.of B) (hρ : (δ ≫ v) ≫ ρ = w),
      v ≫ ρ = d ∧ sc ρ hρ ≫ p ≫ coord Y δ = z := by
  obtain ⟨ρ,hρ,he⟩ := generic_factor hp _ hz
  refine ⟨ρ,hρ,?_,by rw [← Category.assoc,he,coord_pair]⟩
  have t := congrArg (fun q => q ≫ stem Y δ) he
  change (sc ρ hρ ≫ p) ≫ stem Y δ = pair (sc d hd) z ≫ stem Y δ at t
  rw [Category.assoc,hs,sc_comp,stem_pair] at t
  exact sc_ext _ _ _ _ t

variable [IsIntegral X.left]

lemma witness_generic (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X)
    (z : X.left) (hz : z ∈ candidates G i)
    {δ : CommRingCat.of k ⟶ X.left.residueField z}
    [IsIntegral (Fiber Y δ).left]
    (ζ : aff δ ⟶ X) (hζ : ζ.left = X.left.fromSpecResidueField z) :
    let _ := G (Fiber Y δ)
    (stem Y δ ≫ ζ + coord Y δ ≫ i).left (genericPoint (Fiber Y δ).left) =
      genericPoint X.left := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  obtain ⟨E,_,w,x,y,hx,h⟩ := hz
  obtain ⟨d,hd⟩ := through_residue X.left z (x - y ≫ i).left h
  rw [← hζ] at hd
  have hδ : δ ≫ d = w := by
    rw [← Spec.map_inj,Spec.map_comp]
    change Spec.map d ≫ (aff δ).hom = (aff w).hom
    rw [← Over.w ζ,← Category.assoc,hd,Over.w]
  exact meets_generic (L := X.left.residueField z) G hG i ζ x y hx (sc d hδ) (Over.OverMorphism.ext hd)

set_option maxHeartbeats 2600000 in
lemma frame_exists [CharZero k] [IsProper X.hom] [IsProper Y.hom] [Smooth Y.hom]
    [GeometricallyConnected Y.hom] (G : GroupLaw X) (hG : Pulls G)
    (H : GroupLaw Y) (hH : Pulls H) (i : Y ⟶ X) [Mono i]
    {u : CommRingCat.of k ⟶ X.left.functionField} (x : aff u ⟶ X) (hx : Generic x) :
    ∃ (L : Type) (_fL : Field L) (E : Type) (_fE : Field E)
      (δ : CommRingCat.of k ⟶ CommRingCat.of L)
      (_hi : IsIntegral (Fiber Y δ).left)
      (a : X.left.functionField ⟶ CommRingCat.of E),
      a.hom.EssFiniteType ∧
      (let _ := a.hom.toAlgebra; Algebra.IsAlgebraic X.left.functionField E) ∧
      Nonempty (Frame (K := X.left.functionField) G i x δ a) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  obtain ⟨z,hz,hm⟩ := minimal_point G H i
  let L : Type := X.left.residueField z
  obtain ⟨δ,hδ⟩ := Spec.map_surjective (X.left.fromSpecResidueField z ≫ X.hom)
  let ζ : aff δ ⟶ X := Over.homMk (X.left.fromSpecResidueField z) hδ.symm
  have hcz : CharZero L := (RingHom.charZero_iff δ.hom.injective).mp inferInstance
  let W := Fiber Y δ
  have _ : IsIntegral W.left :=
    @integral_all L inferInstance (BC.base Y (Spec.map δ)) hcz inferInstance inferInstance
      inferInstance _ (BC.pulls _ H hH)
  obtain ⟨v,p,hp,hs,hv⟩ := stem_generic Y δ
  let y := p ≫ coord Y δ
  let q := stem Y δ ≫ ζ + coord Y δ ≫ i
  have hq : (p ≫ q).left (closedPoint W.left.functionField) = genericPoint X.left := by
    change q.left (p.left (closedPoint W.left.functionField)) = _
    rw [generic_center hp]
    exact witness_generic G hG i z hz ζ rfl
  obtain ⟨a,ha,he⟩ := generic_factor (E := W.left.functionField) hx (p ≫ q) hq
  unfold q at he
  rw [pre_add G hG,← Category.assoc p _ ζ,hs] at he
  have hj : Together (K := X.left.functionField) (D₀ := L) (E := W.left.functionField) a v := by
    intro A f g h₁ h₂
    exact joint_generic (K := X.left.functionField) (L := L) G hG i ζ x hp hs a ha he f g h₁ h₂
  refine ⟨L,inferInstance,W.left.functionField,inferInstance,δ,inferInstance,a,?_,?_,
    ⟨⟨ζ,v,y,ha,he,hj,fun d hd z' => frame_lift (L := L) δ hp hs d hd z'⟩⟩⟩
  · have hv' := ess_stalk (k := L) (X := BC.base Y (Spec.map δ))
      (genericPoint W.left) v hv
    apply RingHom.EssFiniteType.of_comp u.hom
    change (u ≫ a).hom.EssFiniteType
    rw [ha]
    exact (ess_residue (X := X) z δ hδ).comp hv'
  · apply algebraic_joint (K := X.left.functionField) (D₀ := L) (E := W.left.functionField) a v hj
    refine minimal_integral (K := X.left.functionField) (E := W.left.functionField) G hG i z hm x (generic_center hx) a ha v y ?_
    have e : sc a ha ≫ x - y ≫ i = sc v (u := δ) rfl ≫ ζ := by
      rw [he]
      unfold y
      rw [Category.assoc p,add_sub_cancel_right]
    exact congrArg (fun t => t.left) e

end
end MGPAuxMerelDifferential.Trace
