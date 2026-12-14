import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T11
import Conjectures.Erdos.MerelGeometricProjector.T12

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {k K L E Ω B : Type} [Field k] [Field K] [Field L] [Field E] [Field Ω] [Field B]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    {G : GroupLaw X} {H : GroupLaw Y} {i : Y ⟶ X} {x : aff κ ⟶ X}
    [IsIntegral (Fiber Y δ).left]

lemma generic_above {u : CommRingCat.of k ⟶ CommRingCat.of Ω}
    [IsIntegral (Fiber Y u).left] :
    ∃ (B : Type) (_fB : Field B) (_ : IsAlgClosed B)
      (w : CommRingCat.of Ω ⟶ CommRingCat.of B) (p : aff (u ≫ w) ⟶ Fiber Y u),
      center p = genericPoint (Fiber Y u).left ∧ p ≫ stem Y u = sc w (u := u) rfl := by
  obtain ⟨v,q,hq,hs,_⟩ := stem_generic Y u
  let A := (Fiber Y u).left.functionField
  let L := AlgebraicClosure A
  let l := ar A L
  let b := sc l (u := u ≫ v) (v := u ≫ v ≫ l) (Category.assoc _ _ _)
  refine ⟨L,inferInstance,inferInstance,v ≫ l,b ≫ q,
    (field_center (K := A) (S := L) l (Category.assoc _ _ _) q).trans (generic_center hq),?_⟩
  rw [Category.assoc b,hs]
  exact sc_comp ..

lemma transitive_alg {C : Type} [Field C] [Algebra E C] [Algebra.IsAlgebraic E C]
    (a : CommRingCat.of K ⟶ CommRingCat.of E)
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E) :
    let _ := (a ≫ ar E C).hom.toAlgebra
    Algebra.IsAlgebraic K C := by
  let _ := a.hom.toAlgebra
  let _ := (a ≫ ar E C).hom.toAlgebra
  have _ : Algebra.IsAlgebraic K E := ha
  have _ : IsScalarTower K E C :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.trans K E _

set_option maxHeartbeats 2500000 in
lemma Frame.obtain_relation [CharZero K] [IsProper Y.hom] [Smooth Y.hom]
    [GeometricallyConnected Y.hom] [IsIntegral Y.left] [Mono x.left]
    (F : Frame G i x δ a)
    (hG : Pulls G) (hH : Pulls H) (hi : Linear H G i)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hfin : a.hom.EssFiniteType) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (r : aff κ ⟶ Y), Relation G H i x r n := by
  classical
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let Ω := AlgebraicClosure E
  let s := a ≫ ar E Ω
  let u := κ ≫ s
  have hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω :=
    transitive_alg (C := Ω) a halg
  have _ : Finite (Emb a s) := emb_finite halg hfin s
  let _ : Fintype (Emb a s) := Fintype.ofFinite _
  have _ : Nonempty (Emb a s) := ⟨⟨ar E Ω,rfl⟩⟩
  obtain ⟨r,hr⟩ := trace_descend H hH F.ha F.y halg hs
  have _ : CharZero Ω := (RingHom.charZero_iff s.hom.injective).mp inferInstance
  have _ : IsIntegral (Fiber Y u).left :=
    integral_group (Z := BC.base Y (Spec.map u)) _ (BC.pulls _ H hH)
  obtain ⟨B,_,_,w,p,hp,he⟩ := generic_above (Y := Y) (u := u)
  obtain ⟨c,hc,hc'⟩ := F.trace_move hG hH hi halg hs r hr p hp he
  have _ : Surjective (Spec.map u) := by
    rw [surjective_iff]
    intro z
    exact ⟨IsLocalRing.closedPoint Ω,Subsingleton.elim _ _⟩
  refine ⟨Fintype.card (Emb a s),Fintype.card_pos,r,B,inferInstance,u ≫ w,
    sc w (u := u) rfl ≫ sc s (u := κ) rfl,c,p ≫ coord Y u,?_,hc,hc'⟩
  exact project_generic p hp _ (inferInstanceAs (Surjective (pullback.fst Y.hom (Spec.map u))))

end
end MGPAuxMerelDifferential.Trace
