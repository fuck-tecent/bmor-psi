import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.Chart
import Conjectures.Erdos.MerelGeometricProjector.Group

namespace MGPAuxMerelAffine

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}

lemma transitive [LocallyOfFiniteType X.hom] (G : GroupLaw X) (hG : Pulls G)
    (x y : X.left) (hx : x ∈ closedPoints X.left) (hy : y ∈ closedPoints X.left) :
    ∃ u : X.left ≅ X.left, u.hom x = y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let S := Spec (CommRingCat.of k)
  let P := Over.mk (𝟙 S)
  let a : P ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp _ _ _)
  let b : P ⟶ X := Over.homMk (pointOfClosedPoint X.hom y hy) (pointOfClosedPoint_comp _ _ _)
  let p : X ⟶ P := Over.homMk X.hom (Category.comp_id _)
  let u : X ⟶ X := (p ≫ a + p ≫ b) - 𝟙 X
  have step (T : Over S) (z : T ⟶ X) :
      z ≫ u = ((z ≫ p) ≫ a + (z ≫ p) ≫ b) - z := by
    unfold u
    rw [pre_sub G hG,pre_add G hG,Category.comp_id,Category.assoc,Category.assoc]
  have up : u ≫ p = p := Over.OverMorphism.ext (Over.w u)
  have uu : u ≫ u = 𝟙 X := by
    rw [step,up]
    unfold u
    abel
  have ap : a ≫ p = 𝟙 P := Over.OverMorphism.ext (Over.w a)
  have au : a ≫ u = b := by rw [step,ap,Category.id_comp,Category.id_comp]; abel
  have hu : u.left ≫ u.left = 𝟙 _ := congrArg (fun f => f.left) uu
  refine ⟨⟨u.left,u.left,hu,hu⟩,?_⟩
  have hw : pointOfClosedPoint X.hom x hx ≫ u.left = pointOfClosedPoint X.hom y hy :=
    congrArg (fun f => f.left) au
  have h := congrArg (fun f : Spec (CommRingCat.of k) ⟶ X.left =>
    f (IsLocalRing.closedPoint k)) hw
  change u.left (pointOfClosedPoint X.hom x hx (IsLocalRing.closedPoint k)) =
    pointOfClosedPoint X.hom y hy (IsLocalRing.closedPoint k) at h
  have hx' := pointOfClosedPoint_apply X.hom x hx (IsLocalRing.closedPoint k)
  have hy' := pointOfClosedPoint_apply X.hom y hy (IsLocalRing.closedPoint k)
  exact (congrArg (fun z => u.left z) hx'.symm).trans (h.trans hy')

lemma irreducible [ConnectedSpace X.left] [IsProper X.hom] (G : GroupLaw X)
    (hG : Pulls G) : IrreducibleSpace X.left := by
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have _ : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  let z : X.left := Classical.arbitrary X.left
  let I := irreducibleComponent z
  have hI : IsPreirreducible I := isIrreducible_irreducibleComponent.2
  have hc : IsClosed I := isClosed_irreducibleComponent
  obtain ⟨W,hw,hn,hwi⟩ := TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    I (irreducibleComponent_mem_irreducibleComponents z)
  have hi : (interior I).Nonempty := hn.mono (interior_maximal hwi hw)
  have hu : I = Set.univ := by
    by_contra he
    have hf : (frontier I).Nonempty := nonempty_frontier_iff.mpr ⟨hi.mono interior_subset,he⟩
    obtain ⟨a,ha,hac⟩ := nonempty_inter_closedPoints hf isClosed_frontier.isLocallyClosed
    obtain ⟨b,hb,hbc⟩ := nonempty_inter_closedPoints hi isOpen_interior.isLocallyClosed
    obtain ⟨u,hu⟩ := transitive G hG a b hac hbc
    let T := u.hom ⁻¹' interior I
    have hT : IsPreirreducible T := hI.interior.preimage u.hom.isOpenEmbedding
    have ho : IsOpen T := isOpen_interior.preimage u.hom.continuous
    have hat : a ∈ T := by rw [Set.mem_preimage,hu]; exact hb
    rw [frontier,hc.closure_eq] at ha
    have hint : (T ∩ interior I).Nonempty :=
      hI T (interior I) ho isOpen_interior ⟨a,ha.1,hat⟩ ⟨b,interior_subset hb,hb⟩ |>.mono
        Set.inter_subset_right
    have hti : T ⊆ I := (subset_closure_inter_of_isPreirreducible_of_isOpen
      hT isOpen_interior hint).trans (closure_minimal (Set.inter_subset_right.trans interior_subset) hc)
    exact ha.2 (interior_maximal hti ho hat)
  exact { isPreirreducible_univ := hu ▸ hI, toNonempty := inferInstance }

lemma normal_neighborhood [CharZero k] [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (G : GroupLaw X) (hG : Pulls G) (x : X.left) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ IsIntegrallyClosed Γ(X.left, U) := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨B,d,n,j,hj⟩ := normal_chart X.hom
  have hne : (Set.range j).Nonempty := Set.range_nonempty j
  obtain ⟨a,⟨z,hz⟩,ha⟩ := nonempty_inter_closedPoints hne j.opensRange.2.isLocallyClosed
  have hcl : (closure {x}).Nonempty := ⟨x,subset_closure rfl⟩
  obtain ⟨b,hb,hcb⟩ := nonempty_inter_closedPoints hcl isClosed_closure.isLocallyClosed
  obtain ⟨u,hu⟩ := transitive G hG a b ha hcb
  let f := j ≫ u.hom
  have hbf : b ∈ f.opensRange := ⟨z,(congrArg (fun t => u.hom t) hz).trans hu⟩
  have hxf : x ∈ f.opensRange :=
    (specializes_iff_mem_closure.mpr hb).mem_open f.opensRange.2 hbf
  let e := (Scheme.ΓSpecIso B).symm ≪≫ IsOpenImmersion.ΓIsoTop f
  exact ⟨f.opensRange,isAffineOpen_opensRange f,hxf,
    IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv⟩

end MGPAuxMerelAffine
