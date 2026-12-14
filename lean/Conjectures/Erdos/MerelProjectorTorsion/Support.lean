import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MerelProjNorm

lemma dim_finite {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsFinite f] [Surjective f] :
    topologicalKrullDim Y = topologicalKrullDim Z := by
  let _ : PartialOrder Y := specializationOrder Y
  let _ : PartialOrder Z := specializationOrder Z
  have hmono : StrictMono f := by
    intro x y h
    refine lt_of_le_of_ne (f.continuous.specialization_monotone h.le) ?_
    intro he
    exact h.ne' ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes
      (a := y) (b := x) h.le rfl he)
  have hheight (x : Y) : Order.height x = Order.height (f x) := by
    refine Order.height_eq_of_strictMono f hmono ?_ x
    intro a b hb
    have hh : b ∈ closure ({f a} : Set Z) := specializes_iff_mem_closure.mp hb.le
    obtain ⟨y,hy,he⟩ := f.isClosedMap.specializingMap.closure_singleton_subset a hh
    refine ⟨y,lt_of_le_of_ne (specializes_iff_mem_closure.mpr hy) ?_,he⟩
    intro e
    exact hb.ne (he.symm.trans (congrArg f e))
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z))]
  refine le_antisymm (Order.krullDim_le_of_strictMono f hmono) ?_
  rw [Order.krullDim_eq_iSup_height]
  refine iSup_le fun z => ?_
  obtain ⟨x,rfl⟩ := ((surjective_iff f).mp inferInstance) z
  rw [← hheight]
  exact Order.height_le_krullDim x

lemma connected_image {S : Scheme.{0}} {X Y : Over S}
    [GeometricallyConnected X.hom] (s : X ⟶ Y) [Surjective s.left] :
    GeometricallyConnected Y.hom := by
  have _ : GeometricallyConnected (s.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun F _ x => ?_⟩
  have hp : ConnectedSpace ↥(pullback (s.left ≫ Y.hom) x) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  rw [← (pullbackRightPullbackFstIso Y.hom x s.left).hom.homeomorph.connectedSpace_iff] at hp
  exact (pullback.snd s.left (pullback.fst Y.hom x)).surjective.connectedSpace
    (pullback.snd s.left (pullback.fst Y.hom x)).continuous


lemma over_proper {S : Scheme.{0}} {X Y : Over S} [IsProper X.hom]
    [IsSeparated Y.hom] (f : X ⟶ Y) : IsProper f.left := by
  have _ : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp f.left Y.hom

lemma noeth {k : Type} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    TopologicalSpace.NoetherianSpace X.left := by
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have _ : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  infer_instance

lemma norm_proper {X Z : Scheme.{0}} (f : X ⟶ Z) [IsProper f]
    [Etale f.fromNormalization] [Surjective f] :
    IsFinite f.fromNormalization ∧ Surjective f.fromNormalization ∧
      IsProper f.toNormalization ∧ Surjective f.toNormalization := by
  have hfin : IsFinite f.fromNormalization :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨inferInstance,inferInstance⟩
  have _ : IsProper (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have hprop : IsProper f.toNormalization := IsProper.of_comp _ f.fromNormalization
  refine ⟨hfin,?_,hprop,?_⟩
  · have h : Surjective (f.toNormalization ≫ f.fromNormalization) := by
      rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
    constructor
    intro z
    obtain ⟨x,hx⟩ := (f.toNormalization ≫ f.fromNormalization).surjective z
    exact ⟨f.toNormalization x,hx⟩
  · constructor
    intro w
    have h : w ∈ closure (Set.range f.toNormalization) := f.toNormalization.denseRange w
    rw [f.toNormalization.isClosedMap.isClosed_range.closure_eq] at h
    exact h

end MerelProjNorm
