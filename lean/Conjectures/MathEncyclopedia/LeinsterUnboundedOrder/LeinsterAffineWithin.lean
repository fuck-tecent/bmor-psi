import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineLine

namespace SelectionLeinster

variable {V V' : Type*} [AddCommGroup V] [AddCommGroup V']
    [Module (ZMod 2) V] [Module (ZMod 2) V']

abbrev NonemptyAffineWithin (W : Submodule (ZMod 2) V) :=
  {L : NonemptyAffineSubspaces (V := V) // ∀ v ∈ L.1, v ∈ W}

def affineWithinToSubspace (W : Submodule (ZMod 2) V) (L : NonemptyAffineWithin W) :
    NonemptyAffineSubspaces (V := W) := by
  refine ⟨L.1.1.comap W.subtype.toAffineMap,?_⟩
  obtain ⟨p,hp⟩ := L.1.2
  exact ⟨⟨p,L.2 p hp⟩,hp⟩

def affineSubspaceToWithin (W : Submodule (ZMod 2) V) (L : NonemptyAffineSubspaces (V := W)) :
    NonemptyAffineWithin W := by
  refine ⟨⟨L.1.map W.subtype.toAffineMap,?_⟩,?_⟩
  · obtain ⟨p,hp⟩ := L.2
    exact ⟨p.1,p,hp,rfl⟩
  · rintro v ⟨p,hp,rfl⟩
    exact p.2

def affineWithinEquiv (W : Submodule (ZMod 2) V) :
    NonemptyAffineWithin W ≃ NonemptyAffineSubspaces (V := W) where
  toFun := affineWithinToSubspace W
  invFun := affineSubspaceToWithin W
  left_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    ext v
    constructor
    · rintro ⟨p,hp,he⟩
      change p.1=v at he
      rwa [← he]
    · intro hv
      exact ⟨⟨v,L.2 v hv⟩,hv,rfl⟩
  right_inv L := by
    apply Subtype.ext
    exact AffineSubspace.comap_map_eq_of_injective (show Function.Injective W.subtype.toAffineMap from
      Subtype.val_injective) L.1

lemma affineWithinEquiv_symm_finrank (W : Submodule (ZMod 2) V)
    (L : NonemptyAffineSubspaces (V := W)) :
    Module.finrank (ZMod 2) ((affineWithinEquiv W).symm L).1.1.direction =
      Module.finrank (ZMod 2) L.1.direction := by
  change Module.finrank (ZMod 2) (L.1.map W.subtype.toAffineMap).direction = _
  rw [AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective L.1.direction).finrank_eq.symm

def affineLinearEquiv (e : V ≃ₗ[ZMod 2] V') :
    NonemptyAffineSubspaces (V := V) ≃ NonemptyAffineSubspaces (V := V') where
  toFun L := ⟨L.1.map e.toAffineEquiv.toAffineMap,by
    obtain ⟨p,hp⟩ := L.2
    exact ⟨e p,p,hp,rfl⟩⟩
  invFun L := ⟨L.1.map e.symm.toAffineEquiv.toAffineMap,by
    obtain ⟨p,hp⟩ := L.2
    exact ⟨e.symm p,p,hp,rfl⟩⟩
  left_inv L := by
    apply Subtype.ext
    change (L.1.map e.toAffineEquiv.toAffineMap).map e.symm.toAffineEquiv.toAffineMap = L.1
    rw [AffineSubspace.map_map]
    have he : e.symm.toAffineEquiv.toAffineMap.comp e.toAffineEquiv.toAffineMap=AffineMap.id (ZMod 2) V := by
      ext p
      exact e.symm_apply_apply p
    rw [he,AffineSubspace.map_id]
  right_inv L := by
    apply Subtype.ext
    change (L.1.map e.symm.toAffineEquiv.toAffineMap).map e.toAffineEquiv.toAffineMap = L.1
    rw [AffineSubspace.map_map]
    have he : e.toAffineEquiv.toAffineMap.comp e.symm.toAffineEquiv.toAffineMap=AffineMap.id (ZMod 2) V' := by
      ext p
      exact e.apply_symm_apply p
    rw [he,AffineSubspace.map_id]

lemma affineLinearEquiv_finrank (e : V ≃ₗ[ZMod 2] V') (L : NonemptyAffineSubspaces (V := V)) :
    Module.finrank (ZMod 2) ((affineLinearEquiv e) L).1.direction = Module.finrank (ZMod 2) L.1.direction := by
  change Module.finrank (ZMod 2) (L.1.map e.toAffineEquiv.toAffineMap).direction = _
  rw [AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective L.1.direction).finrank_eq.symm

end SelectionLeinster
