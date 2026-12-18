import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyLinearCore

namespace SelectionLeinster

open scoped Matrix

variable {κ Z V : Type*} [Fintype κ] [DecidableEq κ]
  [AddCommGroup Z] [Module F₂ Z] [AddCommGroup V] [Module F₂ V]

abbrev SliceIndex (L : NonemptyAffineSubspaces (V := V)) := {v : V // v ∈ L.1}

def slicePoint (z : Z) {L : NonemptyAffineSubspaces (V := V)} (f : SliceIndex L) :
    (F₂ × Z) × V := ((1,z),f.1)

def transposeLinear : Matrix κ κ F₂ →ₗ[F₂] Matrix κ κ F₂ where
  toFun := Matrix.transpose
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

theorem familyRight_affineLine_eq_slice
    (D : ((F₂ × Z) × V) →ₗ[F₂] Matrix κ κ F₂)
    (z : Z) (L : NonemptyAffineSubspaces (V := V)) :
    familyRight D (affineLineSubspace z L) =
      LeinsterGamma.rightFamily (fun f : SliceIndex L => D (slicePoint z f)) := by
  obtain ⟨p,hp⟩ := L.2
  ext x
  simp only [familyRight,LeinsterGamma.rightFamily,Submodule.mem_iInf,
    LinearMap.mem_ker,Matrix.coe_mulVecLin]
  refine ⟨?_,?_⟩
  · intro h f
    exact h ⟨slicePoint z f,(affineLineSubspace_one_mem z L f.1).2 f.2⟩
  · intro h a
    rcases a with ⟨⟨⟨ξ,z'⟩,v⟩,ha⟩
    rcases (affineLineSubspace_mem z L ξ z' v).1 ha with ⟨rfl,hv⟩
    rcases binary_zero_or_one ξ with rfl|rfl
    · have hd := (affineHomogenized_zero_mem L v).1 hv
      have hpv : v+p ∈ L.1 := by
        simpa only [vadd_eq_add] using (AffineSubspace.vadd_mem_iff_mem_direction v hp).2 hd
      have he : (((0,(0:F₂)•z),v) : (F₂ × Z) × V) =
          ((1,z),v+p) - ((1,z),p) := by simp
      change (D (((0,(0:F₂)•z),v) : (F₂ × Z) × V)).mulVec x = 0
      rw [he,map_sub,Matrix.sub_mulVec]
      exact sub_eq_zero.mpr ((h ⟨v+p,hpv⟩).trans (h ⟨p,hp⟩).symm)
    · have hv' := (affineHomogenized_one_mem L v).1 hv
      simpa only [one_smul,slicePoint] using h ⟨v,hv'⟩

theorem familyLeft_affineLine_eq_slice
    (D : ((F₂ × Z) × V) →ₗ[F₂] Matrix κ κ F₂)
    (z : Z) (L : NonemptyAffineSubspaces (V := V)) :
    familyLeft D (affineLineSubspace z L) =
      LeinsterGamma.rightFamily (fun f : SliceIndex L => (D (slicePoint z f))ᵀ) :=
  familyRight_affineLine_eq_slice (transposeLinear.comp D) z L

variable {ZI VI : Type*}

def unitArrow : (Unit → F₂) ≃ₗ[F₂] F₂ where
  toFun f := f ()
  invFun x _ := x
  left_inv f := by funext ⟨⟩; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def splitCoords :
    (Unit ⊕ (ZI ⊕ VI) → F₂) ≃ₗ[F₂] ((F₂ × (ZI → F₂)) × (VI → F₂)) :=
  ((LinearEquiv.sumArrowLequivProdArrow Unit (ZI ⊕ VI) F₂ F₂).trans
    (unitArrow.prodCongr (LinearEquiv.sumArrowLequivProdArrow ZI VI F₂ F₂))).trans
      (LinearEquiv.prodAssoc F₂ F₂ (ZI → F₂) (VI → F₂)).symm

@[simp] theorem splitCoords_symm_head (ξ : F₂) (z : ZI → F₂) (v : VI → F₂) :
    (splitCoords.symm (((ξ,z),v))) (Sum.inl ())=ξ := rfl

@[simp] theorem splitCoords_symm_middle (ξ : F₂) (z : ZI → F₂) (v : VI → F₂) (i : ZI) :
    (splitCoords.symm (((ξ,z),v))) (Sum.inr (Sum.inl i))=z i := rfl

@[simp] theorem splitCoords_symm_last (ξ : F₂) (z : ZI → F₂) (v : VI → F₂) (i : VI) :
    (splitCoords.symm (((ξ,z),v))) (Sum.inr (Sum.inr i))=v i := rfl

end SelectionLeinster
