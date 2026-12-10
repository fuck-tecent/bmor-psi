import Mathlib

namespace GS1

open MvPolynomial DirectSum

section QuotGrading

variable {Rr : Type} [CommRing Rr] (𝒜' : ℕ → Submodule ℤ Rr) [GradedAlgebra 𝒜'] (I : Ideal Rr)

def qgr (i : ℕ) : Submodule ℤ (Rr ⧸ I) := (𝒜' i).map (Ideal.Quotient.mkₐ ℤ I).toLinearMap

theorem mk_mem_qgr {i : ℕ} {a : Rr} (ha : a ∈ 𝒜' i) : Ideal.Quotient.mk I a ∈ qgr 𝒜' I i :=
  Submodule.mem_map_of_mem ha

def qφ (i : ℕ) : 𝒜' i →+ qgr 𝒜' I i where
  toFun a := ⟨Ideal.Quotient.mk I a, mk_mem_qgr 𝒜' I a.2⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

instance qgr_gradedMonoid : SetLike.GradedMonoid (qgr 𝒜' I) where
  one_mem := by
    rw [← map_one (Ideal.Quotient.mk I)]
    exact mk_mem_qgr 𝒜' I SetLike.GradedOne.one_mem
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have := mk_mem_qgr 𝒜' I (SetLike.GradedMul.mul_mem ha hb)
    simpa using this

theorem qcoe_map (x : ⨁ i, 𝒜' i) :
    DirectSum.coeAddMonoidHom (qgr 𝒜' I) (DirectSum.map (qφ 𝒜' I) x) =
      Ideal.Quotient.mk I (DirectSum.coeAddMonoidHom 𝒜' x) := by
  have : (DirectSum.coeAddMonoidHom (qgr 𝒜' I)).comp (DirectSum.map (qφ 𝒜' I)) =
      (Ideal.Quotient.mk I).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom 𝒜') := by
    ext i a
    simp [qφ]
  exact DFunLike.congr_fun this x

theorem qmap_surj : Function.Surjective (DirectSum.map (qφ 𝒜' I)) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i b =>
    obtain ⟨a, ha, hb⟩ := b.2
    refine ⟨DirectSum.of _ i ⟨a, ha⟩, ?_⟩
    rw [DirectSum.map_of]
    congr 1
    ext
    simpa [qφ] using hb
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩

variable {𝒜' I}

noncomputable def qdec (q : Rr ⧸ I) : ⨁ i, qgr 𝒜' I i :=
  DirectSum.map (qφ 𝒜' I) (DirectSum.decompose 𝒜' (Function.surjInv Ideal.Quotient.mk_surjective q))

theorem qdec_mk (hI : I.IsHomogeneous 𝒜') (a : Rr) :
    qdec (Ideal.Quotient.mk I a) = DirectSum.map (qφ 𝒜' I) (DirectSum.decompose 𝒜' a) := by
  unfold qdec
  set b := Function.surjInv (Ideal.Quotient.mk_surjective (I := I)) (Ideal.Quotient.mk I a)
  have hb : Ideal.Quotient.mk I b = Ideal.Quotient.mk I a :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective _
  have hba : b - a ∈ I := Ideal.Quotient.eq.mp hb
  rw [← sub_eq_zero, ← map_sub, ← DirectSum.decompose_sub]
  ext i
  rw [DirectSum.map_apply, DirectSum.zero_apply]
  rw [ZeroMemClass.coe_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI i hba)

variable (𝒜' I) in
noncomputable def qGradedAlgebra (hI : I.IsHomogeneous 𝒜') : GradedAlgebra (qgr 𝒜' I) where
  decompose' := qdec
  left_inv q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [qdec_mk hI, qcoe_map]
    congr 1
    exact DirectSum.Decomposition.left_inv a
  right_inv y := by
    obtain ⟨x, rfl⟩ := qmap_surj 𝒜' I y
    rw [qcoe_map, qdec_mk hI]
    congr 1
    exact DirectSum.Decomposition.right_inv x

end QuotGrading

end GS1
