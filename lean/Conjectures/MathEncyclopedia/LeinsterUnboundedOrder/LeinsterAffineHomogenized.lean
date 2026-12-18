import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineSubspaces
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod

namespace SelectionLeinster

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def differenceMap (p : V) : (ZMod 2 × V) →ₗ[ZMod 2] V :=
  LinearMap.snd (ZMod 2) (ZMod 2) V - (LinearMap.fst (ZMod 2) (ZMod 2) V).smulRight p

@[simp] lemma differenceMap_apply (p : V) (x : ZMod 2 × V) :
    differenceMap p x = x.2-x.1•p := rfl

noncomputable def affineHomogenized (L : NonemptyAffineSubspaces (V := V)) :
    Submodule (ZMod 2) (ZMod 2 × V) :=
  L.1.direction.comap (differenceMap (Classical.choose L.2))

lemma affineHomogenized_one_mem (L : NonemptyAffineSubspaces (V := V)) (v : V) :
    (1,v) ∈ affineHomogenized L ↔ v ∈ L.1 := by
  let p := Classical.choose L.2
  have hp : p ∈ L.1 := Classical.choose_spec L.2
  change v-(1:ZMod 2)•p ∈ L.1.direction ↔ v ∈ L.1
  rw [one_smul]
  simpa only [vadd_eq_add,sub_add_cancel] using
    (AffineSubspace.vadd_mem_iff_mem_direction (v-p) hp).symm

lemma affineHomogenized_zero_mem (L : NonemptyAffineSubspaces (V := V)) (v : V) :
    (0,v) ∈ affineHomogenized L ↔ v ∈ L.1.direction := by
  change v-(0:ZMod 2)•Classical.choose L.2 ∈ L.1.direction ↔ _
  simp

def affineSlice (A : Submodule (ZMod 2) (ZMod 2 × V)) : AffineSubspace (ZMod 2) V where
  carrier := {v | (1,v) ∈ A}
  smul_vsub_vadd_mem' c p q r hp hq hr := by
    have h := A.add_mem (A.smul_mem c (A.sub_mem hp hq)) hr
    convert h using 1 <;> simp [vadd_eq_add,vsub_eq_sub]

lemma affineSlice_direction (A : Submodule (ZMod 2) (ZMod 2 × V))
    (hA : ∃ p : V, (1,p) ∈ A) :
    (affineSlice A).direction = A.comap (LinearMap.inr (ZMod 2) (ZMod 2) V) := by
  have hn : (affineSlice A : Set V).Nonempty := hA
  ext v
  constructor
  · intro hv
    obtain ⟨p,hp,q,hq,hv⟩ := (AffineSubspace.mem_direction_iff_eq_vsub hn v).mp hv
    have h := A.sub_mem hp hq
    change (0,v) ∈ A
    simpa only [Prod.mk_sub_mk,sub_self,vsub_eq_sub,hv] using h
  · intro hv
    obtain ⟨p,hp⟩ := hA
    have h := A.add_mem hp hv
    have hpv : p+v ∈ affineSlice A := by
      change (1,p+v) ∈ A
      simpa using h
    have hd := AffineSubspace.vsub_mem_direction hpv (show p ∈ affineSlice A from hp)
    simpa only [vsub_eq_sub,add_sub_cancel_left] using hd

lemma affineSlice_homogenized (L : NonemptyAffineSubspaces (V := V)) :
    affineSlice (affineHomogenized L)=L.1 := by
  ext v
  exact affineHomogenized_one_mem L v

lemma affineHomogenized_slice (A : Submodule (ZMod 2) (ZMod 2 × V))
    (hA : ∃ p : V, (1,p) ∈ A) : affineHomogenized ⟨affineSlice A,hA⟩=A := by
  let p := Classical.choose hA
  have hp : (1,p) ∈ A := Classical.choose_spec hA
  ext x
  change x.2-x.1•p ∈ (affineSlice A).direction ↔ x ∈ A
  rw [affineSlice_direction A hA]
  change (0,x.2-x.1•p) ∈ A ↔ x ∈ A
  constructor
  · intro hx
    have h := A.add_mem hx (A.smul_mem x.1 hp)
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,Prod.mk_add_mk,zero_add,sub_add_cancel] using h
  · intro hx
    have h := A.sub_mem hx (A.smul_mem x.1 hp)
    rcases x with ⟨ξ,v⟩
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,Prod.mk_sub_mk,sub_self] using h

noncomputable def affineHomogenizedEquiv : NonemptyAffineSubspaces (V := V) ≃
    {A : Submodule (ZMod 2) (ZMod 2 × V) // ∃ p : V, (1,p) ∈ A} where
  toFun L := ⟨affineHomogenized L,Classical.choose L.2,
    (affineHomogenized_one_mem L _).mpr (Classical.choose_spec L.2)⟩
  invFun A := ⟨affineSlice A.1,A.2⟩
  left_inv L := Subtype.ext (affineSlice_homogenized L)
  right_inv A := Subtype.ext (affineHomogenized_slice A.1 A.2)

noncomputable def affineHomogenizedLinearEquiv (L : NonemptyAffineSubspaces (V := V)) :
    affineHomogenized L ≃ₗ[ZMod 2] ZMod 2 × L.1.direction where
  toFun x := (x.1.1,⟨x.1.2-x.1.1•Classical.choose L.2,x.2⟩)
  invFun x := ⟨(x.1,x.2.1+x.1•Classical.choose L.2),by
    change x.2.1+x.1•Classical.choose L.2-x.1•Classical.choose L.2 ∈ L.1.direction
    simpa using x.2.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact sub_add_cancel _ _
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact add_sub_cancel_right _ _
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (x.1.2+y.1.2)-(x.1.1+y.1.1)•Classical.choose L.2 =
        (x.1.2-x.1.1•Classical.choose L.2)+(y.1.2-y.1.1•Classical.choose L.2)
      simp [add_smul]
      abel
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change c•x.1.2-(c*x.1.1)•Classical.choose L.2 = c•(x.1.2-x.1.1•Classical.choose L.2)
      simp [smul_sub,smul_smul]

theorem finrank_affineHomogenized [FiniteDimensional (ZMod 2) V]
    (L : NonemptyAffineSubspaces (V := V)) :
    Module.finrank (ZMod 2) (affineHomogenized L)=Module.finrank (ZMod 2) L.1.direction+1 := by
  rw [(affineHomogenizedLinearEquiv L).finrank_eq,Module.finrank_prod]
  simp [add_comm]

end SelectionLeinster
