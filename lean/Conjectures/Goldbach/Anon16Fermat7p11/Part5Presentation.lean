import Conjectures.Goldbach.Anon16Fermat7p11.Part5Ideals

noncomputable section
namespace F711.Descent
open Polynomial
open scoped nonZeroDivisors

variable {p : K[X]}

def cls (I : Ideal (Coord p)) : Jac p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of I)

theorem cls_principal (x : Coord p) : cls (Ideal.span {x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨x,rfl⟩))

theorem cls_bot : cls (⊥ : Ideal (Coord p)) = 0 := by
  simpa using cls_principal (0 : Coord p)

theorem cls_mul {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    cls (I*J) = cls I + cls J := by
  apply sub_eq_iff_eq_add.mp
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk
    (FreeAbelianGroup.of (I*J) - FreeAbelianGroup.of J - FreeAbelianGroup.of I) = (0 : Jac p)
  rw [mul_comm I J]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Or.inl ⟨J,I,hj,hi,rfl⟩))

theorem cls_factor {I : Ideal (Coord p)} (hi : I ≠ ⊥) {x : Coord p} (hx : x ≠ 0) :
    cls (Ideal.span {x} * I) = cls I := by
  rw [cls_mul (mt Ideal.span_singleton_eq_bot.mp hx) hi, cls_principal, zero_add]

section ClassMap
variable [IsDedekindDomain (Coord p)]

theorem same_cls {I J : (Ideal (Coord p))⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    cls I.val = cls J.val := by
  obtain ⟨a,b,ha,hb,e⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  rw [← cls_factor (mem_nonZeroDivisors_iff_ne_zero.mp I.prop) ha, e,
    cls_factor (mem_nonZeroDivisors_iff_ne_zero.mp J.prop) hb]

theorem cls_surjective (X : Jac p) : ∃ I : (Ideal (Coord p))⁰, cls I.val = X := by
  have ht : cls ((1 : (Ideal (Coord p))⁰).val) = 0 := by
    simpa using cls_principal (1 : Coord p)
  have hm (I J : (Ideal (Coord p))⁰) : cls (I*J).val = cls I.val + cls J.val :=
    cls_mul (mem_nonZeroDivisors_iff_ne_zero.mp I.prop)
      (mem_nonZeroDivisors_iff_ne_zero.mp J.prop)
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective X
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact ⟨1,ht⟩
  | of I =>
    by_cases hi : I = ⊥
    · exact ⟨1,ht.trans (hi ▸ cls_bot).symm⟩
    exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩,rfl⟩
  | neg I ih =>
    obtain ⟨J,hJ⟩ := ih
    obtain ⟨T,hT⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 J)⁻¹
    refine ⟨T, ?_⟩
    change cls T.val = - (QuotientAddGroup.mk (FreeAbelianGroup.of I) : Jac p)
    rw [← hJ, eq_neg_iff_add_eq_zero, ← hm]
    exact (same_cls (I := T*J) (J := 1) (by rw [map_mul,hT,inv_mul_cancel,map_one])).trans ht
  | add x y hx hy =>
    obtain ⟨I,rfl'⟩ := hx
    obtain ⟨J,rfl''⟩ := hy
    refine ⟨I*J, ?_⟩
    rw [hm,rfl',rfl'']
    rfl

open Classical in
def idealClass (I : Ideal (Coord p)) : Additive (ClassGroup (Coord p)) :=
  if h : I ≠ 0 then Additive.ofMul (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩)
  else 0

theorem idealClass_nz (I : (Ideal (Coord p))⁰) :
    idealClass I.val = Additive.ofMul (ClassGroup.mk0 I) := by
  rw [idealClass, dite_eq_left (mem_nonZeroDivisors_iff_ne_zero.mp I.prop)]

theorem idealClass_mul {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    idealClass (I*J) = idealClass I + idealClass J := by
  let A : (Ideal (Coord p))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  let B : (Ideal (Coord p))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
  change idealClass (A*B).val = idealClass A.val + idealClass B.val
  rw [idealClass_nz (A*B),idealClass_nz A,idealClass_nz B,map_mul,ofMul_mul]

theorem idealClass_principal (x : Coord p) : idealClass (Ideal.span {x}) = 0 := by
  by_cases h : Ideal.span {x} = (0 : Ideal (Coord p))
  · rw [idealClass,dite_eq_right (not_not.mpr h)]
  rw [idealClass,dite_eq_left h,ofMul_eq_zero,ClassGroup.mk0_eq_one_iff]
  exact ⟨x,rfl⟩

def toClass : Jac p →+ Additive (ClassGroup (Coord p)) :=
  QuotientAddGroup.lift (relations p) (FreeAbelianGroup.lift idealClass) (by
    rw [relations, AddSubgroup.closure_le]
    rintro D (⟨I,J,hi,hj,rfl⟩ | ⟨a,rfl⟩)
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub,map_sub]
      simp only [FreeAbelianGroup.lift_apply_of,idealClass_mul hi hj]
      abel
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,FreeAbelianGroup.lift_apply_of,idealClass_principal])

theorem toClass_cls (I : (Ideal (Coord p))⁰) :
    toClass (cls I.val) = Additive.ofMul (ClassGroup.mk0 I) := by
  rw [cls,toClass,QuotientAddGroup.lift_mk',FreeAbelianGroup.lift_apply_of,idealClass_nz]

/-- The affine presentation agrees with the ordinary ideal class group. -/
def jacEquiv : Jac p ≃+ Additive (ClassGroup (Coord p)) :=
  AddEquiv.ofBijective toClass (by
    constructor
    · intro X Y h
      obtain ⟨I,rfl⟩ := cls_surjective X
      obtain ⟨J,rfl⟩ := cls_surjective Y
      rw [toClass_cls,toClass_cls] at h
      exact same_cls (Additive.ofMul.injective h)
    · intro c
      obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective c.toMul
      exact ⟨cls I.val,by rw [toClass_cls,hI,ofMul_toMul]⟩)

end ClassMap
end F711.Descent
end
