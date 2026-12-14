import Mathlib.Algebra.Ring.Subgroup
import Mathlib.Algebra.Ring.Subring.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Ring/Subgroup.lean
-/

section

open scoped Pointwise


variable {R : Type*} [NonUnitalNonAssocRing R]




 
theorem AddSubgroup.closure_mul_closure (S T : Set R) :
    AddSubgroup.closure S * AddSubgroup.closure T = AddSubgroup.closure (S * T) := by
  apply AddSubgroup.toAddSubmonoid_injective
  simp only [AddSubgroup.mul_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid,
    AddSubmonoid.closure_union, AddSubmonoid.closure_neg,
    AddSubmonoid.sup_mul, AddSubmonoid.mul_sup, AddSubmonoid.closure_mul_closure,
    neg_mul, mul_neg, AddSubmonoid.neg_sup, neg_neg, sup_idem, sup_comm]


 
theorem TauCeti.AddSubgroup.mul_mem_closure_of_mul_mem {R : Type*} [NonUnitalNonAssocRing R] {s : Set R}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ AddSubgroup.closure s) {x y : R}
    (hx : x ∈ AddSubgroup.closure s) (hy : y ∈ AddSubgroup.closure s) :
    x * y ∈ AddSubgroup.closure s := by
  induction hx, hy using AddSubgroup.closure_induction₂ with
  | mem x y hx hy => exact hs x hx y hy
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => simpa [add_mul] using AddSubgroup.add_mem _ hx hy
  | add_right _ _ _ _ _ _ hx hy => simpa [mul_add] using AddSubgroup.add_mem _ hx hy
  | neg_left _ _ _ _ hx => simpa [neg_mul] using AddSubgroup.neg_mem _ hx
  | neg_right _ _ _ _ hx => simpa [mul_neg] using AddSubgroup.neg_mem _ hx


 
theorem Subring.toAddSubgroup_closure_of_one_mem_of_mul_mem {R : Type*} [NonAssocRing R]
    {s : Set R}
    (h1 : (1 : R) ∈ AddSubgroup.closure s)
    (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ AddSubgroup.closure s) :
    (Subring.closure s).toAddSubgroup = AddSubgroup.closure s := by
  refine le_antisymm (fun x hx => ?_) ((AddSubgroup.closure_le _).2 fun x hx => ?_)
  · rw [Subring.mem_toAddSubgroup] at hx
    induction hx using Subring.closure_induction with
    | mem x hx => exact AddSubgroup.subset_closure hx
    | zero => exact zero_mem _
    | one => exact h1
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | neg _ _ hx => exact neg_mem hx
    | mul _ _ _ _ hx hy => exact TauCeti.AddSubgroup.mul_mem_closure_of_mul_mem hmul hx hy
  · exact Subring.mem_toAddSubgroup.2 (Subring.subset_closure hx)



 
theorem Subring.toAddSubgroup_sup_eq_mul {R : Type*} [Ring R] (S T : Subring R)
    (hcomm : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    (S ⊔ T).toAddSubgroup = S.toAddSubgroup * T.toAddSubgroup := by
  have hclosure : Subring.closure ((S : Set R) * (T : Set R)) = S ⊔ T := by
    refine le_antisymm (Subring.closure_le.2 ?_) (sup_le ?_ ?_)
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      have hS : S ≤ S ⊔ T := le_sup_left
      have hT : T ≤ S ⊔ T := le_sup_right
      exact (S ⊔ T).mul_mem (hS hs) (hT ht)
    · intro s hs
      exact Subring.subset_closure ⟨s, hs, 1, T.one_mem, mul_one s⟩
    · intro t ht
      exact Subring.subset_closure ⟨1, S.one_mem, t, ht, one_mul t⟩
  rw [← hclosure, ← AddSubgroup.closure_eq S.toAddSubgroup,
    ← AddSubgroup.closure_eq T.toAddSubgroup, AddSubgroup.closure_mul_closure]
  apply Subring.toAddSubgroup_closure_of_one_mem_of_mul_mem
  · exact AddSubgroup.subset_closure ⟨1, S.one_mem, 1, T.one_mem, one_mul 1⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨s * s', S.mul_mem hs hs', t * t', T.mul_mem ht ht', ?_⟩
    calc
      (s * s') * (t * t') = s * (s' * t) * t' := by simp only [mul_assoc]
      _ = s * (t * s') * t' := by rw [(hcomm s' hs' t ht).eq]
      _ = (s * t) * (s' * t') := by simp only [mul_assoc]



 
def AddSubgroup.multiplierRing {R : Type*} [Ring R] (W : AddSubgroup R) : Subring R := {
  carrier := {x | ∀ z ∈ W, x * z ∈ W}, add_mem' := fun hx hy z hz => by
    rw [add_mul]
    exact add_mem (hx z hz) (hy z hz)
  one_mem' z hz := by rwa [one_mul]
  mul_mem' hx hy z hz := by
    rw [mul_assoc]
    exact hx _ (hy z hz)
  zero_mem' z _ := by
    rw [zero_mul]
    exact zero_mem W
  neg_mem' hx z hz := by
    rw [neg_mul]
    exact neg_mem (hx z hz)
}

@[simp]
theorem AddSubgroup.mem_multiplierRing {R : Type*} [Ring R] {W : AddSubgroup R} {x : R} :
    x ∈ W.multiplierRing ↔ ∀ z ∈ W, x * z ∈ W :=
  Iff.rfl



 
theorem Subring.toAddSubgroup_closure_eq_of_one_mem_of_subset_of_left_mul_mem
    {R : Type*} [Ring R] {s t : Set R}
    (h1 : (1 : R) ∈ AddSubgroup.closure t) (ht : t ⊆ Subring.closure s)
    (hmul : ∀ x ∈ s, ∀ y ∈ t, x * y ∈ AddSubgroup.closure t) :
    (Subring.closure s).toAddSubgroup = AddSubgroup.closure t := by
  have hstable {x y : R} (hx : x ∈ s) (hy : y ∈ AddSubgroup.closure t) :
      x * y ∈ AddSubgroup.closure t := by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact hmul x hx y hy
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using add_mem hy hz
    | neg y _ hy => simpa only [mul_neg] using neg_mem hy
  have hle : Subring.closure s ≤ (AddSubgroup.closure t).multiplierRing :=
    Subring.closure_le.2 fun _ hx => AddSubgroup.mem_multiplierRing.2 fun _ hy => hstable hx hy
  refine le_antisymm (fun x hx => ?_)
    ((AddSubgroup.closure_le _).2 fun _ hx => Subring.mem_toAddSubgroup.2 (ht hx))
  simpa only [mul_one] using AddSubgroup.mem_multiplierRing.mp (hle hx) 1 h1

