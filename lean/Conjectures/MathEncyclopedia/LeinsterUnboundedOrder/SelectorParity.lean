import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorInput

namespace LeinsterSelector
open BigOperators
variable {k b I T U : ℕ}

abbrev Digits (k b I T : ℕ) := F₂ → Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂

def qFirst (z : Input k b I T U) : F₂ := ∑ d, if d.val=0 then q z d else 0

def rangeGate (z : Input k b I T U) : F₂ := 1+p z (Fin.last k)*(1+qFirst z)

def tupleGate (z : Input k b I T U) : F₂ :=
  oneHotIndicator (List.ofFn (p z))*oneHotIndicator (List.ofFn (q z))*
    oneHotIndicator (List.ofFn (v z))*oneHotIndicator (List.ofFn (w z))

def baseParity (e : Digits k b I T) (η : F₂) (z : Input k b I T U) : F₂ :=
  (k:F₂)+(∑ l, lam z l)+digitValue (e η) (p z) (q z) (v z) (w z)

def tau (e : Digits k b I T) (η : F₂) (z : Input k b I T U) : F₂ :=
  baseParity e η z*tupleGate z*rangeGate z*tailGate (zeta z) (w z)*
    zeroGate (unused z)*(1+gamma z+η)

theorem qFirst_basis (z : Input k b I T U) (d : Fin b) (hq : q z=basis d) :
    qFirst z=if d.val=0 then 1 else 0 := by
  simp only [qFirst,hq,basis,Pi.single_apply]
  have he : ∀ x : Fin b,
      (if x.val=0 then if x=d then (1:F₂) else 0 else 0)=
        if x=d then (if d.val=0 then 1 else 0) else 0 := by
    intro x
    by_cases hx : x=d
    · subst x; simp
    · simp [hx]
  simp_rw [he]
  simp

theorem index_valid_iff (a : Fin (k+1)) (d : Fin b) :
    a.val*b+d.val ≤ k*b ↔ a≠Fin.last k ∨ d.val=0 := by
  have ha : a.val ≤ k := by have := a.isLt; omega
  have hd := d.isLt
  have halast : a=Fin.last k ↔ a.val=k := by simp [Fin.ext_iff]
  constructor
  · intro h
    by_cases he : a=Fin.last k
    · right
      have hv := halast.mp he
      rw [hv] at h
      omega
    · exact Or.inl he
  · rintro (he | he)
    · have hv : a.val < k := by
        by_contra hn
        exact he (halast.mpr (by omega))
      nlinarith
    · simp [he]
      exact Nat.mul_le_mul_right b ha

open scoped Classical in
theorem rangeGate_basis (z : Input k b I T U) (a : Fin (k+1)) (d : Fin b)
    (hp : p z=basis a) (hq : q z=basis d) :
    rangeGate z=if a.val*b+d.val ≤ k*b then 1 else 0 := by
  rw [rangeGate,qFirst_basis z d hq]
  simp only [index_valid_iff]
  by_cases ha : a=Fin.last k
  · by_cases hd : d.val=0 <;> simp [hp,basis,Pi.single_apply,ha,hd,show (1+1:F₂)=0 by decide]
  · simp [hp,basis,Pi.single_apply,ha,Ne.symm ha]

theorem tupleGate_basis (z : Input k b I T U) (a : Fin (k+1)) (d : Fin b)
    (i : Fin (I+1)) (t : Fin T) (hp : p z=basis a) (hq : q z=basis d)
    (hv : v z=basis i) (hw : w z=basis t) : tupleGate z=1 := by
  simp only [tupleGate,hp,hq,hv,hw,oneHotIndicator_basis,one_mul]

open scoped Classical in
theorem tau_selected (e : Digits k b I T) (η : F₂) (z : Input k b I T U)
    (a : Fin (k+1)) (d : Fin b) (i : Fin (I+1)) (t : Fin T)
    (hp : p z=basis a) (hq : q z=basis d) (hv : v z=basis i) (hw : w z=basis t) :
    tau e η z=
      if a.val*b+d.val ≤ k*b ∧ TailZero (zeta z) t ∧ (∀ u,unused z u=0) ∧ gamma z=η
      then (k:F₂)+(∑ l,lam z l)+e η a d i t else 0 := by
  rw [tau,tupleGate_basis z a d i t hp hq hv hw,rangeGate_basis z a d hp hq,
    hw,tailGate_basis,zeroGate_eq,gammaGate]
  have hb : baseParity e η z=(k:F₂)+(∑ l,lam z l)+e η a d i t := by
    simp only [baseParity,hp,hq,hv,hw,digitValue_basis]
  rw [hb]
  split_ifs <;> simp_all

end LeinsterSelector


namespace LeinsterSelector
open BigOperators
variable {k b I T U : ℕ}

open scoped Classical in
theorem tau_zero_invalid (e : Digits k b I T) (η : F₂) (z : Input k b I T U)
    (hZ : ¬ Valid z) : tau e η z=0 := by
  by_cases hP : bitCount (List.ofFn (p z))=1
  · by_cases hQ : bitCount (List.ofFn (q z))=1
    · by_cases hV : bitCount (List.ofFn (v z))=1
      · by_cases hW : bitCount (List.ofFn (w z))=1
        · obtain ⟨a,hp⟩ := basis_exists_of_bitCount (p z) hP
          obtain ⟨d,hq⟩ := basis_exists_of_bitCount (q z) hQ
          obtain ⟨i,hv⟩ := basis_exists_of_bitCount (v z) hV
          obtain ⟨t,hw⟩ := basis_exists_of_bitCount (w z) hW
          rw [tau_selected e η z a d i t hp hq hv hw]
          split_ifs with H
          · exact (hZ ⟨a,d,i,t,hp,hq,hv,hw,H.1,H.2.1,H.2.2.1⟩).elim
          · rfl
        · simp only [tau,tupleGate,oneHotIndicator,hW,ite_false,mul_zero,zero_mul]
      · simp only [tau,tupleGate,oneHotIndicator,hV,ite_false,mul_zero,zero_mul]
    · simp only [tau,tupleGate,oneHotIndicator,hQ,ite_false,mul_zero,zero_mul]
  · simp only [tau,tupleGate,oneHotIndicator,hP,ite_false,mul_zero,zero_mul]

end LeinsterSelector
