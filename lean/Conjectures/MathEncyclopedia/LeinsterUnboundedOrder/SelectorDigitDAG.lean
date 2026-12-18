import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.AffineGates
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorParity

namespace LeinsterSelector
open BigOperators LeinsterAffine
variable {k b I T U : ℕ}

@[simp] theorem eval_ite {σ : Type*} (P : Prop) [Decidable P] (a b : Form σ) (z : Inputs σ) :
    eval (if P then a else b) z=if P then eval a z else eval b z := by split_ifs <;> rfl

@[simp] theorem eval_smul {σ : Type*} (c : F₂) (a : Form σ) (z : Inputs σ) :
    eval (c • a) z=c*eval a z := by simp [eval,smul_eq_mul,mul_add]

abbrev Cσ (k b I T U : ℕ) := Coord k b I T U
abbrev S₁ (k : ℕ) := Unit ⊕ Fin (k+1)
abbrev S₂ (k I : ℕ) := S₁ k ⊕ (Fin (k+1) × Fin (I+1))
abbrev S₃ (k I T : ℕ) := S₂ k I ⊕ Fin T

def firstValues : S₁ k → Input k b I T U → F₂ := Sum.elim (fun _ _ => 1) (fun a z => p z a)
def pairValues : S₂ k I → Input k b I T U → F₂ :=
  Sum.elim firstValues (fun ai z => p z ai.1*v z ai.2)
def digitVertices (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂)
    (t : Fin T) (z : Input k b I T U) : F₂ :=
  ∑ a, ∑ i, (∑ d,e a d i t*q z d)*(p z a*v z i)
def thirdValues (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂) :
    S₃ k I T → Input k b I T U → F₂ := Sum.elim pairValues (digitVertices e)

noncomputable def firstBundle : Bundle (Cσ k b I T U) (S₁ k) firstValues := by
  let L := (Bundle.start (σ:=Cσ k b I T U)).layer (fun (a : Fin (k+1)) (_ : Unit) => coordinate (pCoord a))
  refine ⟨L.size,L.circuit,L.port,?_⟩
  intro r z
  have hc := L.correct r z
  rcases r with r | a
  · simpa [firstValues] using hc
  · simpa [firstValues,p] using hc

@[simp] theorem firstBundle_size : (firstBundle (k:=k) (b:=b) (I:=I) (T:=T) (U:=U)).size=1+(k+1) := by simp [firstBundle,Bundle.start]

def pairWeights (ai : Fin (k+1) × Fin (I+1)) : S₁ k → Form (Cσ k b I T U) :=
  Sum.elim (fun _ => 0) (fun a => if a=ai.1 then coordinate (vCoord ai.2) else 0)

noncomputable def pairBundle : Bundle (Cσ k b I T U) (S₂ k I) pairValues := by
  let L := (firstBundle (k:=k) (b:=b) (I:=I) (T:=T) (U:=U)).layer (pairWeights (U:=U))
  refine ⟨L.size,L.circuit,L.port,?_⟩
  intro r z
  have hc := L.correct r z
  rcases r with r | ai
  · simpa [pairValues] using hc
  · simpa [pairValues,pairWeights,firstValues,v,mul_comm] using hc

@[simp] theorem pairBundle_size :
    (pairBundle (k:=k) (b:=b) (I:=I) (T:=T) (U:=U)).size=1+(k+1)+(k+1)*(I+1) := by
  simp [pairBundle,firstBundle_size]

def coeffForm (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂)
    (a : Fin (k+1)) (i : Fin (I+1)) (t : Fin T) : Form (Cσ k b I T U) :=
  ∑ d,e a d i t • coordinate (qCoord d)

@[simp] theorem eval_coeffForm (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂)
    (a : Fin (k+1)) (i : Fin (I+1)) (t : Fin T) (z : Input k b I T U) :
    eval (coeffForm e a i t) z=∑ d,e a d i t*q z d := by
  simp [coeffForm,q]

def digitWeights (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂)
    (t : Fin T) : S₂ k I → Form (Cσ k b I T U) :=
  Sum.elim (fun _ => 0) (fun ai => coeffForm e ai.1 ai.2 t)

noncomputable def digitBundle (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂) :
    Bundle (Cσ k b I T U) (S₃ k I T) (thirdValues e) := by
  let L := (pairBundle (k:=k) (b:=b) (I:=I) (T:=T) (U:=U)).layer (digitWeights (U:=U) e)
  refine ⟨L.size,L.circuit,L.port,?_⟩
  intro r z
  have hc := L.correct r z
  rcases r with r | t
  · simpa [thirdValues] using hc
  · simpa [thirdValues,digitWeights,pairValues,digitVertices,Fintype.sum_prod_type] using hc

@[simp] theorem digitBundle_size (e : Fin (k+1) → Fin b → Fin (I+1) → Fin T → F₂) :
    (digitBundle (U:=U) e).size=1+(k+1)+(k+1)*(I+1)+T := by simp [digitBundle]

def baseWeights : S₃ k I T → Form (Cσ k b I T U) :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => constant (k:F₂)+∑ l,coordinate (lamCoord l))
    (fun _ => 0)) (fun _ => 0)) (fun t => coordinate (wCoord t))

noncomputable def baseBundle (e : Digits k b I T) (η : F₂) :
    Bundle (Cσ k b I T U) Unit (fun _ z => baseParity e η z) := by
  let L := (digitBundle (U:=U) (e η)).layer (fun (_ : Unit) => baseWeights (U:=U))
  refine ⟨L.size,L.circuit,fun _ => L.port (Sum.inr ()),?_⟩
  intro r z
  have hc := L.correct (Sum.inr ()) z
  simpa [baseWeights,thirdValues,pairValues,firstValues,baseParity,digitValue,digitVertices,
    lam,w,Finset.sum_add_distrib] using hc

@[simp] theorem baseBundle_size (e : Digits k b I T) (η : F₂) :
    (baseBundle (U:=U) e η).size=1+(k+1)+(k+1)*(I+1)+T+1 := by simp [baseBundle]

end LeinsterSelector
