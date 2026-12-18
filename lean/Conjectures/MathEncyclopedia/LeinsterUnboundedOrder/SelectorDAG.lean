import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorDigitDAG
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.AffineHomogeneous

namespace LeinsterSelector
open BigOperators LeinsterAffine
open scoped Matrix
variable {k b I T U : ℕ}

@[simp] theorem eval_finset_sum {σ ι : Type*} (s : Finset ι) (fs : ι → Form σ) (z : Inputs σ) :
    eval (∑ i∈s,fs i) z=∑ i∈s,eval (fs i) z := map_sum (evalHom z) fs s

def pForms : List (Form (Cσ k b I T U)) := List.ofFn (fun a => coordinate (pCoord a))
def qForms : List (Form (Cσ k b I T U)) := List.ofFn (fun d => coordinate (qCoord d))
def vForms : List (Form (Cσ k b I T U)) := List.ofFn (fun i => coordinate (vCoord i))
def wForms : List (Form (Cσ k b I T U)) := List.ofFn (fun t => coordinate (wCoord t))

@[simp] theorem pForms_eval (z : Input k b I T U) :
    pForms.map (fun a => eval a z)=List.ofFn (p z) := by
  rw [pForms,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  simp only [Function.comp_apply,eval_coord,p]
@[simp] theorem qForms_eval (z : Input k b I T U) :
    qForms.map (fun a => eval a z)=List.ofFn (q z) := by
  rw [qForms,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  simp only [Function.comp_apply,eval_coord,q]
@[simp] theorem vForms_eval (z : Input k b I T U) :
    vForms.map (fun a => eval a z)=List.ofFn (v z) := by
  rw [vForms,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  simp only [Function.comp_apply,eval_coord,v]
@[simp] theorem wForms_eval (z : Input k b I T U) :
    wForms.map (fun a => eval a z)=List.ofFn (w z) := by
  rw [wForms,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  simp only [Function.comp_apply,eval_coord,w]

noncomputable def checkedBundle (e : Digits k b I T) (η : F₂) :
    Bundle (Cσ k b I T U) Unit (fun _ z => baseParity e η z*tupleGate z) := by
  let P := (baseBundle (U:=U) e η).hotGate pForms
  let Q := P.hotGate qForms
  let V := Q.hotGate vForms
  let W := V.hotGate wForms
  refine ⟨W.size,W.circuit,W.port,?_⟩
  intro r z
  have hc := W.correct r z
  simp only [pForms_eval,qForms_eval,vForms_eval,wForms_eval] at hc
  rw [hc]
  unfold tupleGate
  ring

@[simp] theorem checkedBundle_size (e : Digits k b I T) (η : F₂) :
    (checkedBundle (U:=U) e η).size=
      (k+1)*(I+1)+3*(k+1)+2*b+2*(I+1)+3*T+6 := by
  simp [checkedBundle,pForms,qForms,vForms,wForms]
  omega

def rangeForm : Form (Cσ k b I T U) :=
  constant 1+∑ d : Fin b, if d.val=0 then coordinate (qCoord d) else 0

@[simp] theorem rangeForm_eval (z : Input k b I T U) :
    eval rangeForm z=1+qFirst z := by
  simp [rangeForm,qFirst,q]

def tailForms : List (Form (Cσ k b I T U) × Form (Cσ k b I T U)) :=
  List.ofFn (fun s : Fin T => (coordinate (zetaCoord s),
    ∑ t∈Finset.univ.filter (fun t : Fin T => t ≤ s), coordinate (wCoord t)))

@[simp] theorem tailForms_eval (z : Input k b I T U) :
    (tailForms.map (fun a => 1+eval a.1 z*eval a.2 z)).prod=tailGate (zeta z) (w z) := by
  simp only [tailForms,List.map_ofFn,Function.comp_apply,Fin.prod_ofFn,eval_coord,eval_finset_sum,tailGate,zeta,w]

def unusedForms : List (Form (Cσ k b I T U)) :=
  List.ofFn (fun u : Fin U => constant 1+coordinate (unusedCoord u))

@[simp] theorem unusedForms_eval (z : Input k b I T U) :
    (unusedForms.map (fun a => eval a z)).prod=zeroGate (unused z) := by
  simp only [unusedForms,List.map_ofFn,Function.comp_apply,Fin.prod_ofFn,eval_add,eval_const,eval_coord,zeroGate,unused]

def gammaForm (η : F₂) : Form (Cσ k b I T U) :=
  constant 1+coordinate gammaCoord+constant η

@[simp] theorem gammaForm_eval (η : F₂) (z : Input k b I T U) :
    eval (gammaForm η) z=1+gamma z+η := by simp [gammaForm,gamma]

noncomputable def selectorBundle (e : Digits k b I T) (η : F₂) :
    Bundle (Cσ k b I T U) Unit (fun _ z => tau e η z) := by
  let R := (checkedBundle (U:=U) e η).quadraticGate (coordinate (pCoord (Fin.last k))) rangeForm
  let Z := R.quadraticGates tailForms
  let H := Z.linearGates unusedForms
  let G := H.linearGate (gammaForm η)
  refine ⟨G.size,G.circuit,G.port,?_⟩
  intro r z
  have hc := G.correct r z
  simp only [eval_coord,rangeForm_eval,tailForms_eval,unusedForms_eval,gammaForm_eval] at hc
  rw [hc]
  unfold tau rangeGate p
  ring

def nodeBudget (k b I T U : ℕ) : ℕ :=
  (k+1)*(I+1)+3*(k+1)+2*b+2*(I+1)+5*T+U+9

@[simp] theorem selectorBundle_size (e : Digits k b I T) (η : F₂) :
    (selectorBundle (U:=U) e η).size=nodeBudget k b I T U := by
  simp [selectorBundle,tailForms,unusedForms,nodeBudget]
  omega

theorem nodeBudget_linear_bound :
    nodeBudget k b I T U ≤ (k+1)*(I+1)+5*coordCount k b I T U+10 := by
  unfold nodeBudget coordCount
  omega

noncomputable def selectorMatrix (e : Digits k b I T) (η : F₂) :
    (F₂ × Input k b I T U) →ₗ[F₂]
      Matrix (Fin (selectorBundle (U:=U) e η).size) (Fin (selectorBundle (U:=U) e η).size) F₂ :=
  (selectorBundle (U:=U) e η).circuit.homogeneousD ((selectorBundle (U:=U) e η).port ())

theorem selectorMatrix_right_finrank (e : Digits k b I T) (η : F₂) (z : Input k b I T U) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (selectorMatrix e η (1,z))))=(tau e η z).val := by
  have h := (selectorBundle (U:=U) e η).circuit.homogeneousD_right_finrank
    ((selectorBundle (U:=U) e η).port ()) z
  rw [(selectorBundle (U:=U) e η).correct () z] at h
  exact h

theorem selectorMatrix_left_finrank (e : Digits k b I T) (η : F₂) (z : Input k b I T U) :
    Module.finrank F₂ (LinearMap.ker (Matrix.mulVecLin (selectorMatrix e η (1,z))ᵀ))=(tau e η z).val := by
  have h := (selectorBundle (U:=U) e η).circuit.homogeneousD_left_finrank
    ((selectorBundle (U:=U) e η).port ()) z
  rw [(selectorBundle (U:=U) e η).correct () z] at h
  exact h

end LeinsterSelector
