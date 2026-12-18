import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.AffineLayer
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorLogic

namespace LeinsterAffine
open BigOperators
variable {σ : Type*} {ρ τ : Type*} {f : ρ → Inputs σ → F₂}

noncomputable def Bundle.reindex (B : Bundle σ ρ f) (j : τ → ρ) :
    Bundle σ τ (fun t z => f (j t) z) :=
  ⟨B.size,B.circuit,fun t => B.port (j t),fun t z => B.correct (j t) z⟩

@[simp] theorem Bundle.reindex_size (B : Bundle σ ρ f) (j : τ → ρ) :
    (B.reindex j).size=B.size := rfl

noncomputable def Bundle.start : Bundle σ Unit (fun _ _ => 1) :=
  ⟨1,Circuit.start,fun _ => 0,by intro r z; rfl⟩

variable {f : Unit → Inputs σ → F₂}

noncomputable def Bundle.linearGate (B : Bundle σ Unit f) (a : Form σ) :
    Bundle σ Unit (fun _ z => eval a z*f () z) := by
  let L := B.layer (fun (_ : Unit) (_ : Unit) => a)
  refine ⟨L.size,L.circuit,fun _ => L.port (Sum.inr ()),?_⟩
  intro r z
  simpa using L.correct (Sum.inr ()) z

@[simp] theorem Bundle.linearGate_size (B : Bundle σ Unit f) (a : Form σ) :
    (B.linearGate a).size=B.size+1 := rfl

noncomputable def Bundle.quadraticGate (B : Bundle σ Unit f) (a b : Form σ) :
    Bundle σ Unit (fun _ z => (1+eval a z*eval b z)*f () z) := by
  classical
  let L := B.layer (fun (_ : Unit) (_ : Unit) => a)
  let D := L.layer (fun (_ : Unit) (r : Unit ⊕ Unit) =>
    Sum.elim (fun _ => constant 1) (fun _ => b) r)
  refine ⟨D.size,D.circuit,fun _ => D.port (Sum.inr ()),?_⟩
  intro r z
  have hc := D.correct (Sum.inr ()) z
  simp at hc
  rw [hc]
  ring

@[simp] theorem Bundle.quadraticGate_size (B : Bundle σ Unit f) (a b : Form σ) :
    (B.quadraticGate a b).size=B.size+2 := by rfl

def pairNext (f : Bool → Inputs σ → F₂) (a : Form σ) : Bool → Inputs σ → F₂
  | false,z => (1+eval a z)*f false z
  | true,z => (1+eval a z)*f true z+eval a z*f false z

def pairWeight (a : Form σ) : Bool → Bool → Form σ
  | false,false => constant 1+a
  | false,true => 0
  | true,false => a
  | true,true => constant 1+a

noncomputable def Bundle.pairStep {f : Bool → Inputs σ → F₂}
    (B : Bundle σ Bool f) (a : Form σ) : Bundle σ Bool (pairNext f a) := by
  let L := B.layer (pairWeight a)
  refine ⟨L.size,L.circuit,fun b => L.port (Sum.inr b),?_⟩
  intro r z
  have hc := L.correct (Sum.inr r) z
  cases r <;> simpa [pairWeight,pairNext,add_comm] using hc

@[simp] theorem Bundle.pairStep_size {f : Bool → Inputs σ → F₂}
    (B : Bundle σ Bool f) (a : Form σ) : (B.pairStep a).size=B.size+2 := by rfl

def pairRunValue (f : Bool → Inputs σ → F₂) : List (Form σ) → Bool → Inputs σ → F₂
  | [] => f
  | a::as => pairNext (pairRunValue f as) a

noncomputable def Bundle.pairRun {f : Bool → Inputs σ → F₂}
    (B : Bundle σ Bool f) : (as : List (Form σ)) → Bundle σ Bool (pairRunValue f as)
  | [] => B
  | a::as => (B.pairRun as).pairStep a

@[simp] theorem Bundle.pairRun_size {f : Bool → Inputs σ → F₂}
    (B : Bundle σ Bool f) (as : List (Form σ)) :
    (B.pairRun as).size=B.size+2*as.length := by
  induction as with
  | nil => simp [Bundle.pairRun]
  | cons a as ih => simp [Bundle.pairRun,ih]; omega

def pairInitial (f : Unit → Inputs σ → F₂) : Bool → Inputs σ → F₂
  | false,z => f () z
  | true,_ => 0

theorem pairRun_initial (f : Unit → Inputs σ → F₂) (as : List (Form σ)) (z : Inputs σ) (r : Bool) :
    pairRunValue (pairInitial f) as r z=
      if r then (LeinsterSelector.hotState (f () z) (as.map (fun a => eval a z))).2
      else (LeinsterSelector.hotState (f () z) (as.map (fun a => eval a z))).1 := by
  induction as generalizing r with
  | nil => cases r <;> rfl
  | cons a as ih => cases r <;> simp [pairRunValue,pairNext,LeinsterSelector.hotState,ih]

noncomputable def Bundle.initialPair (B : Bundle σ Unit f) : Bundle σ Bool (pairInitial f) := by
  let L := B.layer (fun (_ : Unit) (_ : Unit) => (0 : Form σ))
  refine ⟨L.size,L.circuit,(fun r => L.port (if r then Sum.inr () else Sum.inl ())),?_⟩
  intro r z
  cases r
  · simpa [pairInitial] using L.correct (Sum.inl ()) z
  · simpa [pairInitial] using L.correct (Sum.inr ()) z

@[simp] theorem Bundle.initialPair_size (B : Bundle σ Unit f) :
    B.initialPair.size=B.size+1 := rfl

noncomputable def Bundle.hotGate (B : Bundle σ Unit f) (as : List (Form σ)) :
    Bundle σ Unit (fun _ z =>
      LeinsterSelector.oneHotIndicator (as.map (fun a => eval a z))*f () z) := by
  let L := B.initialPair.pairRun as
  refine ⟨L.size,L.circuit,fun _ => L.port true,?_⟩
  intro r z
  rw [L.correct]
  simpa [pairRun_initial] using LeinsterSelector.hotState_second (f () z) (as.map (fun a => eval a z))

@[simp] theorem Bundle.hotGate_size (B : Bundle σ Unit f) (as : List (Form σ)) :
    (B.hotGate as).size=B.size+1+2*as.length := by simp [Bundle.hotGate]

end LeinsterAffine


namespace LeinsterAffine
variable {σ : Type*} {f : Unit → Inputs σ → F₂}

noncomputable def Bundle.linearGates (B : Bundle σ Unit f) :
    (as : List (Form σ)) → Bundle σ Unit (fun _ z => (as.map (fun a => eval a z)).prod*f () z)
  | [] => ⟨B.size,B.circuit,B.port,by intro r z; simpa using B.correct r z⟩
  | a::as => by
      let L := (B.linearGates as).linearGate a
      refine ⟨L.size,L.circuit,L.port,?_⟩
      intro r z
      simpa [mul_assoc] using L.correct r z

@[simp] theorem Bundle.linearGates_size (B : Bundle σ Unit f) (as : List (Form σ)) :
    (B.linearGates as).size=B.size+as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Bundle.linearGates,ih]; omega

noncomputable def Bundle.quadraticGates (B : Bundle σ Unit f) :
    (as : List (Form σ × Form σ)) →
      Bundle σ Unit (fun _ z => (as.map (fun a => 1+eval a.1 z*eval a.2 z)).prod*f () z)
  | [] => ⟨B.size,B.circuit,B.port,by intro r z; simpa using B.correct r z⟩
  | a::as => by
      let L := (B.quadraticGates as).quadraticGate a.1 a.2
      refine ⟨L.size,L.circuit,L.port,?_⟩
      intro r z
      simpa [mul_assoc] using L.correct r z

@[simp] theorem Bundle.quadraticGates_size (B : Bundle σ Unit f) (as : List (Form σ × Form σ)) :
    (B.quadraticGates as).size=B.size+2*as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Bundle.quadraticGates,ih]; omega

end LeinsterAffine
