import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.AffineCircuit

namespace LeinsterAffine
open BigOperators

variable {σ : Type*} {n l : ℕ}

def Circuit.layer (C : Circuit σ n) (weight : Fin l → Fin n → Form σ) : Circuit σ (n+l) where
  source := Fin.castAdd l C.source
  edge := Fin.addCases (fun i => Fin.addCases (fun j => C.edge i j) (fun _ => 0))
    (fun i => Fin.addCases (weight i) (fun _ => 0))
  value := fun z => Fin.addCases (C.value z) (fun i => ∑ j,eval (weight i j) z*C.value z j)
  lower := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hij
        simp only [Fin.addCases_left]
        exact C.lower i j hij
      · intro hij; simp
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hij
        have hj := j.isLt
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hij
        omega
      · intro hij; simp
  recurrence := by
    intro z i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.sum_univ_add]
      simpa [Fin.addCases_left,Fin.addCases_right,(Fin.castAdd_injective n l).eq_iff] using C.recurrence z i
    · rw [Fin.sum_univ_add]
      have hne : Fin.natAdd n i≠Fin.castAdd l C.source := by
        intro h
        have he := congrArg Fin.val h
        have hs := C.source.isLt
        simp only [Fin.val_natAdd,Fin.val_castAdd] at he
        omega
      simp [Fin.addCases_left,Fin.addCases_right,hne]

@[simp] theorem Circuit.value_layer_old (C : Circuit σ n) (weight : Fin l → Fin n → Form σ)
    (z : Inputs σ) (i : Fin n) :
    (C.layer weight).value z (Fin.castAdd l i)=C.value z i := by simp [Circuit.layer]
@[simp] theorem Circuit.value_layer_new (C : Circuit σ n) (weight : Fin l → Fin n → Form σ)
    (z : Inputs σ) (i : Fin l) :
    (C.layer weight).value z (Fin.natAdd n i)=∑ j,eval (weight i j) z*C.value z j := by simp [Circuit.layer]

def evalHom (z : Inputs σ) : Form σ →+ F₂ where
  toFun := fun f => eval f z
  map_zero' := eval_zero z
  map_add' f g := eval_add f g z

@[simp] theorem eval_sum {ι : Type*} [Fintype ι] (fs : ι → Form σ) (z : Inputs σ) :
    eval (∑ i,fs i) z=∑ i,eval (fs i) z := map_sum (evalHom z) fs Finset.univ

structure Bundle (σ ρ : Type*) (f : ρ → Inputs σ → F₂) where
  size : ℕ
  circuit : Circuit σ size
  port : ρ → Fin size
  correct : ∀ r z, circuit.value z (port r)=f r z

variable {ρ τ : Type*} [Fintype ρ] [Fintype τ]
variable {f : ρ → Inputs σ → F₂}

noncomputable def Bundle.layer (B : Bundle σ ρ f) (weight : τ → ρ → Form σ) :
    Bundle σ (ρ ⊕ τ) (Sum.elim f (fun t z => ∑ r,eval (weight t r) z*f r z)) := by
  classical
  let e := Fintype.equivFin τ
  let W : Fin (Fintype.card τ) → Fin B.size → Form σ := fun t j =>
    ∑ r, if B.port r=j then weight (e.symm t) r else 0
  refine ⟨B.size+Fintype.card τ,B.circuit.layer W,
    Sum.elim (fun r => Fin.castAdd _ (B.port r)) (fun t => Fin.natAdd _ (e t)),?_⟩
  intro r z
  rcases r with r | t
  · simpa using B.correct r z
  · change (B.circuit.layer W).value z (Fin.natAdd B.size (e t))=_
    rw [Circuit.value_layer_new]
    simp only [W,e.symm_apply_apply]
    have heval : ∀ j, eval (∑ r,if B.port r=j then weight t r else 0) z=
        ∑ r, if B.port r=j then eval (weight t r) z else 0 := by
      intro j
      rw [eval_sum]
      apply Finset.sum_congr rfl
      intro r hr
      split_ifs <;> simp
    simp_rw [heval,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    simp [B.correct]

@[simp] theorem Bundle.layer_size (B : Bundle σ ρ f) (weight : τ → ρ → Form σ) :
    (B.layer weight).size=B.size+Fintype.card τ := rfl

end LeinsterAffine
