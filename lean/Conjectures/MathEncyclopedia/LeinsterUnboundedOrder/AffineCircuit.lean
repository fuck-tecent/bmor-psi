import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.MatrixEncoding

namespace LeinsterAffine
open BigOperators
open scoped Matrix
abbrev F₂ := ZMod 2
abbrev Inputs (σ : Type*) := σ → F₂
abbrev Form (σ : Type*) := F₂ × (Inputs σ →ₗ[F₂] F₂)

def eval {σ : Type*} (f : Form σ) (z : Inputs σ) : F₂ := f.1+f.2 z

def constant {σ : Type*} (c : F₂) : Form σ := (c,0)
def coordinate {σ : Type*} (i : σ) : Form σ := (0,LinearMap.proj i)
@[simp] theorem eval_zero {σ : Type*} (z : Inputs σ) : eval (0 : Form σ) z=0 := by simp [eval]
@[simp] theorem eval_add {σ : Type*} (f g : Form σ) (z : Inputs σ) :
    eval (f+g) z=eval f z+eval g z := by simp [eval]; ring
@[simp] theorem eval_const {σ : Type*} (c : F₂) (z : Inputs σ) : eval (constant c) z=c := by simp [eval,constant]
@[simp] theorem eval_coord {σ : Type*} (i : σ) (z : Inputs σ) : eval (coordinate i) z=z i := by simp [eval,coordinate]

structure Circuit (σ : Type*) (n : ℕ) where
  source : Fin n
  edge : Matrix (Fin n) (Fin n) (Form σ)
  value : Inputs σ → Fin n → F₂
  lower : ∀ i j, i.val ≤ j.val → edge i j=0
  recurrence : ∀ z i, value z i=(if i=source then 1 else 0)+∑ j, eval (edge i j) z*value z j

variable {σ : Type*} {n : ℕ}

def Circuit.start : Circuit σ 1 where
  source := 0
  edge := 0
  value := fun _ _ => 1
  lower := by intros; rfl
  recurrence := by
    intro z i
    fin_cases i
    simp [eval]

def Circuit.append (C : Circuit σ n) (weight : Fin n → Form σ) : Circuit σ (n+1) where
  source := C.source.castSucc
  edge := Fin.lastCases (Fin.lastCases 0 weight)
    (fun i => Fin.lastCases 0 (fun j => C.edge i j))
  value := fun z => Fin.snoc (C.value z) (∑ j, eval (weight j) z*C.value z j)
  lower := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hij; simp
      · intro hij
        have hj := j.isLt
        simp only [Fin.val_last,Fin.val_castSucc] at hij
        omega
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hij; simp
      · intro hij
        simp only [Fin.lastCases_castSucc]
        exact C.lower i j hij
  recurrence := by
    intro z i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc,Fin.castSucc_ne_last,ne_comm]
    · rw [Fin.sum_univ_castSucc]
      simpa [Fin.snoc,(Fin.castSucc_injective n).eq_iff] using C.recurrence z i

@[simp] theorem Circuit.value_append_old (C : Circuit σ n) (weight : Fin n → Form σ)
    (z : Inputs σ) (i : Fin n) :
    (C.append weight).value z i.castSucc=C.value z i := by simp [Circuit.append]
@[simp] theorem Circuit.value_append_last (C : Circuit σ n) (weight : Fin n → Form σ)
    (z : Inputs σ) :
    (C.append weight).value z (Fin.last n)=∑ j, eval (weight j) z*C.value z j := by simp [Circuit.append]

noncomputable def Circuit.matrix (C : Circuit σ n) (z : Inputs σ) :
    Matrix (Fin n) (Fin n) F₂ := fun i j => eval (C.edge i j) z

theorem Circuit.matrix_lower (C : Circuit σ n) (z : Inputs σ) :
    LeinsterMatrix.StrictLower (C.matrix z) := by
  intro i j hij
  simp [Circuit.matrix,C.lower i j hij]

theorem Circuit.value_eq_pathSum (C : Circuit σ n) (z : Inputs σ) (q : Fin n) :
    C.value z q=LeinsterMatrix.dagPathSum (C.matrix z) C.source q := by
  let T := C.matrix z
  have hT := C.matrix_lower z
  have hrec : (1+T) *ᵥ C.value z=Pi.single C.source 1 := by
    ext i
    rw [Matrix.add_mulVec,Matrix.one_mulVec]
    have hi := C.recurrence z i
    change C.value z i+(∑ j,eval (C.edge i j) z*C.value z j)=(Pi.single C.source 1 : Fin n→F₂) i
    rw [hi]
    simp only [add_assoc,CharTwo.add_self_eq_zero,add_zero,Pi.single_apply]
  have hx : C.value z=(1+T)⁻¹ *ᵥ (Pi.single C.source 1 : Fin n→F₂) := by
    have hi := congrArg (Matrix.mulVec (1+T)⁻¹) hrec
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (LeinsterMatrix.strictLower_isUnit_one_add T hT)),
      Matrix.one_mulVec] at hi
    exact hi
  rw [hx]
  exact LeinsterMatrix.dag_terminal_coord_eq_pathSum T hT C.source q

end LeinsterAffine
