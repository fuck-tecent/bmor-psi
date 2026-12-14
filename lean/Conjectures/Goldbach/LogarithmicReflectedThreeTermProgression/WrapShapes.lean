import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WrapMean

/-! Two classes of short directions for each of the two local square moments. -/

noncomputable section
namespace ShortAP.Wrap
open Finset Directional Lift
open scoped BigOperators

def pA (l : Vec 2) : Vec 2 := l
def pB (l : Vec 2) : Vec 2 := fun i => -l i

def tA (l : Vec 4) : Vec 2 := ![l 0 + l 1, l 2 + l 3]
def tB (l : Vec 4) : Vec 4 := l

private def keyP : Unit ⊕ Fin 2 ⊕ Fin 2 → Fin 5 :=
  Sum.elim (fun _ => 0) (Sum.elim ![1,3] ![2,4])

private def keyT : Unit ⊕ Fin 2 ⊕ Fin 4 → Fin 7 :=
  Sum.elim (fun _ => 0) (Sum.elim ![3,6] ![1,2,4,5])

private theorem keyP_bij : Function.Bijective keyP := by
  constructor
  · unfold Function.Injective
    decide
  · unfold Function.Surjective
    decide

private theorem keyT_bij : Function.Bijective keyT := by
  constructor
  · unfold Function.Injective
    decide
  · unfold Function.Surjective
    decide

variable {q : ℕ}

private lemma mem_coord {d : ℕ} {l : Vec d} (hl : l ∈ box d q) (i : Fin d) :
    0 ≤ l i ∧ l i < (q : ℤ) := mem_Ico.mp (Fintype.mem_piFinset.mp hl i)

def layoutP (z : ZMod q) : Layout z pA pB (formsP z) where
  smallA := by
    intro l hl i
    have := mem_coord hl i
    unfold pA
    omega
  smallB := by
    intro l hl i
    have := mem_coord hl i
    unfold pB
    omega
  key := Equiv.ofBijective keyP keyP_bij
  zero := rfl
  center := fun _ => rfl
  sideA := by intro l i; fin_cases i <;> rfl
  sideB := by
    intro l i
    rw [pB, Int.cast_neg, ← sub_eq_add_neg]
    fin_cases i <;> rfl

def layoutT (z : ZMod q) : Layout z tA tB (formsT z) where
  smallA := by
    intro l hl i
    have h := mem_coord hl 0
    have h1 := mem_coord hl 1
    have h2 := mem_coord hl 2
    have h3 := mem_coord hl 3
    fin_cases i <;> simp [tA] <;> omega
  smallB := by
    intro l hl i
    have := mem_coord hl i
    unfold tB
    omega
  key := Equiv.ofBijective keyT keyT_bij
  zero := rfl
  center := fun _ => rfl
  sideA := by
    intro l i
    fin_cases i
    · change z + (l 0 : ZMod q) + (l 1 : ZMod q) = z + ((l 0 + l 1 : ℤ) : ZMod q)
      rw [Int.cast_add, add_assoc]
    · change z + (l 2 : ZMod q) + (l 3 : ZMod q) = z + ((l 2 + l 3 : ℤ) : ZMod q)
      rw [Int.cast_add, add_assoc]
  sideB := by intro l i; fin_cases i <;> rfl

theorem linear_pA : LinearShift pA 1 := by
  intro l h i
  simp [pA, move]

theorem linear_pB : LinearShift pB (-1) := by
  intro l h i
  simp [pB, move, add_comm]

theorem linear_tA : LinearShift tA 2 := by
  intro l h i
  fin_cases i <;> simp [tA, move] <;> ring

theorem linear_tB : LinearShift tB 1 := by
  intro l h i
  simp [tB, move]

theorem lift_p (q : ℕ) (t : Tags 2 2) :
    LiftP q (shift q pA t.1) (shift q pB t.2) 1 (-1) := by
  refine ⟨Or.inl rfl, rfl, ?_, ?_⟩
  · intro l i
    rw [cast_shift, pA, Int.cast_one, one_mul]
  · intro l i
    rw [cast_shift, pB, Int.cast_neg, Int.cast_neg, Int.cast_one, neg_one_mul]

theorem lift_t (q : ℕ) (t : Tags 2 4) :
    LiftT q (shift q tA t.1) (shift q tB t.2) 2 1 := by
  refine ⟨Or.inl rfl, by norm_num, ?_, ?_, ?_⟩
  · intro l
    simp [cast_shift, tA]
  · intro l
    simp [cast_shift, tA]
  · intro l i
    simp [cast_shift, tB]

theorem neg_p {A B : Vec 2 → Vec 2} {r s : ℤ} (h : LiftP q A B r s) :
    LiftP q (-A) (-B) (-r) (-s) := by
  have h1 := h.1
  have h2 := h.2.1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro l i
    simp only [Pi.neg_apply, Int.cast_neg, h.2.2.1, neg_mul]
  · intro l i
    simp only [Pi.neg_apply, Int.cast_neg, h.2.2.2, neg_mul]

theorem neg_t {A : Vec 4 → Vec 2} {B : Vec 4 → Vec 4} {r s : ℤ} (h : LiftT q A B r s) :
    LiftT q (-A) (-B) (-r) (-s) := by
  have h1 := h.1
  have h2 := h.2.1
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro l
    simp only [Pi.neg_apply, Int.cast_neg, h.2.2.1, neg_mul]
  · intro l
    simp only [Pi.neg_apply, Int.cast_neg, h.2.2.2.1, neg_mul]
  · intro l i
    simp only [Pi.neg_apply, Int.cast_neg, h.2.2.2.2, neg_mul]

end ShortAP.Wrap
