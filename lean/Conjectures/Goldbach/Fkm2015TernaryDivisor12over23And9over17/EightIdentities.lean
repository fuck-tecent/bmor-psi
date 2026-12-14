import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightLead
import Mathlib.Tactic.Module

/-!
# Two blocks of the rank-eight leading matrices

Squaring the first operator gives two scalar blocks. The linear term of its
deformed square has no endomorphism on the final pair. The surviving term
on the first six slots is 55 times the operator called `turn` below.
-/

namespace Dwork.FKM.Reduction
open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

def front : Module.End R (Fin 8 → R) where
  toFun x := ![x 0, x 1, x 2, x 3, x 4, x 5, 0, 0]
  map_add' := by intros; ext i; fin_cases i <;> simp
  map_smul' := by intros; ext i; fin_cases i <;> simp

def back : Module.End R (Fin 8 → R) where
  toFun x := ![0, 0, 0, 0, 0, 0, x 6, x 7]
  map_add' := by intros; ext i; fin_cases i <;> simp
  map_smul' := by intros; ext i; fin_cases i <;> simp

def turn (t l : R) : Module.End R (Fin 8 → R) where
  toFun x := ![l*t^8*x 4, l*t^8*x 5, t^5*x 1, x 0, t^5*x 3, x 2, 0, 0]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

def linTerm (t l : R) : Matrix (Fin 8) (Fin 8) R :=
  first t l * next t l + next t l * first t l

def largeRoot (t : R) := 25*t^5
def smallRoot (t l : R) := 25*(1-l)*t^5
def gap (t l : R) := 25*l*t^5

lemma front_apply (x : Fin 8 → R) : front x = ![x 0,x 1,x 2,x 3,x 4,x 5,0,0] := rfl

lemma back_apply (x : Fin 8 → R) : back x = ![0,0,0,0,0,0,x 6,x 7] := rfl

lemma turn_apply (t l : R) (x : Fin 8 → R) :
    turn t l x = ![l*t^8*x 4, l*t^8*x 5, t^5*x 1, x 0, t^5*x 3, x 2, 0, 0] := rfl

lemma first_apply (t l : R) (x : Fin 8 → R) :
    first t l *ᵥ x =
      ![5*t^5*x 1, 5*x 0, 5*t^5*x 3, 5*x 2, 5*t^5*x 5, 5*x 4, 5*(1-l)*t^5*x 7, 5*x 6] := by
  ext i
  fin_cases i <;> simp [first, mulVec, dotProduct, Fin.sum_univ_succ]

lemma next_apply (t l : R) (x : Fin 8 → R) :
    next t l *ᵥ x =
      ![3*l*t^3*t^5*x 5, 8*l*t^3*x 4 + 5*l*t^3*x 6, 8*x 0, 3*x 1, 8*x 2, 3*x 3, -5*x 2, 0] := by
  ext i
  fin_cases i <;> simp [next, mulVec, dotProduct, Fin.sum_univ_succ]

lemma front_add_back (x : Fin 8 → R) : front x + back x = x := by
  ext i
  fin_cases i <;> simp [front_apply, back_apply]

lemma front_idem (x : Fin 8 → R) : front (front x) = front x := rfl
lemma back_idem (x : Fin 8 → R) : back (back x) = back x := rfl
lemma back_front (x : Fin 8 → R) : back (front x) = 0 := by
  ext i
  fin_cases i <;> rfl

lemma map_front (f : R →+* S) (x : Fin 8 → R) : f ∘ front x = front (f ∘ x) := by
  ext i
  fin_cases i <;> simp [front_apply]

lemma map_back (f : R →+* S) (x : Fin 8 → R) : f ∘ back x = back (f ∘ x) := by
  ext i
  fin_cases i <;> simp [back_apply]

lemma back_first (t l : R) (x : Fin 8 → R) :
    back (first t l *ᵥ x) = first t l *ᵥ back x := by
  ext i
  fin_cases i <;> simp [back_apply, first_apply]

lemma first_sq (t l : R) (x : Fin 8 → R) :
    first t l *ᵥ (first t l *ᵥ x) =
      largeRoot t • front x + smallRoot t l • back x := by
  ext i
  fin_cases i <;> simp [first_apply, largeRoot, smallRoot, front_apply, back_apply] <;> ring

lemma split_right (t l : R) (x : Fin 8 → R) :
    first t l *ᵥ (first t l *ᵥ x) - smallRoot t l • x = gap t l • front x := by
  rw [first_sq]
  conv_lhs => rhs; rw [← front_add_back x]
  simp only [smul_add, largeRoot, smallRoot, gap]
  module

lemma split_left (t l : R) (x : Fin 8 → R) :
    first t l *ᵥ (first t l *ᵥ x) - largeRoot t • x = -(gap t l) • back x := by
  rw [first_sq]
  conv_lhs => rhs; rw [← front_add_back x]
  simp only [smul_add, largeRoot, smallRoot, gap]
  module

set_option maxHeartbeats 600000 in
lemma linTerm_turn (t l : R) (x : Fin 8 → R) :
    linTerm t l *ᵥ (front x) - back (linTerm t l *ᵥ x) = (55:R) • turn t l x := by
  simp only [linTerm, add_mulVec, ← mulVec_mulVec]
  ext i
  fin_cases i <;> simp [first_apply, next_apply, turn_apply, front_apply, back_apply] <;> ring

/-- A sixth root on the first block, up to a common scalar. -/
def raw (t l : R) : Module.End R (Fin 8 → R) := (first t l).mulVecLin * turn t l ^ 2

lemma raw_apply (t l : R) (x : Fin 8 → R) :
    raw t l x = ![5*l*t^13*x 2, 5*l*t^13*x 3, 5*l*t^13*x 4, 5*l*t^13*x 5,
      5*t^10*x 1, 5*t^5*x 0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [raw, pow_two, first_apply, turn_apply] <;> ring

lemma front_raw (t l : R) (x : Fin 8 → R) : front (raw t l x) = raw t l x := by
  rw [raw_apply]
  rfl

set_option maxHeartbeats 600000 in
lemma raw_cube (t l : R) (x : Fin 8 → R) :
    (raw t l ^ 3) x = (25*l^2*t^31) • (first t l *ᵥ front x) := by
  rw [pow_succ, pow_two]
  ext i
  fin_cases i <;>
    simp [raw_apply, first_apply, front_apply] <;> ring

lemma raw_six (t l : R) (x : Fin 8 → R) :
    (raw t l ^ 6) x = ((5*t^11)^6 * (l^4*t)) • front x := by
  rw [show (6:ℕ) = 3*2 by rfl, pow_mul, pow_two, mul_apply_eq_comp,
    raw_cube t l x, map_smul, raw_cube, smul_smul]
  ext i
  fin_cases i <;> simp [first_apply, front_apply] <;> ring

lemma last_two (t l : R) (x : Fin 8 → R) (hx : back x = x) :
    ((first t l).mulVecLin ^ 2) x = ((5*t^2)^2 * ((1-l)*t)) • x := by
  rw [pow_two, mul_apply_eq_comp, mulVecLin_apply, mulVecLin_apply, first_sq]
  have hf : front x = 0 := add_right_cancel (b := back x)
    (by rw [front_add_back, zero_add, hx])
  rw [hf, smul_zero, zero_add, hx]
  congr 1
  dsimp only [smallRoot]
  ring

end Dwork.FKM.Reduction
