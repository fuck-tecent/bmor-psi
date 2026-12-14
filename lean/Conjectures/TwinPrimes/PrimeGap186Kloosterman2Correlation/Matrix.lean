import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Matrix.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Explicit matrices for the twisted tensor product and its six-dimensional summand. -/
noncomputable section
namespace Dwork.Birch
open scoped Kronecker

abbrev I9 := Fin 3 × Fin 3
variable {R : Type*} [CommRing R]

def nil3 : Matrix (Fin 3) (Fin 3) R := !![0, 0, 0; 1, 0, 0; 0, 1, 0]
def top3 : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 0, 0, 0; 0, 0, 0]

lemma nil3_apply (i j : Fin 3) : (nil3 (R := R)) i j = if i.val = j.val + 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma top3_apply (i j : Fin 3) :
    (top3 (R := R)) i j = if i.val = 0 ∧ j.val = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

def N1 : Matrix I9 I9 R := nil3 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R)
def N2 : Matrix I9 I9 R := (1 : Matrix (Fin 3) (Fin 3) R) ⊗ₖ nil3
def E1 : Matrix I9 I9 R := top3 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R)
def E2 : Matrix I9 I9 R := (1 : Matrix (Fin 3) (Fin 3) R) ⊗ₖ top3

def N9 : Matrix I9 I9 R := N1 + N2
def L9 : Matrix I9 I9 R := (3 : R) • N1 + N2
def R9 (x y : R) : Matrix I9 I9 R := 1 + x • E1 + y • E2
def J9 (x y : R) : Matrix I9 I9 R := 1 - x • E1 - y • E2 + (2*x*y) • (E1 * E2)
def F9 (x y : R) : Matrix I9 I9 R := (3*x) • E1 + y • E2
def Q9 (x y : R) : Matrix I9 I9 R := J9 x y * F9 x y
def G9 (x y : R) : Matrix I9 I9 R := L9 - N9 * Q9 x y

def G6 (x y : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, -y,  0, -3*x,    0,   4*x*y;
     1,  0,  0,    0, -3*x,       0;
     0,  1,  0,   -3,    0,  -3*x+y;
     3,  0, -y,    0,   -y,       0;
     0,  3,  0,    4,    0,      -y;
     0,  0,  3,    0,    4,       0]

def L6 : Matrix (Fin 6) (Fin 6) R := G6 0 0

def wt6 : Fin 6 → ℕ := ![1, 2, 3, 2, 3, 4]

end Dwork.Birch
