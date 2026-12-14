import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The two Euler residues and their weighted sum at the origin

For rank eight the basis is 1, U, V, W, UV, UW, VW, R. For rank six it is
1, W, Q, U, UW, UQ with Q = W² + W.
-/

noncomputable section
namespace Dwork.FKM

def wt8 : Fin 8 → ℕ := ![0, 1, 1, 1, 2, 2, 2, 3]
def wt6 : Fin 6 → ℕ := ![0, 1, 2, 1, 2, 3]

variable {R : Type*} [CommRing R]

def X₁₈ (l : R) : Matrix (Fin 8) (Fin 8) R :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, l, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0]

def X₂₈ (l : R) : Matrix (Fin 8) (Fin 8) R :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, l, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0]

def X₁₆ (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0]

def X₂₆ (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0]

def L8 (l : R) : Matrix (Fin 8) (Fin 8) R :=
  !![0, 0, 0,   0, 0, 0, 0, 0;
     5, 0, 0,   0, 0, 0, 0, 0;
     3, 0, 0,   0, 0, 0, 0, 0;
     8, 0, 0,   0, 0, 0, 0, 0;
     0, 3, 5, 8*l, 0, 0, 0, 0;
     0, 3, 0,   5, 0, 0, 0, 0;
     0, 0, 5,   3, 0, 0, 0, 0;
     0, 0, 0,   0, 0, 3, 5, 0]

def L6 : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, 0;
     4, 0, 0, 0, 0, 0;
     0, 4, 0, 0, 0, 0;
     3, 0, 0, 0, 0, 0;
     0, 3, 0, 1, 0, 0;
     0, 0, 3, 0, 1, 0]

end Dwork.FKM
