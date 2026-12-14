import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Origin

/-!
Logarithmic connection matrices in the quotient of the six-variable space.
The parameter powers are (5,3) in rank eight and (3,1) in rank six.
Rows and columns have the order used by the two Euler residues in Origin.
-/

noncomputable section
namespace Dwork.FKM

variable {K : Type*} [CommRing K]

def G8 (A B l : K) : Matrix (Fin 8) (Fin 8) K :=
  !![0, 5*A, 3*B, 0, 0, 0, 0, 0;
     5, 0, 0, 0, 3*B, 0, 5*l*B, -(3*l*B);
     3, 0, 0, 0, 5*A, 3*l*A, 0, -(5*l*A);
     8, 0, 0, 0, 0, 5*A, 3*B, 0;
     0, 3, 5, 8*l, 0, 0, 0, 0;
     0, 3, 0, 5, 0, 0, 0, 3*(1-l)*B;
     0, 0, 5, 3, 0, 0, 0, 5*(1-l)*A;
     0, 0, 0, 0, 0, 3, 5, 0]

def G6 (A D : K) : Matrix (Fin 6) (Fin 6) K :=
  !![0, 0, 0, 3*A, 0, D*A;
     4, 0, 0, 0, 3*A, 0;
     0, 4, 0, 0, 0, 3*A;
     3, 0, 4*D, 0, 0, -D;
     0, 3, 0, 1, 0, -D;
     0, 0, 3, 0, 1, 0]

theorem G8_zero (l : K) : G8 0 0 l = L8 l := by
  simp [G8, L8]

theorem G6_zero : G6 0 0 = (L6 : Matrix (Fin 6) (Fin 6) K) := by
  simp [G6, L6]

theorem map_G8 {F : Type*} [CommRing F] (f : K →+* F) (A B l : K) :
    (G8 A B l).map f = G8 (f A) (f B) (f l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G8, map_ofNat]

theorem map_G6 {F : Type*} [CommRing F] (f : K →+* F) (A D : K) :
    (G6 A D).map f = G6 (f A) (f D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G6, map_ofNat]

end Dwork.FKM
