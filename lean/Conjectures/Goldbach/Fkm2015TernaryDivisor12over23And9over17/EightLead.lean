import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.DiskClass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The two leading matrices in the normalized rank-eight connection.
Indices run in consecutive pairs, with the exceptional pair at the end. -/

namespace Dwork.FKM.Reduction
open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Constant term in the deformation parameter d. -/
def first (t l : R) : Matrix (Fin 8) (Fin 8) R :=
  !![0, 5*t^5, 0, 0, 0, 0, 0, 0;
     5, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 5*t^5, 0, 0, 0, 0;
     0, 0, 5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 5*t^5, 0, 0;
     0, 0, 0, 0, 5, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 5*(1-l)*t^5;
     0, 0, 0, 0, 0, 0, 5, 0]

/-- Linear term in d, including the interactions between the two blocks. -/
def next (t l : R) : Matrix (Fin 8) (Fin 8) R :=
  !![0, 0, 0, 0, 0, 3*l*t^3*t^5, 0, 0;
     0, 0, 0, 0, 8*l*t^3, 0, 5*l*t^3, 0;
     8, 0, 0, 0, 0, 0, 0, 0;
     0, 3, 0, 0, 0, 0, 0, 0;
     0, 0, 8, 0, 0, 0, 0, 0;
     0, 0, 0, 3, 0, 0, 0, 0;
     0, 0, -5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 600000 in
theorem map_first (f : R →+* S) (t l : R) :
    (first t l).map f = first (f t) (f l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [first, map_ofNat]

set_option maxHeartbeats 600000 in
theorem map_next (f : R →+* S) (t l : R) :
    (next t l).map f = next (f t) (f l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [next, map_ofNat]

end Dwork.FKM.Reduction
