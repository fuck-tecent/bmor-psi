import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Mathlib.Tactic.Ring

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixMatrices.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
Two polynomial matrices for the rank-six connection.

With t the normalized disk coordinate, x = −u² t³ and y = (v³/u) t, put z = v/u.
The two matrices below are respectively H/u and (H² + 9x I)/(uv) after the
diagonal change of basis. Giving polynomial expressions over any commutative
ring allows reduction to be computed simply by setting z = 0.
-/

namespace Dwork.Birch.Six
open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The first normalized matrix, in the order 00, 01, 02, 10, 11, 12. -/
def first (t z : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, -t*z^2, 0, 3*t^3, 0, -4*t^4*z;
     z, 0, 0, 0, 3*t^3, 0;
     0, z, 0, -3*z^2, 0, t*z^3 + 3*t^3;
     3, 0, -t*z, 0, -t*z^2, 0;
     0, 3, 0, 4*z, 0, -t*z^2;
     0, 0, 3, 0, 4*z, 0]

/-- The second normalized matrix, obtained by exact division by z. -/
def second (t z : R) : Matrix (Fin 6) (Fin 6) R :=
  !![-t*z^2, 0, -15*t^4, 0, -22*t^4*z, 0;
     0, -t*z^2, 0, 15*t^3, 0, -7*t^4*z;
     -8*z, 0, 6*t*z^2, 0, 7*t*z^3 + 15*t^3, 0;
     0, -7*t*z, 0, -t*z^2, 0, -15*t^4;
     15, 0, -7*t*z, 0, -8*t*z^2, 0;
     0, 15, 0, 7*z, 0, -t*z^2]

theorem map_first (f : R →+* S) (t z : R) :
    (first t z).map f = first (f t) (f z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [first, map_ofNat]

theorem map_second (f : R →+* S) (t z : R) :
    (second t z).map f = second (f t) (f z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [second, map_ofNat]

set_option maxHeartbeats 3000000 in
theorem square_identity (t z : R) :
    first t z * first t z - (9*t^3) • (1 : Matrix (Fin 6) (Fin 6) R) = z • second t z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [first, second, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

theorem first_sq (t : R) :
    first t 0 ^ 2 = (9*t^3) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  rw [sq]
  exact sub_eq_zero.mp ((square_identity t 0).trans (zero_smul _ _))

set_option maxHeartbeats 3000000 in
theorem reductions_commute (t : R) : Commute (first t 0) (second t 0) := by
  rw [Commute, SemiconjBy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [first, second, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 5000000 in
theorem second_cube (t : R) :
    second t 0 ^ 3 = (-3375*t^7) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, second, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring



/-- The entries of the diagonal basis change, with v = u z. -/
def weight (u z : R) : Fin 6 → R :=
  ![1, u*z, (u*z)^2, u, u*(u*z), u*(u*z)^2]

theorem map_weight (f : R →+* S) (u z : R) (i : Fin 6) :
    f (weight u z i) = weight (f u) (f z) i := by
  fin_cases i <;> simp [weight]

theorem weight_ne_zero {K : Type*} [Field K] {u z : K}
    (hu : u ≠ 0) (hz : z ≠ 0) (i : Fin 6) : weight u z i ≠ 0 := by
  fin_cases i <;> simp [weight, hu, hz]

set_option maxHeartbeats 1000000 in
theorem weight_identity (u z t : R) (i j : Fin 6) :
    weight u z j * (u * first t z i j) =
    weight u z i * G6 (-(u^2)*t^3) (u^2*z^3*t) i j := by
  fin_cases i <;> fin_cases j <;> simp [weight, first, G6] <;> ring

end Dwork.Birch.Six
