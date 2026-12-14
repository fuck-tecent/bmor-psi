import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Mathlib.Tactic.Module

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.MatrixRelations.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
noncomputable section
namespace Dwork.Birch
open scoped Kronecker

variable {R : Type*} [CommRing R]

lemma top3_mul_top3 (R : Type*) [CommRing R] :
    (top3 : Matrix (Fin 3) (Fin 3) R) * top3 = 0 := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_three, top3_apply]

lemma E1_mul_E1 (R : Type*) [CommRing R] : (E1 : Matrix I9 I9 R) * E1 = 0 := by
  rw [E1, ← Matrix.mul_kronecker_mul, top3_mul_top3, Matrix.zero_kronecker]

lemma E2_mul_E2 (R : Type*) [CommRing R] : (E2 : Matrix I9 I9 R) * E2 = 0 := by
  rw [E2, ← Matrix.mul_kronecker_mul, top3_mul_top3, Matrix.kronecker_zero]

lemma E1_mul_E2 (R : Type*) [CommRing R] : (E1 : Matrix I9 I9 R) * E2 = E2 * E1 := by
  simp only [E1, E2, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

lemma N1_mul_N2 (R : Type*) [CommRing R] : (N1 : Matrix I9 I9 R) * N2 = N2 * N1 := by
  simp only [N1, N2, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

lemma N1_mul_E2 (R : Type*) [CommRing R] : (N1 : Matrix I9 I9 R) * E2 = E2 * N1 := by
  simp only [N1, E2, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

lemma N2_mul_E1 (R : Type*) [CommRing R] : (N2 : Matrix I9 I9 R) * E1 = E1 * N2 := by
  simp only [N2, E1, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

lemma R9_mul_J9 (x y : R) : R9 x y * J9 x y = 1 := by
  have he : (E1 : Matrix I9 I9 R) * (E1 * E2) = 0 := by
    rw [← mul_assoc, E1_mul_E1, zero_mul]
  have h : (E2 : Matrix I9 I9 R) * (E1 * E2) = 0 := by
    rw [E1_mul_E2, ← mul_assoc, E2_mul_E2, zero_mul]
  simp only [R9, J9, add_mul, mul_add, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, he, h, E1_mul_E1, E2_mul_E2, smul_zero]
  simp only [E1_mul_E2]
  module

lemma J9_mul_R9 (x y : R) : J9 x y * R9 x y = 1 := by
  have he : (E1 : Matrix I9 I9 R) * E2 * E1 = 0 := by
    rw [E1_mul_E2, mul_assoc, E1_mul_E1, mul_zero]
  have h : (E1 : Matrix I9 I9 R) * E2 * E2 = 0 := by
    rw [mul_assoc, E2_mul_E2, mul_zero]
  simp only [R9, J9, add_mul, mul_add, sub_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, he, h, E1_mul_E1, E2_mul_E2, smul_zero]
  simp only [E1_mul_E2]
  module

lemma R9_L9_comm (x y : R) :
    R9 x y * L9 - L9 * R9 x y + (N9 * F9 x y - F9 x y * N9) = 0 := by
  simp only [R9, L9, N9, F9, mul_add, add_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, N1_mul_E2, N2_mul_E1]
  module

lemma N9_L9_comm (R : Type*) [CommRing R] : (N9 : Matrix I9 I9 R) * L9 = L9 * N9 := by
  simp only [L9, N9, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, N1_mul_N2]
  module

end Dwork.Birch
